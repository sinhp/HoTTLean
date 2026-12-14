import Poly.UvPoly.Basic
import HoTTLean.ForMathlib

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.UvPoly
open Limits PartialProduct

universe v u
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem η_naturality {E B E' B' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B') (hp : IsPullback P.p e b P'.p) :
    Functor.whiskerLeft (Over.pullback P.p) (Over.mapPullbackAdj e).unit ≫
    Functor.whiskerRight (pullbackMapIsoSquare hp.flip).hom (Over.pullback e) ≫
    Functor.whiskerLeft (Over.map b)
      ((Over.pullbackComp P.p b).symm.trans (eqToIso congr(Over.pullback $(hp.w)))
        |>.trans (Over.pullbackComp e P'.p)).inv =
    Functor.whiskerRight (Over.mapPullbackAdj b).unit (Over.pullback P.p) := by
  ext X
  simp [pullbackMapIsoSquare, ← pullback_map_eq_eqToHom rfl hp.w.symm, Over.pullbackComp]
  ext <;> simp [pullback.condition]

theorem η_naturality' {E B E' B' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B')
    (hp : IsPullback P.p e b P'.p) :
    let bmap := Over.map b
    let emap := Over.map e
    let pbk := Over.pullback P.p
    let ebk := Over.pullback e
    let bbk := Over.pullback b
    let p'bk := Over.pullback P'.p
    have α : pbk ⋙ emap ≅ bmap ⋙ p'bk := pullbackMapIsoSquare hp.flip
    have bb : bbk ⋙ pbk ≅ p'bk ⋙ ebk :=
      (Over.pullbackComp P.p b).symm.trans (eqToIso congr(Over.pullback $(hp.w)))
        |>.trans (Over.pullbackComp e P'.p)
    Functor.whiskerLeft pbk (Over.mapPullbackAdj e).unit ≫
    Functor.whiskerRight α.hom ebk ≫
    Functor.whiskerLeft bmap bb.inv =
    Functor.whiskerRight (Over.mapPullbackAdj b).unit pbk := by
  exact η_naturality e b hp


open ExponentiableMorphism in
theorem pushforwardPullbackIsoSquare_eq {C} [Category C] [HasPullbacks C] {X Y Z W : C}
    {h : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {k : Y ⟶ W} (pb : IsPullback h f g k)
    [ExponentiableMorphism f] [ExponentiableMorphism g] :
    haveI := pullbackMapTwoSquare_of_isPullback_isIso pb
    pushforwardPullbackIsoSquare pb =
    conjugateIsoEquiv
      ((Over.mapPullbackAdj k).comp (adj g))
      ((adj f).comp (Over.mapPullbackAdj h))
      (asIso (Over.pullbackMapTwoSquare h f g k pb.toCommSq)) := by
  simp [pushforwardPullbackIsoSquare, Over.pushforwardPullbackTwoSquare]
  ext1; rfl

open ExponentiableMorphism Functor in
theorem ev_naturality {E B E' B' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B')
    (hp : IsPullback P.p e b P'.p) :
    let pfwd := pushforward P.p
    let p'fwd := pushforward P'.p
    let pbk := Over.pullback P.p
    let ebk := Over.pullback e
    let bbk := Over.pullback b
    let p'bk := Over.pullback P'.p
    have β : ebk ⋙ pfwd ⟶ p'fwd ⋙ bbk := (pushforwardPullbackIsoSquare hp.flip).inv
    have bb : bbk ⋙ pbk ≅ p'bk ⋙ ebk :=
      (Over.pullbackComp P.p b).symm.trans (eqToIso congr(Over.pullback $(hp.w)))
        |>.trans (Over.pullbackComp e P'.p)
    whiskerRight β pbk ≫ whiskerLeft p'fwd bb.hom ≫ whiskerRight (ev P'.p) ebk =
    whiskerLeft ebk (ev P.p) := by
  intro pfwd p'fwd pbk ebk bbk p'bk β bb
  let bmap := Over.map b
  let emap := Over.map e
  let α : pbk ⋙ emap ≅ bmap ⋙ p'bk := pullbackMapIsoSquare hp.flip
  have :
    whiskerLeft pbk (Over.mapPullbackAdj e).unit ≫
    whiskerRight α.hom ebk ≫ whiskerLeft bmap bb.inv =
    whiskerRight (Over.mapPullbackAdj b).unit pbk :=
    η_naturality e b hp
  rw [← isoWhiskerLeft_inv, ← Category.assoc, Iso.comp_inv_eq,
    ← isoWhiskerRight_hom, ← Iso.eq_comp_inv] at this
  simp [β, pushforwardPullbackIsoSquare_eq, ev] at this ⊢
  change whiskerRight (conjugateEquiv ((adj P.p).comp (Over.mapPullbackAdj e))
    ((Over.mapPullbackAdj b).comp (adj P'.p)) α.inv) pbk ≫
    whiskerLeft p'fwd bb.hom ≫ whiskerRight (adj P'.p).counit ebk =
    whiskerLeft ebk (adj P.p).counit
  generalize Over.mapPullbackAdj e = adje, Over.mapPullbackAdj b = adjb at *
  ext X : 2; simp
  have := congr(
    $(whiskerLeft_comp_whiskerRight
      (whiskerLeft ebk
        (whiskerLeft pfwd α.inv ≫
          whiskerRight (adj P.p).counit emap) ≫
        adje.counit)
      (whiskerLeft p'fwd bb.hom ≫
        whiskerRight (adj P'.p).counit ebk)).app X)
  simp at this; rw [← this]; clear this
  have := congr(
    $(whiskerLeft_comp_whiskerRight (adj P'.p).unit bb.hom)
    |>.app ((ebk ⋙ pfwd ⋙ bmap).obj X))
  simp at this; rw [← reassoc_of% this]; clear this
  rw [← Functor.map_comp_assoc]; simp
  have := congr($(this).app ((ebk ⋙ pfwd).obj X))
  simp at this; rw [← reassoc_of% this]
  have := congr($(whiskerLeft_comp_whiskerRight (adj P.p).counit adje.unit).app (ebk.obj X))
  simp [-Adjunction.unit_naturality] at this; rw [reassoc_of% this]
  have := congr($(adje.right_triangle).app X)
  simp [-Adjunction.right_triangle, -Adjunction.right_triangle_components] at this
  rw [this, Category.comp_id]

theorem associator_eq_id {C D E E'} [Category C] [Category D] [Category E] [Category E']
    (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ E') : Functor.associator F G H = Iso.refl (F ⋙ G ⋙ H) := rfl

open Functor in
theorem whiskerRight_left' {C D E B} [Category C] [Category D] [Category E] [Category B]
    (F : B ⥤ C) {G H : C ⥤ D} (α : G ⟶ H) (K : D ⥤ E) :
    whiskerRight (whiskerLeft F α) K = whiskerLeft F (whiskerRight α K) := by
  aesop_cat

open Functor in
theorem id_whiskerLeft' {C D} [Category C] [Category D] {G H : C ⥤ D} (α : G ⟶ H) :
    whiskerLeft (𝟭 C) α = α := by
  aesop_cat

open Functor in
theorem whiskerLeft_twice' {C D E B} [Category C] [Category D] [Category E] [Category B]
    (F : B ⥤ C) (G : C ⥤ D) {H K : D ⥤ E} (α : H ⟶ K) :
    whiskerLeft F (whiskerLeft G α) = whiskerLeft (F ⋙ G) α := by
  aesop_cat

open Functor in
theorem whiskerRight_twice' {C D E B} [Category C] [Category D] [Category E] [Category B]
    {H K : B ⥤ C} (F : C ⥤ D) (G : D ⥤ E) (α : H ⟶ K) :
    whiskerRight (whiskerRight α F) G = whiskerRight α (F ⋙ G) := by
  aesop_cat

variable [HasTerminal C]

open Over ExponentiableMorphism Functor in
set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma cartesianNatTrans_fstProj {E B E' B' : C} (P : UvPoly E B) (P' : UvPoly E' B')
    (e : E ⟶ E') (b : B ⟶ B') (pb : IsPullback P.p e b P'.p) (X : C) :
    (P.cartesianNatTrans P' b e pb).app X ≫ P'.fstProj X = P.fstProj X ≫ b := by
  let m := whiskerRight (Over.starPullbackIsoStar e).inv (pushforward P.p) ≫
    whiskerLeft (Over.star E') (pushforwardPullbackIsoSquare pb.flip).inv
  simp [UvPoly.apply, fstProj, functor, cartesianNatTrans, pullbackForgetTwoSquare, Adjunction.id, Over.mapForget, TwoSquare.vComp, TwoSquare.mk, TwoSquare.natTrans, mateEquiv]
  rw [← Category.assoc]
  change (m.app X).left ≫ pullback.fst (P'.fstProj X) b ≫ P'.fstProj X = P.fstProj X ≫ b
  rw [pullback.condition, ← Category.assoc]; congr 1
  simpa [fstProj, UvPoly.apply, functor] using Over.w (m.app X)

omit [HasTerminal C] in
private lemma pullbackComp_inv_app_left_snd {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((Over.pullbackComp f g).inv.app A).left ≫ pullback.snd A.hom (f ≫ g) =
      pullback.snd (pullback.snd A.hom g) f :=
  Over.w ((Over.pullbackComp f g).inv.app A)

omit [HasTerminal C] in
private lemma pullbackComp_hom_app_left_snd {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((Over.pullbackComp f g).hom.app A).left ≫ pullback.snd (pullback.snd A.hom g) f =
      pullback.snd A.hom (f ≫ g) :=
  Over.w ((Over.pullbackComp f g).hom.app A)

omit [HasTerminal C] in
private lemma pullbackComp_inv_app_left_fst {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((Over.pullbackComp f g).inv.app A).left ≫ pullback.fst A.hom (f ≫ g) =
      pullback.fst (pullback.snd A.hom g) f ≫ pullback.fst A.hom g := by
  simp [Over.pullbackComp, Over.mapPullbackAdj, Over.mapComp, conjugateIsoEquiv, conjugateEquiv,
    Adjunction.comp]

omit [HasTerminal C] in
private lemma pullbackComp_hom_app_left_fst_fst {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((Over.pullbackComp f g).hom.app A).left ≫ pullback.fst (pullback.snd A.hom g) f ≫
      pullback.fst A.hom g = pullback.fst A.hom (f ≫ g) := by
  rw [← pullbackComp_inv_app_left_fst, ← Category.assoc]
  have h : ((Over.pullbackComp f g).hom.app A).left ≫ ((Over.pullbackComp f g).inv.app A).left =
      𝟙 _ := by
    change ((Over.pullbackComp f g).hom.app A ≫ (Over.pullbackComp f g).inv.app A).left = 𝟙 _
    simp
  rw [h, Category.id_comp]

open ExponentiableMorphism Functor in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
theorem fan_snd_map' {E B E' B' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B') (A : C) (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj A) P.p (P'.fstProj A) P'.p
      ((P.cartesianNatTrans P' b e hp).app A) e b (by simp) hp.w
      ≫ (fan P' A).snd =
    (fan P A).snd := by
  have := ev_naturality e b hp; revert this; lift_lets
  let sE := Over.star E
  let sE' := Over.star E'
  let UE := Over.forget E
  let UE' := Over.forget E'
  let UB := Over.forget B
  let UB' := Over.forget B'
  intros pfwd p'fwd pbk ebk bbk p'bk β bb eq
  let α : sE ⟶ sE' ⋙ ebk := (Over.starPullbackIsoStar e).inv
  let eγ : ebk ⋙ UE ⟶ UE' := Over.pullbackForgetTriangle e
  let bγ : bbk ⋙ UB ⟶ UB' := Over.pullbackForgetTriangle b
  let pγ : pbk ⋙ UE ⟶ UB := Over.pullbackForgetTriangle P.p
  let p'γ : p'bk ⋙ UE' ⟶ UB' := Over.pullbackForgetTriangle P'.p
  let y1 := whiskerRight α pfwd ≫ whiskerLeft sE' β
  set p : sE ⋙ pfwd ⋙ UB ⟶ sE' ⋙ p'fwd ⋙ UB' :=
    P.cartesianNatTrans P' b e hp
  have p_eq : whiskerRight y1 UB ≫ whiskerLeft (sE' ⋙ p'fwd) bγ = p := by
    simp [y1, associator_eq_id, bγ, p, cartesianNatTrans, TwoSquare.vComp, TwoSquare.mk,
      TwoSquare.natTrans]
    conv_lhs => apply Category.id_comp
    slice_rhs 2 6 => apply Category.id_comp
    slice_rhs 4 5 => apply Category.comp_id
    slice_rhs 2 2 => rw [← whiskerRight_left']
    slice_rhs 3 3 => apply whiskerLeft_id
    slice_rhs 3 4 => apply Category.id_comp
    rfl
  let r :=
    whiskerRight (
      whiskerRight y1 pbk ≫
      whiskerLeft (sE' ⋙ p'fwd) bb.hom) UE ≫
    whiskerLeft (sE' ⋙ p'fwd ⋙ p'bk) eγ
  have : r.app A = pullback.map (P.fstProj A) P.p (P'.fstProj A) P'.p
      (p.app A) e b (by simp [p]) hp.w := by
    have heq_left : ((eqToIso (congrArg (fun h : E ⟶ B' => Over.pullback h) hp.w)).hom.app
          (p'fwd.obj (sE'.obj A))).left =
        pullback.map (p'fwd.obj (sE'.obj A)).hom (P.p ≫ b) (p'fwd.obj (sE'.obj A)).hom (e ≫ P'.p)
          (𝟙 _) (𝟙 E) (𝟙 B') (by simp) (by simpa using hp.w) := by
      have hgen : ∀ (g₁ g₂ : E ⟶ B') (hg : g₁ = g₂),
          ((eqToIso (congrArg (fun h : E ⟶ B' => Over.pullback h) hg)).hom.app
            (p'fwd.obj (sE'.obj A))).left =
          pullback.map (p'fwd.obj (sE'.obj A)).hom g₁ (p'fwd.obj (sE'.obj A)).hom g₂
            (𝟙 _) (𝟙 E) (𝟙 B') (by simp) (by simpa using hg) := by
        rintro g _ rfl
        have hmap : pullback.map (p'fwd.obj (sE'.obj A)).hom g
              (p'fwd.obj (sE'.obj A)).hom g
              (𝟙 _) (𝟙 E) (𝟙 B') (by simp) (by simp) = 𝟙 _ := by
          apply pullback.hom_ext <;> simp [pullback.map]
        rw [hmap]; simp
      exact hgen (P.p ≫ b) (e ≫ P'.p) hp.w
    have heγ : (Over.pullbackForgetTriangle e).app ((Over.pullback P'.p).obj (p'fwd.obj (sE'.obj A))) =
        pullback.fst (pullback.snd (p'fwd.obj (sE'.obj A)).hom P'.p) e := by
      simp [Over.pullbackForgetTriangle, Over.pullbackForgetTwoSquare, Adjunction.id,
        Over.mapForget]
    apply pullback.hom_ext
    · rw [pullback.map]; erw [pullback.lift_fst]
      simp only [r, UE, bb, eγ, pbk, p'bk, bbk, ebk, whiskerRight_app, whiskerLeft_app,
        NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom, Over.forget_map, Over.comp_left,
        Functor.comp_obj, Category.assoc, heγ]
      rw [pullbackComp_hom_app_left_fst_fst, heq_left,
          pullback.map, pullback.lift_fst, Category.comp_id, pullbackComp_inv_app_left_fst]
      have hpbk : ((Over.pullback P.p).map (y1.app A)).left ≫
            pullback.fst (pullback.snd (p'fwd.obj (sE'.obj A)).hom b) P.p =
          pullback.fst (pfwd.obj (sE.obj A)).hom P.p ≫ (y1.app A).left := by
        dsimp [Over.pullback]; exact pullback.lift_fst ..
      rw [← Category.assoc ((Over.pullback P.p).map (y1.app A)).left, hpbk, Category.assoc]
      have hpA : (y1.app A).left ≫ pullback.fst (p'fwd.obj (sE'.obj A)).hom b = p.app A := by
        have h := congrArg (fun t => t.app A) p_eq
        simp [UB, bγ, Over.pullbackForgetTriangle, Over.pullbackForgetTwoSquare,
          Adjunction.id, Over.mapForget] at h
        erw [Category.id_comp] at h
        exact h
      rw [hpA]
      rfl
    · rw [pullback.map]; erw [pullback.lift_snd]
      simp only [r, UE, bb, eγ, pbk, p'bk, bbk, ebk, whiskerRight_app, whiskerLeft_app,
        NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom, Over.forget_map, Over.comp_left,
        Functor.comp_obj, Category.assoc, heγ]
      rw [pullback.condition,
          ← Category.assoc ((Over.pullbackComp e P'.p).hom.app _).left,
          pullbackComp_hom_app_left_snd, heq_left, pullback.map,
          pullback.lift_snd_assoc, Category.comp_id,
          ← Category.assoc ((Over.pullbackComp P.p b).inv.app _).left,
          pullbackComp_inv_app_left_snd]
      have hpbk : ((Over.pullback P.p).map (y1.app A)).left ≫
            pullback.snd (pullback.snd (p'fwd.obj (sE'.obj A)).hom b) P.p =
          pullback.snd (pfwd.obj (sE.obj A)).hom P.p :=
        Over.w ((Over.pullback P.p).map (y1.app A))
      rw [← Category.assoc ((Over.pullback P.p).map (y1.app A)).left, hpbk]
      rfl
  let Z : sE ⋙ pfwd ⋙ pbk ⋙ UE ⟶ sE ⋙ UE :=
    whiskerRight (sE.whiskerLeft (ev P.p)) UE
  let Z' : sE' ⋙ p'fwd ⋙ p'bk ⋙ UE' ⟶ sE' ⋙ UE' :=
    whiskerRight (sE'.whiskerLeft (ev P'.p)) UE'
  dsimp only [fan]
  rw [← this, ← show Z.app A = ε P A by rfl, ← show Z'.app A = ε P' A by rfl]
  have : Z ≫ whiskerRight α UE ≫ whiskerLeft sE' eγ = r ≫ Z' := by
    simp [Z, Z', r, y1, associator_eq_id]
    slice_rhs 1 1 => apply whiskerRight_id
    slice_rhs 1 2 => apply Category.id_comp
    slice_rhs 1 2 => apply Category.id_comp
    slice_rhs 1 2 => apply Category.comp_id
    slice_lhs 1 1 => apply whiskerRight_left'
    slice_lhs 1 2 => apply whiskerLeft_comp_whiskerRight (H := pfwd ⋙ pbk ⋙ UE)
    slice_lhs 2 2 =>
      conv => apply (whiskerLeft_twice' ..).symm
      arg 2; apply (whiskerRight_left' ..).symm
    simp [← eq, associator_eq_id]; congr! 1
    slice_lhs 1 1 => apply whiskerLeft_id
    slice_lhs 1 2 => apply Category.id_comp
    slice_rhs 1 1 => apply whiskerRight_left'
    slice_rhs 2 2 =>
      conv => arg 1; apply (whiskerLeft_twice' ..).symm
      apply whiskerRight_left'
    slice_lhs 3 3 => apply whiskerLeft_id
    slice_lhs 3 4 => apply Category.id_comp
    slice_rhs 3 3 => apply (whiskerLeft_twice' sE' (p'fwd ⋙ p'bk) _).symm
    slice_rhs 3 4 =>
      conv => arg 2; apply whiskerRight_left'
      rw [← whiskerLeft_comp, whiskerLeft_comp_whiskerRight, whiskerLeft_comp, id_whiskerLeft']
  have := congr($(this).app A)
  simp [UE, eγ, Over.pullbackForgetTriangle, Over.pullbackForgetTwoSquare,
    Adjunction.id, TwoSquare.natTrans, Over.mapForget] at this
  slice_lhs 1 2 => rw [← this]
  slice_lhs 2 3 => apply Category.comp_id
  simp [α, Over.starPullbackIsoStar]
  simp [pullback.map, sE', Over.star]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open ExponentiableMorphism in
theorem fan_snd_map {E B A E' B' A' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p
      ((P.cartesianNatTrans P' b e hp).app A ≫ P'.functor.map a)
      e b (by simp) hp.w ≫ (fan P' A').snd =
    (fan P A).snd ≫ a := by
  have := ((Over.star E').whiskerLeft (ev P'.p)).naturality a
  replace := congr($(this).left ≫ prod.snd)
  simp [-Adjunction.counit_naturality] at this
  simp only [← ε.eq_def] at this
  rw [← fan_snd, ← Category.assoc, ← fan_snd] at this
  have H := congr($(fan_snd_map' e b A hp) ≫ a)
  conv at H => lhs; slice 2 4; apply this.symm
  simp at H ⊢; rw [← H]
  simp only [← Category.assoc]; congr 2; ext <;> simp
  · slice_rhs 2 3 => apply pullback.lift_fst
    slice_rhs 1 2 => apply pullback.lift_fst
    simp; rfl
  · slice_rhs 2 3 => apply pullback.lift_snd
    slice_rhs 1 2 => apply pullback.lift_snd

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open ExponentiableMorphism in
theorem ε_map {E B A E' B' A' : C} {P : UvPoly E B} {P' : UvPoly E' B'}
    (e : E ⟶ E') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p
      ((P.cartesianNatTrans P' b e hp).app A ≫ P'.functor.map a) e b (by simp) hp.w ≫ ε P' A' =
    ε P A ≫ prod.map e a := by
  ext
  · simp
    slice_rhs 1 2 => apply by simpa using ((ev P.p).app ((Over.star E).obj A)).w
    slice_lhs 2 3 => apply by simpa using ((ev P'.p).app ((Over.star E').obj A')).w
    apply pullback.lift_snd
  · simpa [fan_snd] using fan_snd_map e b a hp

namespace Equiv

variable {E B : C} (P : UvPoly E B) {Γ : C} (X Y : C) (f : X ⟶ Y)

def fst (pair : Γ ⟶ P @ X) :
    Γ ⟶ B :=
  fan P X |>.extend pair |>.fst

lemma fst_eq (pair : Γ ⟶ P @ X) : fst P X pair = pair ≫ P.fstProj X := rfl

def snd (pair : Γ ⟶ P @ X) :
    pullback (fst P X pair) P.p ⟶ X :=
  fan P X |>.extend pair |>.snd

def snd' (pair : Γ ⟶ P @ X) {R f g} (H : IsPullback (P := R) f g (fst P X pair) P.p) : R ⟶ X :=
  H.isoPullback.hom ≫ snd P X pair

theorem snd_eq_snd' (pair : Γ ⟶ P @ X) :
    snd P X pair = snd' P X pair (.of_hasPullback ..) := by simp [snd']

def mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    Γ ⟶ P @ X :=
  P.lift (Γ := Γ) (X := X) b x

def mk' (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X) : Γ ⟶ P @ X :=
  mk P X b (H.isoPullback.inv ≫ x)

theorem mk_eq_mk' (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    mk P X b x = mk' P X b (.of_hasPullback ..) x := by simp [mk']

@[simp]
lemma fst_mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    fst P X (mk P X b x) = b := by
  exact UvPoly.lift_fst (P := P) (b := b) (e := x)

@[simp]
lemma fst_mk' (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X) :
    fst P X (mk' P X b H x) = b := by
  simp [mk']

@[simp]
lemma mk'_comp_fstProj (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X) :
    mk' P X b H x ≫ P.fstProj X = b := by
  simp [← fst_eq]

theorem fst_comp_left (pair : Γ ⟶ P @ X) {Δ} (f : Δ ⟶ Γ) :
    fst P X (f ≫ pair) = f ≫ fst P X pair := by simp [fst_eq]

theorem fst_comp_right (pair : Γ ⟶ P @ X) : fst P Y (pair ≫ P.functor.map f) = fst P X pair := by
  exact (Category.assoc pair (P.functor.map f) (P.fstProj Y)).trans
    (congrArg (fun k => pair ≫ k) (UvPoly.map_fstProj P f))

set_option backward.isDefEq.respectTransparency false in
lemma snd'_eq (pair : Γ ⟶ P @ X) {R f g} (H : IsPullback (P := R) f g (fst P X pair) P.p) :
    snd' P X pair H = pullback.lift (f ≫ pair) g (by simpa only [fst_eq, fan_fst, Category.assoc] using H.w) ≫ (fan P X).snd := by
  simp [snd', snd]
  simp only [← Category.assoc]; congr! 2
  ext <;> simp
  · simp only [← Category.assoc]; congr! 1
    exact H.isoPullback_hom_fst
  · exact H.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
/-- Switch the selected pullback `R` used in `UvPoly.Equiv.snd'` with a different pullback `R'`. -/
lemma snd'_eq_snd' (pair : Γ ⟶ P @ X) {R f g} (H : IsPullback (P := R) f g (fst P X pair) P.p)
    {R' f' g'} (H' : IsPullback (P := R') f' g' (fst P X pair) P.p) :
    snd' P X pair H = (H.isoIsPullback _ _ H').hom ≫ snd' P X pair H' := by
  simp [snd'_eq, ← Category.assoc]
  congr 2
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma snd'_mk' (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X) :
    snd' P X (mk' P X b H x) (by rwa [fst_mk']) = x := by
  have : comparison (c := fan P X) (mk' P X b H x) ≫ _ =
      (pullback.congrHom (f₁ := mk' P X b H x ≫ _) ..).hom ≫ _ :=
    partialProd.lift_snd ⟨fan P X, isLimitFan P X⟩ b (H.isoPullback.inv ≫ x)
  have H' : IsPullback (P := R) f g (mk' P X b H x ≫ (fan P X).fst) P.p := by simpa
  convert congr(H'.isoPullback.hom ≫ $(this)) using 1
  · simp [partialProd.snd, partialProd.cone, snd'_eq]
    simp only [← Category.assoc]; congr! 2
    simp [comparison]; ext <;> simp
  · have hinv : H'.isoPullback.hom ≫ (pullback.congrHom (by simp) rfl).hom ≫ H.isoPullback.inv = 𝟙 R := by
      rw [← Category.assoc, Iso.comp_inv_eq_id]; ext <;> simp
    rw [← Category.assoc, ← Category.assoc, Category.assoc H'.isoPullback.hom, hinv, Category.id_comp]

lemma snd_mk_heq (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    snd P X (mk P X b x) ≍ x := by
  have h := mk_eq_mk' P X b x
  set t := mk' P ..
  have : snd' P X t _ = x := snd'_mk' ..
  refine .trans ?_ this.heq
  rw [snd_eq_snd']; congr! 2 <;> simp

lemma snd_mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    snd P X (mk P X b x) = eqToHom (by simp) ≫ x := by
  apply eq_of_heq; rw [heq_eqToHom_comp_iff]; apply snd_mk_heq

set_option backward.isDefEq.respectTransparency false in
theorem snd'_comp_left (pair : Γ ⟶ P @ X)
    {R f g} (H : IsPullback (P := R) f g (fst P X pair) P.p)
    {Δ} (σ : Δ ⟶ Γ)
    {R' f' g'} (H' : IsPullback (P := R') f' g' (σ ≫ fst P X pair) P.p) :
    snd' P X (σ ≫ pair) (by convert H'; rw [fst_comp_left]) =
    H.lift (f' ≫ σ) g' (by simp [H'.w]) ≫ snd' P X pair H := by
  simp only [snd'_eq, ← Category.assoc]
  congr 2
  ext
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem snd'_comp_right (pair : Γ ⟶ P @ X)
    {R f1 f2} (H : IsPullback (P := R) f1 f2 (fst P X pair) P.p) :
    snd' P Y (pair ≫ P.functor.map f) (by rwa [fst_comp_right]) =
    snd' P X pair H ≫ f := by
  simp [snd'_eq, fan_snd, ε]
  have := congr($((ExponentiableMorphism.ev P.p).naturality ((Over.star E).map f)).left ≫ prod.snd)
  dsimp at this; simp at this
  rw [← this]; clear this
  simp only [← Category.assoc]; congr! 2
  ext <;> simp
  · slice_rhs 2 3 => apply pullback.lift_fst
    slice_rhs 1 2 => apply pullback.lift_fst
    simp; rfl
  · slice_rhs 2 3 => apply pullback.lift_snd
    symm; apply pullback.lift_snd

theorem snd_comp_right (pair : Γ ⟶ P @ X) : snd P Y (pair ≫ P.functor.map f) =
    eqToHom (by congr 1; apply fst_comp_right) ≫ snd P X pair ≫ f := by
  rw [snd_eq_snd', snd'_comp_right, snd', Category.assoc, ← eqToIso.hom]; congr! 2
  exact IsPullback.isoPullback_eq_eqToIso_left (fst_comp_right _ _ _ f pair) P.p

set_option backward.isDefEq.respectTransparency false in
lemma ext' {pair₁ pair₂ : Γ ⟶ P @ X}
    {R f g} (H : IsPullback (P := R) f g (fst P X pair₁) P.p)
    (h1 : fst P X pair₁ = fst P X pair₂)
    (h2 : snd' P X pair₁ H = snd' P X pair₂ (by rwa [h1] at H)) :
    pair₁ = pair₂ := by
  simp [fst_eq] at h1 H
  apply UvPoly.hom_ext (P := P) (X := X) h1
  refine (cancel_epi H.isoPullback.hom).1 ?_
  convert h2 using 1 <;>
    simp only [snd'_eq, comparison_pullback.map, ← Category.assoc] <;>
    congr 1 <;>
    apply pullback.hom_ext <;>
    simp [Category.assoc] <;>
    first
    | exact H.isoPullback_hom_snd
    | exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ pair₁) H.isoPullback_hom_fst)
    | exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ pair₂) H.isoPullback_hom_fst)

/-- Switch the selected pullback `R` used in `UvPoly.Equiv.mk'` with a different pullback `R'`. -/
theorem mk'_eq_mk' (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X)
    {R' f' g'} (H' : IsPullback (P := R') f' g' b P.p) :
    mk' P X b H x = mk' P X b (R := R') H' ((IsPullback.isoIsPullback _ _ H H').inv ≫ x) := by
  apply ext' P X (R := R) (f := f) (g := g) (by convert H; simp)
  · rw [snd'_eq_snd' P X (mk' P X b H' ((IsPullback.isoIsPullback _ _ H H').inv ≫ x))
      (by convert H; simp) (by convert H'; simp)]
    simp [snd'_mk']
  · simp

@[simp]
lemma eta' (pair : Γ ⟶ P @ X)
    {R f1 f2} (H : IsPullback (P := R) f1 f2 (fst P X pair) P.p) :
    mk' P X (fst P X pair) H (snd' P X pair H) = pair :=
  .symm <| ext' P X H (by simp) (by simp)

@[simp]
lemma eta (pair : Γ ⟶ P @ X) :
    mk P X (fst P X pair) (snd P X pair) = pair := by
  simp [mk_eq_mk', snd_eq_snd']

lemma mk'_comp_right (b : Γ ⟶ B) {R f1 f2} (H : IsPullback (P := R) f1 f2 b P.p) (x : R ⟶ X) :
    mk' P X b H x ≫ P.functor.map f = mk' P Y b H (x ≫ f) := by
  have hfst : fst P Y (mk' P Y b H (x ≫ f)) =
      fst P Y (mk' P X b H x ≫ P.functor.map f) :=
    (fst_mk' P Y b H (x ≫ f)).trans
      ((fst_comp_right P X Y f (mk' P X b H x)).trans (fst_mk' P X b H x)).symm
  refine .symm <| ext' _ _ (by rwa [fst_mk']) hfst ?_
  exact (snd'_mk' P Y b H (x ≫ f)).trans
    ((snd'_comp_right P X Y f (mk' P X b H x) (by rwa [fst_mk'])).trans
      (congrArg (fun k => k ≫ f) (snd'_mk' P X b H x))).symm

lemma mk_comp_right (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    mk P X b x ≫ P.functor.map f = mk P Y b (x ≫ f) := by
  simpa only [mk_eq_mk'] using
    (mk'_comp_right P X Y f b (.of_hasPullback b P.p) x)

theorem mk'_comp_left {Δ}
    (b : Γ ⟶ B) {R f g} (H : IsPullback (P := R) f g b P.p) (x : R ⟶ X) (σ : Δ ⟶ Γ)
    (σb) (eq : σ ≫ b = σb)
    {R' f' g'} (H' : IsPullback (P := R') f' g' σb P.p) :
    σ ≫ UvPoly.Equiv.mk' P X b H x = UvPoly.Equiv.mk' P X σb H'
    (H.lift (f' ≫ σ) g' (by simp [eq, H'.w]) ≫ x) := by
  apply ext' P (R := R') (f := f') (g := g') (H := by convert H'; simp [eq, fst_eq])
  · rw [snd'_comp_left (H := by convert H; rw [fst_mk']) (H' := by convert H'; rw [← eq, fst_mk'])]
    simp
  · simp [eq, fst_comp_left]

theorem mk_comp_left {Δ} (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) (σ: Δ ⟶ Γ) :
    σ ≫ UvPoly.Equiv.mk P X b x =
    UvPoly.Equiv.mk P X (σ ≫ b)
      (pullback.map _ _ _ _ σ (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ x) := by
  simp only [mk_eq_mk']
  rw [mk'_comp_left (H := .of_hasPullback _ _) (H' := .of_hasPullback _ _) (eq := rfl)]
  congr 2
  apply pullback.hom_ext
  · simp only [IsPullback.lift_fst]
    exact (pullback.lift_fst (f := b) (g := P.p)
      (pullback.fst (σ ≫ b) P.p ≫ σ)
      (pullback.snd (σ ≫ b) P.p ≫ 𝟙 E) _).symm
  · simp only [IsPullback.lift_snd]
    exact (Category.comp_id _).symm.trans
      (pullback.lift_snd (f := b) (g := P.p)
        (pullback.fst (σ ≫ b) P.p ≫ σ)
        (pullback.snd (σ ≫ b) P.p ≫ 𝟙 E) _).symm

set_option backward.isDefEq.respectTransparency false in
lemma mk'_comp_cartesianNatTrans_app {E' B' Γ X : C} {P' : UvPoly E' B'}
    (y : Γ ⟶ B) (R f g) (H : IsPullback (P := R) f g y P.p)
    (x : R ⟶ X) (e : E ⟶ E') (b : B ⟶ B')
    (hp : IsPullback P.p e b P'.p) :
    Equiv.mk' P X y H x ≫ (P.cartesianNatTrans P' b e hp).app X =
    Equiv.mk' P' X (y ≫ b) (H.paste_vert hp) x := by
  have : fst P' X (Equiv.mk' P X y H x ≫ (P.cartesianNatTrans P' b e hp).app X) = y ≫ b := by
    rw [fst_eq, Category.assoc, cartesianNatTrans_fstProj, ← Category.assoc, mk'_comp_fstProj]
  refine ext' _ _ (this ▸ H.paste_vert hp) (by simpa) ?_
  simp; rw [snd'_eq]
  have := snd'_mk' P X y H x
  rw [snd'_eq, ← fan_snd_map' _ _ X hp] at this
  refine .trans ?_ this
  simp only [← Category.assoc]; congr 1; ext
  · change _ = _ ≫ pullback.fst (P'.fstProj X) P'.p
    simp only [pullback.map, pullback.lift_fst, Category.assoc]
    symm
    slice_lhs 1 2 => apply pullback.lift_fst
    exact Category.assoc _ _ _
  · change _ = _ ≫ pullback.snd (P'.fstProj X) P'.p
    simp only [pullback.map, pullback.lift_snd, Category.assoc]
    rw [← Category.assoc]
    exact congrArg (fun k => k ≫ e)
      (pullback.lift_snd (f := P.fstProj X) (g := P.p) (f ≫ mk' P X y H x) g _).symm

end Equiv

section

variable {𝒞} [Category 𝒞] [HasTerminal 𝒞] [HasPullbacks 𝒞]

variable {E B : 𝒞} (P : UvPoly E B) (A : 𝒞)

def compDomEquiv {Γ E B D A : 𝒞} {P : UvPoly E B} {Q : UvPoly D A} :
    (Γ ⟶ compDom P Q) ≃
      (AB : Γ ⟶ P @ A) × (α : Γ ⟶ E) × (β : Γ ⟶ D) ×'
      (w : AB ≫ P.fstProj A = α ≫ P.p) ×'
      (β ≫ Q.p = pullback.lift AB α w ≫ (PartialProduct.fan P A).snd) :=
  calc
  _ ≃ (β : Γ ⟶ D) × (αB : Γ ⟶ pullback (PartialProduct.fan P A).fst P.p) ×'
      β ≫ Q.p = αB ≫ (PartialProduct.fan P A).snd :=
    pullbackHomEquiv
  _ ≃ (β : Γ ⟶ D) × (αB : (AB : Γ ⟶ P @ A) × (α : Γ ⟶ E) ×'
        AB ≫ P.fstProj A = α ≫ P.p) ×'
      β ≫ Q.p = pullback.lift αB.1 αB.2.1 αB.2.2 ≫ (PartialProduct.fan P A).snd :=
    Equiv.sigmaCongrRight (fun β => calc
      _ ≃ (αB : (AB : Γ ⟶ P @ A) × (α : Γ ⟶ E) ×' (AB ≫ P.fstProj A = α ≫ P.p)) ×'
          (β ≫ Q.p = pullback.lift αB.1 αB.2.1 αB.2.2 ≫ (PartialProduct.fan P A).snd) :=
        Equiv.psigmaCongrProp pullbackHomEquiv (fun αB => by
          apply Eq.congr_right
          congr 1
          apply pullback.hom_ext
          · exact (pullback.lift_fst (f := P.fstProj A) (g := P.p) _ _ _).symm
          · exact (pullback.lift_snd (f := P.fstProj A) (g := P.p) _ _ _).symm))
  _ ≃ _ := {
      -- TODO should be general tactic for this?
      toFun x := ⟨ x.2.1.1, x.2.1.2.1 , x.1 , x.2.1.2.2, x.2.2 ⟩
      invFun x := ⟨ x.2.2.1 , ⟨ x.1, x.2.1 , x.2.2.2.1 ⟩ , x.2.2.2.2 ⟩
      left_inv _ := rfl
      right_inv _ := rfl }

def compP {E B D A : C} (P : UvPoly E B) (Q : UvPoly D A) : compDom P Q ⟶ P @ A :=
  pullback.snd Q.p (fan P A).snd ≫ pullback.fst (fan P A).fst P.p

@[simp] theorem compDomEquiv_symm_compP {Γ E B D A : 𝒞} {P : UvPoly E B}
    {Q : UvPoly D A} (AB : Γ ⟶ P @ A) (α : Γ ⟶ E)
    (β : Γ ⟶ D) (w : AB ≫ P.fstProj A = α ≫ P.p)
    (h : β ≫ Q.p = pullback.lift AB α w ≫ (PartialProduct.fan P A).snd) :
    compDomEquiv.symm ⟨AB, α, β, w, h⟩ ≫ P.compP Q = AB := by
  change pullback.lift β (pullback.lift AB α w) h ≫
    (pullback.snd Q.p (fan P A).snd ≫ pullback.fst (P.fstProj A) P.p) = AB
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ pullback.fst (P.fstProj A) P.p)
      (pullback.lift_snd (f := Q.p) (g := (fan P A).snd) β
        (pullback.lift AB α w) h)).trans
      (pullback.lift_fst (f := P.fstProj A) (g := P.p) AB α w))

set_option backward.isDefEq.respectTransparency false in
def compDomMap {E B D A E' B' D' A' : 𝒞} {P : UvPoly E B} {Q : UvPoly D A}
    {P' : UvPoly E' B'} {Q' : UvPoly D' A'}
    (e : E ⟶ E') (d : D ⟶ D') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) (hq : IsPullback Q.p d a Q'.p) :
    compDom P Q ⟶ compDom P' Q' := by
  set p := P.cartesianNatTrans P' b e hp
  let pa := p.app A ≫ P'.functor.map a
  let r := pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p pa e b (by simp [pa, p]) hp.w
  refine pullback.map _ _ _ _ d r a hq.w (fan_snd_map _ _ _ hp).symm

set_option backward.isDefEq.respectTransparency false in
theorem compDomMap_isPullback {E B D A E' B' D' A' : 𝒞} {P : UvPoly E B} {Q : UvPoly D A}
    {P' : UvPoly E' B'} {Q' : UvPoly D' A'}
    (e : E ⟶ E') (d : D ⟶ D') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) (hq : IsPullback Q.p d a Q'.p) :
    IsPullback
      (UvPoly.compDomMap e d b a hp hq)
      (P.compP Q) (P'.compP Q')
      ((P.cartesianNatTrans P' b e hp).app A ≫ P'.functor.map a) := by
  set p := P.cartesianNatTrans P' b e hp
  apply IsPullback.paste_vert
    (h₂₁ := pullback.map _ _ _ _ (p.app A ≫ P'.functor.map a) _ _ (by simp [p]) hp.w)
  · refine hq.flip.back_face_of_comm_cube _ _ _ _ _ _ _ _ _ _ _ _ (by simp [compDomMap]) ?_ ?_
      (.of_hasPullback ..) (.of_hasPullback ..)
    · exact ⟨fan_snd_map _ _ a hp⟩
    · constructor; simp [compDomMap]; ext <;> simp [p, fan]
  · exact hp.flip.back_face_of_comm_cube _ _ _ _ _ _ _ _ _ _ _ _
      (by simp) (by simp [p]) (by simp) (.flip (.of_hasPullback ..)) (.flip (.of_hasPullback ..))

end

open TwoSquare

section

variable {E B F : C} (P : UvPoly E B) (Q : UvPoly F B) (ρ : E ⟶ F) (h : P.p = ρ ≫ Q.p)

private def verticalNatTransOver (X : C) :
    (ExponentiableMorphism.pushforward Q.p).obj ((Over.star F).obj X) ⟶
      (ExponentiableMorphism.pushforward P.p).obj ((Over.star E).obj X) :=
  let sq : CommSq ρ P.p Q.p (𝟙 B) := by simp [h]
  (Over.pullbackId.inv).app ((ExponentiableMorphism.pushforward Q.p).obj ((Over.star F).obj X)) ≫
    (Over.pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 B) sq).app ((Over.star F).obj X) ≫
    (ExponentiableMorphism.pushforward P.p).map ((Over.starPullbackIsoStar ρ).hom.app X)

set_option backward.isDefEq.respectTransparency false in
private lemma verticalNatTrans_app_eq_left (X : C) :
    (verticalNatTrans P Q ρ h).app X = (verticalNatTransOver P Q ρ h X).left := by
  simp [verticalNatTrans, verticalNatTransOver, TwoSquare.whiskerRight,
    TwoSquare.hComp, TwoSquare.vId, Over.forget_map, Category.assoc]
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
lemma verticalNatTrans_app_comp_fstProj (X : C) :
    (verticalNatTrans P Q ρ h).app X ≫ P.fstProj X = Q.fstProj X := by
  rw [verticalNatTrans_app_eq_left]
  exact Over.w (verticalNatTransOver P Q ρ h X)

lemma fst_verticalNatTrans_app {Γ : C} (X : C) (pair : Γ ⟶ Q @ X) :
    Equiv.fst P X (pair ≫ (verticalNatTrans P Q ρ h).app X) = Equiv.fst Q X pair := by
  rw [Equiv.fst_eq, Equiv.fst_eq]
  erw [Category.assoc, verticalNatTrans_app_comp_fstProj]

set_option backward.isDefEq.respectTransparency false in
private lemma fan_snd_verticalNatTrans (X : C) :
    pullback.lift
        (pullback.fst (Q.fstProj X) P.p ≫ (verticalNatTrans P Q ρ h).app X)
        (pullback.snd (Q.fstProj X) P.p)
        (by rw [fan_fst, Category.assoc, verticalNatTrans_app_comp_fstProj, pullback.condition]) ≫
      (fan P X).snd =
    pullback.lift
        (pullback.fst (Q.fstProj X) P.p)
        (pullback.snd (Q.fstProj X) P.p ≫ ρ)
        (by rw [fan_fst, Category.assoc, ← h, pullback.condition]) ≫
      (fan Q X).snd := by
  let sq : CommSq ρ P.p Q.p (𝟙 B) := by simp [h]
  let Y : Over F := (Over.star F).obj X
  let qY : Over B := (ExponentiableMorphism.pushforward Q.p).obj Y
  let adj₁ := (Over.mapPullbackAdj (𝟙 B)).comp (ExponentiableMorphism.adj Q.p)
  let adj₂ := (ExponentiableMorphism.adj P.p).comp (Over.mapPullbackAdj ρ)
  let α : Over.pullback P.p ⋙ Over.map ρ ⟶ Over.map (𝟙 B) ⋙ Over.pullback Q.p :=
    Over.pullbackMapTwoSquare ρ P.p Q.p (𝟙 B) sq
  -- Counit identity for `pushforwardPullbackTwoSquare = conjugateEquiv adj₁ adj₂ α`:
  have hcounit :
      (Over.map ρ).map
          ((Over.pullback P.p).map ((Over.pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 B) sq).app Y) ≫
            (ExponentiableMorphism.ev P.p).app ((Over.pullback ρ).obj Y)) ≫
        (Over.mapPullbackAdj ρ).counit.app Y =
      α.app ((Over.pullback (𝟙 B)).obj qY) ≫
        (Over.pullback Q.p).map ((Over.mapPullbackAdj (𝟙 B)).counit.app qY) ≫
        (ExponentiableMorphism.ev Q.p).app Y := by
    have hconj := conjugateEquiv_counit adj₁ adj₂ α Y
    simp only [adj₁, adj₂, Over.pushforwardPullbackTwoSquare, Adjunction.comp_counit,
      Functor.comp_obj, Functor.comp_map, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_hom_app, Functor.map_id, Category.id_comp,
      ExponentiableMorphism.ev, Functor.map_comp, Category.assoc] at hconj ⊢
    erw [Functor.map_id, Category.id_comp, Functor.map_id, Category.id_comp] at hconj
    exact hconj
  -- Take `.left` of `hcounit`, precompose with `((Over.pullback P.p).map (Over.pullbackId.inv.app qY)).left`,
  -- and postcompose with `prod.snd : F × X ⟶ X`:
  have hleft := congrArg (fun k =>
      ((Over.pullback P.p).map (Over.pullbackId.inv.app qY)).left ≫ k.left ≫ prod.snd) hcounit
  -- Simplify LHS to `pullback.lift ... ≫ (fan P X).snd`:
  have hlhs :
      ((Over.pullback P.p).map (Over.pullbackId.inv.app qY)).left ≫
        ((Over.map ρ).map
            ((Over.pullback P.p).map ((Over.pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 B) sq).app Y) ≫
              (ExponentiableMorphism.ev P.p).app ((Over.pullback ρ).obj Y)) ≫
          (Over.mapPullbackAdj ρ).counit.app Y).left ≫ prod.snd =
      pullback.lift
          (pullback.fst (Q.fstProj X) P.p ≫ (verticalNatTrans P Q ρ h).app X)
          (pullback.snd (Q.fstProj X) P.p)
          (by rw [fan_fst, Category.assoc, verticalNatTrans_app_comp_fstProj, pullback.condition]) ≫
        (fan P X).snd := by
    have hstar : ((Over.starPullbackIsoStar ρ).hom.app X).left ≫ prod.snd =
        ((Over.mapPullbackAdj ρ).counit.app Y).left ≫ prod.snd := by
      simp [Y, Over.starPullbackIsoStar, Over.star, Over.mapPullbackAdj]
    have hnat := congrArg (fun k => k.left ≫ prod.snd)
      ((ExponentiableMorphism.ev P.p).naturality ((Over.starPullbackIsoStar ρ).hom.app X))
    simp only [Over.comp_left, Category.assoc] at hnat
    erw [hstar] at hnat
    have hmap : ((Over.pullback P.p).map (verticalNatTransOver P Q ρ h X)).left =
        pullback.lift
          (pullback.fst (Q.fstProj X) P.p ≫ (verticalNatTrans P Q ρ h).app X)
          (pullback.snd (Q.fstProj X) P.p)
          (by erw [Category.assoc, verticalNatTrans_app_comp_fstProj, pullback.condition]) := by
      apply pullback.hom_ext
      · simp [Over.pullback]; rw [verticalNatTrans_app_eq_left]; rfl
      · simp [Over.pullback]; rfl
    rw [fan_snd, ε]
    erw [← hmap]
    simp only [verticalNatTransOver, Functor.map_comp, Over.comp_left, Category.assoc,
      Over.map_map_left] at hnat ⊢
    erw [hnat]
    rfl
  -- Simplify RHS to `pullback.lift ... ≫ (fan Q X).snd`:
  have hrhs :
      ((Over.pullback P.p).map (Over.pullbackId.inv.app qY)).left ≫
        (α.app ((Over.pullback (𝟙 B)).obj qY) ≫
          (Over.pullback Q.p).map ((Over.mapPullbackAdj (𝟙 B)).counit.app qY) ≫
          (ExponentiableMorphism.ev Q.p).app Y).left ≫ prod.snd =
      pullback.lift
          (pullback.fst (Q.fstProj X) P.p)
          (pullback.snd (Q.fstProj X) P.p ≫ ρ)
          (by rw [fan_fst, Category.assoc, ← h, pullback.condition]) ≫
        (fan Q X).snd := by
    rw [fan_snd, ε]
    simp only [Over.comp_left, ← Category.assoc]
    congr 2
    apply pullback.hom_ext
    · simp [α, Over.pullbackMapTwoSquare, Over.mapPullbackAdj, Over.pullbackId,
        Over.mapIsoSquare, mateEquiv, TwoSquare.mk]
      exact (pullback.lift_fst ..).symm
    · simp [α, Over.pullbackMapTwoSquare, Over.mapPullbackAdj, Over.pullbackId,
        Over.mapIsoSquare, mateEquiv, TwoSquare.mk]
      exact (pullback.lift_snd ..).symm
  exact hlhs.symm.trans (hleft.trans hrhs)

set_option backward.isDefEq.respectTransparency false in
lemma snd'_verticalNatTrans_app {Γ : C} (X : C) (pair : Γ ⟶ Q @ X) {R f g}
    (H : IsPullback (P := R) f g (Equiv.fst Q X pair) Q.p) {R' f' g'}
    (H' : IsPullback (P := R') f' g' (Equiv.fst Q X pair) P.p) :
    Equiv.snd' P X (pair ≫ (verticalNatTrans P Q ρ h).app X) (by
      rw [← fst_verticalNatTrans_app] at H'
      exact H') =
    (H.lift f' (g' ≫ ρ) (by simp [H'.w, h])) ≫
    Equiv.snd' Q X pair H := by
  have h1 : pullback.lift (f' ≫ pair ≫ (verticalNatTrans P Q ρ h).app X) g'
        (by simpa only [Equiv.fst_eq, fan_fst, Category.assoc] using
          (show f' ≫ (pair ≫ (verticalNatTrans P Q ρ h).app X) ≫ P.fstProj X = g' ≫ P.p by
            erw [Category.assoc, verticalNatTrans_app_comp_fstProj, ← Equiv.fst_eq]; exact H'.w)) =
      pullback.lift (f' ≫ pair) g' (by simpa only [Equiv.fst_eq, Category.assoc] using H'.w) ≫
        pullback.lift
          (pullback.fst (Q.fstProj X) P.p ≫ (verticalNatTrans P Q ρ h).app X)
          (pullback.snd (Q.fstProj X) P.p)
          (by erw [Category.assoc, verticalNatTrans_app_comp_fstProj, pullback.condition]) := by
    apply pullback.hom_ext <;> simp
  have h2 : H.lift f' (g' ≫ ρ) (by simp [H'.w, h]) ≫
        pullback.lift (f ≫ pair) g (by simpa only [Equiv.fst_eq, fan_fst, Category.assoc] using H.w) =
      pullback.lift (f' ≫ pair) g' (by simpa only [Equiv.fst_eq, Category.assoc] using H'.w) ≫
        pullback.lift
          (pullback.fst (Q.fstProj X) P.p)
          (pullback.snd (Q.fstProj X) P.p ≫ ρ)
          (by rw [Category.assoc, ← h, pullback.condition]) := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  rw [Equiv.snd'_eq, Equiv.snd'_eq]
  exact (congrArg (· ≫ (fan P X).snd) h1).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (pullback.lift (f' ≫ pair) g' _ ≫ ·)
          (fan_snd_verticalNatTrans P Q ρ h X)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (fan Q X).snd) h2.symm).trans
            (Category.assoc _ _ _)))))

lemma mk'_comp_verticalNatTrans_app {Γ : C} (X : C) (b : Γ ⟶ B) {R f g}
    (H : IsPullback (P := R) f g b Q.p) (x : R ⟶ X) {R' f' g'}
    (H' : IsPullback (P := R') f' g' b P.p) :
    Equiv.mk' Q X b H x ≫ (verticalNatTrans P Q ρ h).app X = Equiv.mk' P X b H'
    (H.lift f' (g' ≫ ρ) (by simp [H'.w, h]) ≫ x) := by
  have hfst : Equiv.fst P X (Equiv.mk' Q X b H x ≫ (verticalNatTrans P Q ρ h).app X) =
      Equiv.fst P X (Equiv.mk' P X b H' (H.lift f' (g' ≫ ρ) (by simp [H'.w, h]) ≫ x)) := by
    rw [fst_verticalNatTrans_app, Equiv.fst_mk', Equiv.fst_mk']
  apply Equiv.ext' P X (R := R') (f := f') (g := g')
    (by rw [fst_verticalNatTrans_app, Equiv.fst_mk']; exact H') hfst
  rw [snd'_verticalNatTrans_app P Q ρ h X (Equiv.mk' Q X b H x)
    (by rw [Equiv.fst_mk']; exact H) (by rw [Equiv.fst_mk']; exact H')]
  rw [Equiv.snd'_mk', Equiv.snd'_mk']
  congr 1
  apply H.hom_ext <;> simp

end

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] [HasTerminal C] {E B : C}

instance preservesConnectedLimitsOfShape_of_hasLimitsOfShape {J : Type v₁} [SmallCategory J]
  [IsConnected J] [HasLimitsOfShape J C] (P : UvPoly E B) :
    PreservesLimitsOfShape J (P.functor) := by
  unfold UvPoly.functor
  infer_instance

theorem preservesPullbacks (P : UvPoly E B)
    {Pb X Y Z : C} (fst : Pb ⟶ X) (snd : Pb ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (h: IsPullback fst snd f g) :
    IsPullback (P.functor.map fst) (P.functor.map snd) (P.functor.map f) (P.functor.map g) :=
    P.functor.map_isPullback h


end CategoryTheory.UvPoly

/-
Copyright (c) 2024 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten, Joseph Hua
-/
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.Limits
import HoTTLean.ForMathlib.CategoryTheory.Comma.Over.Pushforward

/-!
# Pushforward and partial adjunction in `P.Over Q X`

This file extends `Mathlib.CategoryTheory.MorphismProperty.OverAdjunction` with helper lemmas
for `Over.forget`, `Over.pullbackCongr`, `Over.mapPullbackAdj`, and the partial pushforward
adjunction `Over.pullback P ⊤ f ⊣ pushforward P f`.
-/

namespace CategoryTheory.MorphismProperty

open Limits

variable {T : Type*} [Category T] (P Q : MorphismProperty T)
variable {X Y Z : T}

section Map

lemma Over.forget_preimage {S : T} {X Y : P.Over ⊤ S}
    (g : (Over.forget P ⊤ S).obj X ⟶ (Over.forget P ⊤ S).obj Y) :
    (Functor.FullyFaithful.ofFullyFaithful (Over.forget P ⊤ S)).preimage g =
    Over.homMk g.left (CategoryTheory.Over.w g) trivial := by
  apply (Over.forget P ⊤ S).map_injective
  rw [Functor.FullyFaithful.map_preimage]
  rfl

end Map

section Pullback

variable {P} {Q}

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma Over.pullbackCongr_hom_app_left [Q.IsMultiplicative] [Q.IsStableUnderBaseChange]
    {f g : X ⟶ Y} [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
    (h : f = g) (A : P.Over Q Y) :
    haveI : P.HasPullbacksAlong g := by subst h; infer_instance
    ((Over.pullbackCongr (P := P) (Q := Q) h).hom.app A).left =
    (pullback.congrHom rfl h).hom := by
  subst h
  simp [Over.pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma Over.pullbackCongr_inv_app_left [Q.IsMultiplicative] [Q.IsStableUnderBaseChange]
    {f g : X ⟶ Y} [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
    (h : f = g) (A : P.Over Q Y) :
    haveI : P.HasPullbacksAlong g := by subst h; infer_instance
    ((Over.pullbackCongr (P := P) (Q := Q) h).inv.app A).left =
    (pullback.congrHom rfl h).inv := by
  subst h
  simp [Over.pullbackCongr]

end Pullback

section Adjunction

variable {P Q} [P.IsStableUnderComposition] [Q.IsMultiplicative] [Q.IsStableUnderBaseChange]
variable (f : X ⟶ Y) [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
  [Q.HasOfPostcompProperty Q] (hPf : P f) (hQf : Q f)
  (A : P.Over Q X) (B : P.Over Q Y)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma Over.mapPullbackAdj_unit_app_left :
    ((Over.mapPullbackAdj P Q f hPf hQf).unit.app A).left =
    pullback.lift (𝟙 A.left) A.hom (by cat_disch) := by
  simp only [Over.mapPullbackAdj_unit_app]
  apply pullback.hom_ext
  · have h1 : pullback.lift (𝟙 A.left) A.hom (by simp) ≫
        pullback.fst ((Over.map Q hPf).obj A).hom f = 𝟙 A.left := by
      simp
    exact h1.trans (pullback.lift_fst _ _ _).symm
  · have h2 : pullback.lift (𝟙 A.left) A.hom (by simp) ≫
        pullback.snd ((Over.map Q hPf).obj A).hom f = A.hom := by
      simp
    exact h2.trans (pullback.lift_snd _ _ _).symm

@[simp]
lemma Over.mapPullbackAdj_counit_app_left :
    ((Over.mapPullbackAdj P Q f hPf hQf).counit.app B).left =
    pullback.fst B.hom f := by
  simp only [Over.mapPullbackAdj_counit_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma Over.mapPullbackAdj_homEquiv_apply_left (g : (Over.map Q hPf).obj A ⟶ B) :
    ((Over.mapPullbackAdj P Q f hPf hQf).homEquiv A B g).left =
    pullback.lift g.left A.hom (by cat_disch) := by
  simp only [Adjunction.homEquiv_unit]
  dsimp [Over.pullback]
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, Over.mapPullbackAdj_unit_app_left,
      pullback.lift_fst_assoc, Category.id_comp, pullback.lift_fst]
  · erw [Category.assoc, pullback.lift_snd, Over.mapPullbackAdj_unit_app_left,
      pullback.lift_snd, pullback.lift_snd]

@[simp]
lemma Over.mapPullbackAdj_homEquiv_symm_apply_left (g : A ⟶ (Over.pullback P Q f).obj B) :
    (((Over.mapPullbackAdj P Q f hPf hQf).homEquiv A B).symm g).left =
    g.left ≫ pullback.fst B.hom f := by
  simp only [Adjunction.homEquiv_counit]
  rfl

end Adjunction

/-- Pushforward along a morphism `f` (for which all pullbacks exist) exists relative to `P`
when pushforwards exist along `f` for all morphisms satisfying `P`. -/
protected class HasPushforwardsAlong {S S' : T} (f : S ⟶ S') [hpb : HasPullbacksAlong f] where
  hasPushforward : ∀ {W} (h : W ⟶ S), P h → HasPushforward f (.mk h)

lemma hasPullbacksAlong_of_hasPullbacks {Q : MorphismProperty T} [Q.HasPullbacks]
    {S S' : T} {q : S ⟶ S'} (hq : Q q) : HasPullbacksAlong q :=
  fun h => have := (Q.hasPullback h hq); hasPullback_symmetry q h

variable {P Q} in
lemma hasPullbacksAlong_of_hasPullbacks' [Q.HasPullbacks] {S S' : T} {f : S ⟶ S'} (hf : Q f) :
    P.HasPullbacksAlong f where
  hasPullback g _ := hasPullbacksAlong_of_hasPullbacks hf g

/-- Morphisms satisfying `P` have pushforwards along morphisms satisfying `Q`.
We require that `[Q.HasPullbacks]` so that we can define the universal property of
pushforward along `p` relative to the pullback.
-/
protected class HasPushforwards [Q.HasPullbacks] : Prop where
  hasPushforwardsAlong : ∀ {S S' : T} (q : S ⟶ S') (hq : Q q),
    have : HasPullbacksAlong q := hasPullbacksAlong_of_hasPullbacks hq
    P.HasPushforwardsAlong q

/-- Morphisms satisfying `P` are stable under pushforward along morphism `q`
if whenever pushforward along `q` exists it is in `P`. -/
class IsStableUnderPushforwardsAlong {S S' : T} (q : S ⟶ S') [HasPullbacksAlong q] : Prop where
  of_isPushforward {X Y : T} (f : X ⟶ S) (hf : P f) {g : Y ⟶ S'}
    (isPushforward : IsPushforward q (.mk f) (.mk g)) : P g

lemma IsStableUnderPushforwardsAlong.of_respectsIso [P.RespectsIso] {S S' : T} (q : S ⟶ S')
    [HasPullbacksAlong q] (g : {X : T} → (f : X ⟶ S) → P f → Over S')
    (pg : {X : T} → (f : X ⟶ S) → (pf : P f) → P (g f pf).hom)
    (isPushforward : {X : T} → (f : X ⟶ S) → (pf : P f) → IsPushforward q (.mk f) (g f pf)) :
    P.IsStableUnderPushforwardsAlong q where
  of_isPushforward f pf g' isPushforward' :=
    haveI : IsIso ((isPushforward f pf).uniqueUpToIso isPushforward').inv.left :=
      (CategoryTheory.Over.forget S').map_isIso _
    have : g' = ((isPushforward f pf).uniqueUpToIso isPushforward').inv.left ≫ (g f pf).hom :=
      by cat_disch
    this ▸ RespectsIso.precomp _ _ _ (pg ..)

/-- Morphisms satisfying `P` are stable under pushforward along morphisms satisfying `Q`
if whenever pushforward along a morphism in `Q` exists it is in `P`. -/
class IsStableUnderPushforwards [Q.HasPullbacks] : Prop where
  of_isPushforward {S S' : T} (q : S ⟶ S') (hq : Q q) :
    have : HasPullbacksAlong q := hasPullbacksAlong_of_hasPullbacks hq
    IsStableUnderPushforwardsAlong P q

noncomputable section

/-- Lift `P.Over ⊤ S` into the partial right adjoint source of `CategoryTheory.Over.pullback q`. -/
abbrev pushforwardPartial.lift {S S' : T} (q : S ⟶ S')
    [HasPullbacksAlong q] [P.HasPushforwardsAlong q] :
    P.Over ⊤ S ⥤ (CategoryTheory.Over.pullback q).PartialRightAdjointSource :=
  ObjectProperty.lift _ (Over.forget P ⊤ S)
    (fun X => HasPushforwardsAlong.hasPushforward X.hom X.prop)

/-- If `P` has pushforwards along `q` then there is a partial right adjoint `P.Over ⊤ S ⥤ Over S'`
of the pullback functor `pullback q : Over S' ⥤ Over S`.
-/
noncomputable def pushforwardPartial {S S' : T} (q : S ⟶ S') [HasPullbacksAlong q]
    [P.HasPushforwardsAlong q] : P.Over ⊤ S ⥤ Over S' :=
  pushforwardPartial.lift P q ⋙ (CategoryTheory.Over.pullback q).partialRightAdjoint

/-- When `P` has pushforwards along `Q` and is stable under pushforwards along `Q`,
the pushforward functor along any morphism `q` satisfying `Q` can be defined. -/
noncomputable def pushforward {S S' : T} (q : S ⟶ S') [HasPullbacksAlong q]
    [P.HasPushforwardsAlong q] [P.IsStableUnderPushforwardsAlong q] :
    P.Over ⊤ S ⥤ P.Over ⊤ S' :=
  Comma.lift (pushforwardPartial P q) (fun X =>
    IsStableUnderPushforwardsAlong.of_isPushforward (q := q) X.hom X.prop
      ((have : HasPushforward q X.toComma := HasPushforwardsAlong.hasPushforward _ X.prop
        pushforward.isPushforward q (X.toComma))))
    (by simp) (by simp)

/-- `pushforward P q ⋙ Over.forget P ⊤ S'` equals `pushforwardPartial P q`. -/
def pushforwardCompForget {S S' : T} (q : S ⟶ S') [HasPullbacksAlong q]
    [P.HasPushforwardsAlong q] [P.IsStableUnderPushforwardsAlong q] :
    pushforward P q ⋙ Over.forget _ _ _ ≅ pushforwardPartial P q :=
  Iso.refl _

section homEquiv

variable {P} {S S' : T} {q : S ⟶ S'} [HasPullbacksAlong q]
  [P.HasPushforwardsAlong q] [P.IsStableUnderPushforwardsAlong q]

/-- The pushforward functor is a partial right adjoint to pullback in the sense that
there is a natural bijection of hom-sets `T / S (pullback q X, Y) ≃ T / S' (X, pushforward q Y)`. -/
def pushforward.homEquiv {X : Over S'} {Y : P.Over ⊤ S} :
    (X ⟶ (Over.forget P ⊤ S').obj ((pushforward P q).obj Y)) ≃
    ((CategoryTheory.Over.pullback q).obj X ⟶ (Over.forget P ⊤ S).obj Y) :=
  Functor.partialRightAdjointHomEquiv ..

@[reassoc]
lemma pushforward.homEquiv_comp {X X' : Over S'} {Y : P.Over ⊤ S}
    (f : X' ⟶ (Over.forget P ⊤ S').obj ((pushforward P q).obj Y)) (g : X ⟶ X') :
    pushforward.homEquiv (g ≫ f) =
    (CategoryTheory.Over.pullback q).map g ≫ homEquiv f :=
  Functor.partialRightAdjointHomEquiv_comp ..

@[reassoc]
lemma pushforward.homEquiv_map_comp {X : Over S'} {Y Y' : P.Over ⊤ S}
    (f : X ⟶ (Over.forget P ⊤ S').obj ((pushforward P q).obj Y)) (g : Y ⟶ Y') :
    homEquiv (f ≫ (Over.forget P ⊤ S').map ((P.pushforward q).map g)) =
    homEquiv f ≫ (Over.forget P ⊤ S).map g :=
  Functor.partialRightAdjointHomEquiv_map_comp ..

@[reassoc]
lemma pushforward.homEquiv_symm_comp {X : Over S'} {Y Y' : P.Over ⊤ S}
    (f : (CategoryTheory.Over.pullback q).obj X ⟶ (Over.forget P ⊤ S).obj Y) (g : Y ⟶ Y') :
    homEquiv.symm f ≫ (Over.forget P ⊤ S').map ((P.pushforward q).map g) =
    homEquiv.symm (f ≫ (Over.forget P ⊤ S).map g) :=
  Functor.partialRightAdjointHomEquiv_symm_comp ..

@[reassoc]
lemma pushforward.homEquiv_comp_symm {X X' : Over S'} {Y : P.Over ⊤ S}
    (f : (CategoryTheory.Over.pullback q).obj X' ⟶ (Over.forget P ⊤ S).obj Y) (g : X ⟶ X') :
    g ≫ homEquiv.symm f =
    homEquiv.symm ((CategoryTheory.Over.pullback q).map g ≫ f) :=
  Functor.partialRightAdjointHomEquiv_comp_symm ..

/-- Profunctor isomorphism witnessing `pushforward.homEquiv`. -/
def pushforward.homIso : Over.forget P ⊤ S ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    (CategoryTheory.Over.pullback q).op ≅ P.pushforward q ⋙ Over.forget P ⊤ S' ⋙ yoneda :=
  (NatIso.ofComponents
    (fun _ => NatIso.ofComponents (fun _ => homEquiv.toIso)
      (fun {_ _} _ => by
        apply ConcreteCategory.hom_ext
        intro _
        dsimp [Equiv.toIso]
        exact homEquiv_comp _ _))
    (fun {_ _} _ => by
      apply NatTrans.ext
      funext _
      apply ConcreteCategory.hom_ext
      intro _
      dsimp [Equiv.toIso]
      exact homEquiv_map_comp _ _)).symm

end homEquiv

section

open MorphismProperty.Over

variable {P} [P.IsStableUnderBaseChange] {S S' : T} {f : S ⟶ S'}
  [HasPullbacksAlong f] [P.HasPushforwardsAlong f] [P.IsStableUnderPushforwardsAlong f]

/-- Hom-set equivalence for the `pullback ⊣ pushforward` adjunction. -/
def pullbackPushforwardAdjunctionHomEquiv (X : P.Over ⊤ S') (Y : P.Over ⊤ S) :
    ((Over.pullback P ⊤ f).obj X ⟶ Y) ≃ (X ⟶ (P.pushforward f).obj Y) :=
  calc ((pullback P ⊤ f).obj X ⟶ Y)
    _ ≃ ((Over.forget P ⊤ S).obj ((pullback P ⊤ f).obj X) ⟶ (Over.forget P ⊤ S).obj Y) :=
      (Functor.FullyFaithful.ofFullyFaithful (Over.forget P ⊤ S)).homEquiv
    _ ≃ ((CategoryTheory.Over.pullback f).obj ((Over.forget P ⊤ S').obj X) ⟶
        (Over.forget P ⊤ S).obj Y) :=
      Iso.homCongr (Iso.refl _) (Iso.refl _)
    _ ≃ ((Over.forget P ⊤ S').obj X ⟶ (Over.forget P ⊤ S').obj ((P.pushforward f).obj Y)) :=
      pushforward.homEquiv.symm
    _ ≃ (X ⟶ (P.pushforward f).obj Y) :=
      (Functor.FullyFaithful.ofFullyFaithful (Over.forget P ⊤ S')).homEquiv.symm

@[simp]
lemma pullbackPushforwardAdjunctionHomEquiv_apply {X : P.Over ⊤ S'} {Y : P.Over ⊤ S}
    (g : (Over.pullback P ⊤ f).obj X ⟶ Y) :
    (Over.forget P ⊤ S').map (pullbackPushforwardAdjunctionHomEquiv X Y g) =
    pushforward.homEquiv.symm ((Over.forget P ⊤ S).map g) := by
  dsimp [pullbackPushforwardAdjunctionHomEquiv, Trans.trans]
  rw [Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  dsimp [Iso.homCongr]
  simp only [Functor.FullyFaithful.homEquiv_apply, Category.comp_id]
  erw [Category.id_comp]
  rfl

@[simp]
lemma pullbackPushforwardAdjunctionHomEquiv_symm_apply {X : P.Over ⊤ S'} {Y : P.Over ⊤ S}
    (g : X ⟶ (P.pushforward f).obj Y) :
    (Over.forget P ⊤ S).map ((pullbackPushforwardAdjunctionHomEquiv X Y).symm g) =
    pushforward.homEquiv ((Over.forget P ⊤ S').map g) := by
  dsimp [pullbackPushforwardAdjunctionHomEquiv, Trans.trans]
  rw [Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
  dsimp [Iso.homCongr]
  simp only [Functor.FullyFaithful.homEquiv_apply, Category.comp_id]
  erw [Category.id_comp]

variable (P) (f) in
/-- The `pullback ⊣ pushforward` adjunction. -/
def pullbackPushforwardAdjunction : Over.pullback P ⊤ f ⊣ pushforward P f :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := pullbackPushforwardAdjunctionHomEquiv X Y
    homEquiv_naturality_left_symm g₁ g₂ := by
      apply (Over.forget P ⊤ S).map_injective
      simp only [Functor.map_comp, pullbackPushforwardAdjunctionHomEquiv_symm_apply]
      erw [pushforward.homEquiv_comp]
      rfl
    homEquiv_naturality_right g₁ g₂ := by
      apply (Over.forget P ⊤ S').map_injective
      simp only [Functor.map_comp, pullbackPushforwardAdjunctionHomEquiv_apply]
      erw [pushforward.homEquiv_symm_comp]
      rfl }

@[simp]
lemma pullbackPushforwardAdjunction_apply {X : P.Over ⊤ S'} {Y : P.Over ⊤ S}
    (g : (Over.pullback P ⊤ f).obj X ⟶ Y) :
    (Over.forget P ⊤ S').map ((pullbackPushforwardAdjunction P f).homEquiv X Y g) =
    pushforward.homEquiv.symm ((Over.forget P ⊤ S).map g) := by
  rw [pullbackPushforwardAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact pullbackPushforwardAdjunctionHomEquiv_apply g

@[simp]
lemma pullbackPushforwardAdjunction_symm_apply {X : P.Over ⊤ S'} {Y : P.Over ⊤ S}
    (g : X ⟶ (P.pushforward f).obj Y) :
    (Over.forget P ⊤ S).map (((pullbackPushforwardAdjunction P f).homEquiv X Y).symm g) =
    pushforward.homEquiv ((Over.forget P ⊤ S').map g) := by
  rw [pullbackPushforwardAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact pullbackPushforwardAdjunctionHomEquiv_symm_apply g

@[simp]
lemma pullbackPushforwardAdjunction_unit_app {X : P.Over ⊤ S'} :
    (Over.forget P ⊤ S').map ((pullbackPushforwardAdjunction P f).unit.app X) =
    pushforward.homEquiv.symm (𝟙 ((Over.forget P ⊤ S).obj ((Over.pullback P ⊤ f).obj X))) := by
  rw [pullbackPushforwardAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  erw [pullbackPushforwardAdjunctionHomEquiv_apply]
  simp
  rfl

@[simp]
lemma pullbackPushforwardAdjunction_counit_app {Y : P.Over ⊤ S} :
    (Over.forget P ⊤ S).map ((pullbackPushforwardAdjunction P f).counit.app Y) =
    pushforward.homEquiv (𝟙 ((Over.forget P ⊤ S').obj ((P.pushforward f).obj Y))) := by
  rw [pullbackPushforwardAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  erw [pullbackPushforwardAdjunctionHomEquiv_symm_apply]
  simp
  rfl

instance : (pullback P ⊤ f).IsLeftAdjoint :=
  Adjunction.isLeftAdjoint (pullbackPushforwardAdjunction P f)

instance : (pushforward P f).IsRightAdjoint :=
  Adjunction.isRightAdjoint (pullbackPushforwardAdjunction P f)

end

section homEquiv

variable {P} [P.HasPullbacks] [P.IsStableUnderBaseChange] {S S' : T} (i : S ⟶ S')

set_option backward.isDefEq.respectTransparency false in
/-- `MorphismProperty.Over.pullback P ⊤ i` is a partial right adjoint to `Over.map i`. -/
@[simps!]
def pullback.homEquiv {X : Over S} {Y : P.Over ⊤ S'} :
    (X ⟶ (Over.forget P ⊤ S).obj ((Over.pullback P ⊤ i).obj Y)) ≃
    ((CategoryTheory.Over.map i).obj X ⟶ (Over.forget P ⊤ S').obj Y) where
  toFun v := CategoryTheory.Over.homMk (v.left ≫ pullback.fst _ _) <| by
    have hv := CategoryTheory.Over.w v
    dsimp [Over.forget, Over.pullback] at hv ⊢
    rw [Category.assoc]
    erw [pullback.condition, reassoc_of% hv]
  invFun u := CategoryTheory.Over.homMk (pullback.lift u.left X.hom <| by
    have hu := CategoryTheory.Over.w u
    dsimp [Over.forget, CategoryTheory.Over.map_obj_hom] at hu
    exact hu) (by
      dsimp [Over.forget, Comma.forget, Over.pullback]; simp)
  left_inv v := by
    ext
    dsimp [Over.pullback]
    apply pullback.hom_ext
    · simp
    · simp
      have hv := CategoryTheory.Over.w v
      dsimp [Over.forget, Comma.forget, Over.pullback] at hv
      exact hv.symm
  right_inv u := by
    ext
    dsimp
    simp

set_option backward.isDefEq.respectTransparency false in
lemma pullback.homEquiv_comp {X X' : Over S} {Y : P.Over ⊤ S'}
    (f : X' ⟶ (Over.forget P ⊤ S).obj ((Over.pullback P ⊤ i).obj Y)) (g : X ⟶ X') :
    homEquiv i (g ≫ f) =
    (CategoryTheory.Over.map i).map g ≫ homEquiv i f := by
  ext
  dsimp [homEquiv, Over.pullback]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma pullback.homEquiv_map_comp {X : Over S} {Y Y' : P.Over ⊤ S'}
    (f : X ⟶ (Over.forget P ⊤ S).obj ((Over.pullback P ⊤ i).obj Y)) (g : Y ⟶ Y') :
    homEquiv i (f ≫ (Over.forget P ⊤ S).map ((Over.pullback P ⊤ i).map g)) =
    homEquiv i f ≫ (Over.forget P ⊤ S').map g := by
  ext
  dsimp [homEquiv, Over.pullback]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma pullback.homEquiv_symm_comp {X : Over S} {Y Y' : P.Over ⊤ S'}
    (f : (CategoryTheory.Over.map i).obj X ⟶ (Over.forget P ⊤ S').obj Y) (g : Y ⟶ Y') :
    (homEquiv i).symm f ≫ (Over.forget P ⊤ S).map ((Over.pullback P ⊤ i).map g) =
    (homEquiv i).symm (f ≫ (Over.forget P ⊤ S').map g) := by
  ext
  dsimp [homEquiv, Over.pullback]
  apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma pullback.homEquiv_comp_symm {X X' : Over S} {Y : P.Over ⊤ S'}
    (f : (CategoryTheory.Over.map i).obj X' ⟶ (Over.forget P ⊤ S').obj Y) (g : X ⟶ X') :
    g ≫ (homEquiv i).symm f =
    (homEquiv i).symm ((CategoryTheory.Over.map i).map g ≫ f) := by
  ext
  dsimp [homEquiv, Over.pullback]
  apply pullback.hom_ext <;> simp

end homEquiv

end

end CategoryTheory.MorphismProperty

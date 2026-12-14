import HoTTLean.ForMathlib.CategoryTheory.Clan
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Multivariate and univariate polynomial functors in π-clans

This file defines multivariate (`MvPoly R`) and univariate (`UvPoly R`) polynomial
endofunctors relative to a morphism property `R` (typically a `PiClan`), together with
partial adjunctions, vertical and cartesian natural transformations, polynomial composition,
and connected-limit / pullback preservation without `[HasPullbacks C]`.
-/

universe w v u v₁ u₁

noncomputable section

namespace CategoryTheory

open Category Limits MorphismProperty

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

open NatTrans MorphismProperty.Over in
set_option backward.isDefEq.respectTransparency false in
/-- The counit of the adjunction `mapPullbackAdj` is a pullback square,
since it is the pullback computed by `P.Over.pullback`. -/
lemma isCartesian_mapPullbackAdj_counit {P : MorphismProperty C} {X Y : C} {f : X ⟶ Y}
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    [P.HasPullbacksAlong f] (hPf : P f) :
    IsCartesian (mapPullbackAdj P ⊤ f hPf trivial).counit := by
  intro A B U
  apply (MorphismProperty.Over.forget P ⊤ Y).reflect_isPullback
  apply (CategoryTheory.Over.forget Y).reflect_isPullback
  apply IsPullback.flip
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map]
  dsimp [MorphismProperty.Over.forget, Comma.forget, CategoryTheory.Over.forget]
  erw [Over.map_map_left, Over.pullback_map_left, Over.mapPullbackAdj_counit_app_left,
    Over.mapPullbackAdj_counit_app_left]
  apply IsPullback.of_bot (v₂₁ := pullback.snd B.hom f) (h₃₁ := f) (v₂₂ := B.hom) _ _
    (IsPullback.of_hasPullback B.hom f)
  · have hU : (Comma.Hom.hom U).left ≫ B.hom = A.hom := Over.w U
    rw [pullback.lift_snd]
    simpa [hU] using IsPullback.of_hasPullback A.hom f
  · rw [pullback.lift_fst]

namespace PolynomialPartialAdjunction

variable {T : Type u} [Category.{v} T] {R : MorphismProperty T}
  [R.HasPullbacks] [R.IsStableUnderBaseChange]
  {E I B : T} (i : E ⟶ I) (p : E ⟶ B)
  [HasPullbacksAlong p] [R.HasPushforwardsAlong p]
  [R.IsStableUnderPushforwardsAlong p]

/-- The partial right adjoint representing a multivariate polynomial. -/
abbrev partialRightAdjoint := MorphismProperty.Over.pullback R ⊤ i ⋙ pushforward R p

/-- The left adjoint in the partial adjunction. -/
abbrev leftAdjoint := CategoryTheory.Over.pullback p ⋙ CategoryTheory.Over.map i

/-- `pullback R ⊤ i ⋙ pushforward R p` is a partial right adjoint to
`CategoryTheory.Over.pullback p ⋙ CategoryTheory.Over.map i`:
```
         pullback i       pushforward p
   R.Over I ------> R.Over E -----> R.Over B
      |               |                |
      |       ⊥       |        ⊥       |
      |               |                |
      V               V                V
     T/I <--------- T/E <------------ T/B
            map i         pullback p
```
On paper this is written `T/B (X, p_* (i^* Y)) ≃ T/I (i_! (p^* X), Y)`.
-/
def homEquiv {X : Over B} {Y : R.Over ⊤ I} :
    (X ⟶ (MorphismProperty.Over.forget R ⊤ B).obj ((partialRightAdjoint i p).obj Y)) ≃
    ((leftAdjoint i p).obj X ⟶ (MorphismProperty.Over.forget R ⊤ I).obj Y) :=
  calc (X ⟶ (MorphismProperty.Over.forget R ⊤ B).obj
        ((R.pushforward p).obj ((MorphismProperty.Over.pullback R ⊤ i).obj Y)))
    _ ≃ ((CategoryTheory.Over.pullback p).obj X ⟶
        (MorphismProperty.Over.forget R ⊤ E).obj ((MorphismProperty.Over.pullback R ⊤ i).obj Y)) :=
      pushforward.homEquiv
    _ ≃ ((CategoryTheory.Over.map i).obj ((CategoryTheory.Over.pullback p).obj X) ⟶
        (MorphismProperty.Over.forget R ⊤ I).obj Y) :=
      pullback.homEquiv _

lemma homEquiv_comp {X X' : Over B} {Y : R.Over ⊤ I}
    (f : X' ⟶ (MorphismProperty.Over.forget R ⊤ B).obj ((partialRightAdjoint i p).obj Y))
    (g : X ⟶ X') :
    homEquiv i p (g ≫ f) =
    (leftAdjoint i p).map g ≫ homEquiv i p f := by
  unfold homEquiv
  dsimp [Trans.trans]
  erw [pushforward.homEquiv_comp, pullback.homEquiv_comp]

lemma homEquiv_map_comp {X : Over B} {Y Y' : R.Over ⊤ I}
    (f : X ⟶ (MorphismProperty.Over.forget R ⊤ B).obj ((partialRightAdjoint i p).obj Y))
    (g : Y ⟶ Y') :
    homEquiv i p (f ≫ (MorphismProperty.Over.forget R ⊤ B).map ((partialRightAdjoint i p).map g)) =
    homEquiv i p f ≫ (MorphismProperty.Over.forget R ⊤ I).map g := by
  unfold homEquiv
  dsimp [Trans.trans]
  erw [pushforward.homEquiv_map_comp, pullback.homEquiv_map_comp]

lemma homEquiv_symm_comp {X : Over B} {Y Y' : R.Over ⊤ I}
    (f : (leftAdjoint i p).obj X ⟶ (MorphismProperty.Over.forget R ⊤ I).obj Y) (g : Y ⟶ Y') :
    (homEquiv i p).symm f ≫
      (MorphismProperty.Over.forget R ⊤ B).map ((partialRightAdjoint i p).map g) =
    (homEquiv i p).symm (f ≫ (MorphismProperty.Over.forget R ⊤ I).map g) := by
  unfold homEquiv
  dsimp [Trans.trans]
  erw [pushforward.homEquiv_symm_comp, pullback.homEquiv_symm_comp]

lemma homEquiv_comp_symm {X X' : Over B} {Y : R.Over ⊤ I}
    (f : (leftAdjoint i p).obj X' ⟶ (MorphismProperty.Over.forget R ⊤ I).obj Y) (g : X ⟶ X') :
    g ≫ (homEquiv i p).symm f =
    (homEquiv i p).symm ((leftAdjoint i p).map g ≫ f) := by
  unfold homEquiv
  dsimp [Trans.trans]
  erw [pushforward.homEquiv_comp_symm, pullback.homEquiv_comp_symm]

/-- The counit of the partial adjunction is given by evaluating the equivalence of hom-sets
at the identity: `counit : i_! p^* p_* i^* => Over.forget : R.Over ⊤ I ⥤ Over I`. -/
def counit :
    partialRightAdjoint i p ⋙ MorphismProperty.Over.forget R ⊤ B ⋙ leftAdjoint i p ⟶
      MorphismProperty.Over.forget R ⊤ I where
  app _ := homEquiv i p (𝟙 _)
  naturality _ _ _ := by
    change (leftAdjoint i p).map _ ≫ homEquiv i p (𝟙 _) =
      homEquiv i p (𝟙 _) ≫ (MorphismProperty.Over.forget R ⊤ I).map _
    rw [← homEquiv_comp, ← homEquiv_map_comp, Category.comp_id, Category.id_comp]

/-- A commutative diagram
```
      I
    ↗  ↖
 i /      \ i'
  /   ρ    \
 E -------> E'
  \        /
 p \      / p'
    ↘  ↙
      B
```
induces a natural transformation `partialRightAdjoint i' p' ⟶ partialRightAdjoint i p`
obtained by pasting the following 2-cells
```
        pullback i'        pushforward p'
R.Over ⊤ I ---->  R.Over ⊤ E' ----> R.Over ⊤ B
    ‖                 |                  ‖
    ‖                 |                  ‖
    ‖       ↙         |ρ*      ↙         ‖
    ‖                 |                  ‖
    ‖                 V                  ‖
R.Over ⊤ I ---->  R.Over ⊤ E  ----> R.Over ⊤ B
        pullback i         pushforward p
```
-/
def partialRightAdjointMap {E' : T} (i' : E' ⟶ I) (p' : E' ⟶ B)
    [HasPullbacksAlong p'] [R.HasPushforwardsAlong p']
    [R.IsStableUnderPushforwardsAlong p'] (ρ : E ⟶ E')
    (hi : i = ρ ≫ i') (hρ : p = ρ ≫ p') :
    partialRightAdjoint (R := R) i' p' ⟶ partialRightAdjoint i p :=
  let cellLeft :
      TwoSquare (MorphismProperty.Over.pullback R ⊤ i') (𝟭 _)
        (MorphismProperty.Over.pullback R ⊤ ρ) (MorphismProperty.Over.pullback R ⊤ i) :=
    ((MorphismProperty.Over.pullbackComp ρ i').symm ≪≫
      MorphismProperty.Over.pullbackCongr hi.symm ≪≫ (Functor.leftUnitor _).symm).hom
  let cellRight := pushforwardPullbackTwoSquare (R := R) ρ p p' (𝟙 _) (by simp [← hρ])
  Functor.whiskerLeft (partialRightAdjoint i' p') (MorphismProperty.Over.pullbackId R ⊤ B).inv ≫
    cellLeft.hComp cellRight

end PolynomialPartialAdjunction

namespace Over

set_option backward.isDefEq.respectTransparency false in
/-- When `R` has terminal objects and `X` is terminal, `R.Over ⊤ X` is equivalent to
`Over X`. -/
@[simps]
def equivalenceOfHasObjects' (R : MorphismProperty C) [R.HasObjects]
    {X : C} (hX : IsTerminal X) : R.Over ⊤ X ≌ Over X where
  functor := MorphismProperty.Over.forget _ _ _
  inverse := Comma.lift (𝟭 _) (fun _ => HasObjects.obj_mem _ hX) (by simp) (by simp)
  unitIso := NatIso.ofComponents
    (fun _ => Over.isoMk (Iso.refl _) (by dsimp; exact Category.id_comp _))
    (fun _ => by ext; simp)
  counitIso := NatIso.ofComponents
    (fun _ => CategoryTheory.Over.isoMk (Iso.refl _) (by dsimp; exact Category.id_comp _))
    (fun _ => by ext; simp)
  functor_unitIso_comp := fun _ => by ext; dsimp; exact Category.id_comp _

/-- When `R` has terminal objects and `X` is terminal, `R.Over ⊤ X` is equivalent to `C`. -/
def equivalenceOfHasObjects (R : MorphismProperty C) [R.HasObjects]
    {X : C} (hX : IsTerminal X) : R.Over ⊤ X ≌ C :=
  (equivalenceOfHasObjects' R hX).trans (Over.equivalenceOfIsTerminal hX)

variable {P : MorphismProperty C} {E B : C}

/-- Lift a morphism `p : E ⟶ B` satisfying `P` to an object of `P.Over ⊤ B`. -/
@[simps]
def ofMorphismProperty {p : E ⟶ B} (hp : P p) : P.Over ⊤ B where
  left := E
  right := ⟨⟨⟩⟩
  hom := p
  prop := hp

/-- Construct a morphism in `P.Over ⊤ B` from a commuting morphism on the underlying objects. -/
@[simps]
def homMkTop {p q : P.Over ⊤ B} (left : p.left ⟶ q.left) (hleft : left ≫ q.hom = p.hom) :
    p ⟶ q where
  left := left
  right := eqToHom (by simp)
  w := by simp [hleft]
  prop_hom_left := trivial
  prop_hom_right := trivial

/-- Convert an object `p` in `P.Over ⊤ B` to a morphism in `P.Over ⊤ O` by composing with `o`.
```
     p
 E -----> B
  \      /
   \    /o
    \  /
     VV
     O
```
-/
@[simp]
def homOfMorphismProperty [P.IsStableUnderComposition] {O : C}
    (p : P.Over ⊤ B) {o : B ⟶ O} (ho : P o) :
    (map ⊤ ho).obj p ⟶ Over.ofMorphismProperty ho :=
  Over.homMk p.hom rfl

end Over

end MorphismProperty

/-- `P : MvPoly R I O E B` is the signature for a multivariate polynomial functor,
consisting of the following maps
```
         p
      E ---> B
  i ↙         ↘ o
  I               O
```
We can lazily read this as `∑ b : B, X ^ (E b)`,
for some `X` in the (`R`-restricted) slice over `I`.

Viewing such an `X` as a family of variables `X_k` indexed by `k ∈ I`,
and `B` as a family of types `B_j` indexed by `j ∈ O`,
this gives `O`-many `I`-ary polynomials `∑ b : B_j, X_(i b) ^ (E b)`.

Typical `PiClan R` assumptions give:
- `[R.HasPullbacks] [R.IsStableUnderBaseChange]` for pullbacks along `i`, `p`, and `o`;
- `[R.IsStableUnderComposition]` for the left adjoint to pullback along `o`;
- `[HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]`
  for the partial right adjoint `R.pushforward P.p` to `CategoryTheory.Over.pullback P.p`.
-/
structure MvPoly (R : MorphismProperty C) (I O E B : C) where
  (i : E ⟶ I)
  (hi : R i)
  (p : E ⟶ B)
  (o : B ⟶ O)
  (ho : R o)

namespace MvPoly

variable {R : MorphismProperty C}

lemma isRightAdjoint_pullback {B O : C} {i : B ⟶ O} (hi : R i)
    [R.HasPullbacks] [R.IsStableUnderBaseChange] [R.IsStableUnderComposition] :
    (MorphismProperty.Over.pullback R ⊤ i).IsRightAdjoint :=
  (MorphismProperty.Over.mapPullbackAdj R ⊤ i hi trivial).isRightAdjoint

variable {I O E B : C} (P : MvPoly R I O E B) [R.HasPullbacks] [R.IsStableUnderBaseChange]
  [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]

open PolynomialPartialAdjunction

/-- (Ignoring the indexing from `i` and `o`)
This is the first projection morphism from `P @ X = ∑ b : B, X ^ (E b)` to `B`,
as an object in the `R`-restricted slice over `B`. -/
abbrev fstProj (X : R.Over ⊤ I) : R.Over ⊤ B :=
  (partialRightAdjoint P.i P.p).obj X

/-- The counit of `pullback P.p ⋙ map P.i ⊣ pullback P.i ⋙ pushforward P.p` evaluated at `X`.
Ignoring the indexing from `i` and `o`,
this can be viewed as the second projection morphism from `P @ X = ∑ b : B, X ^ (E b)`
to `X ^ (E b)`.
```
     X ----------> I
     ∧             ∧
     |             |
 sndProj           | i
     |             |
     • ----------> E
     |             |
     |    (pb)     |
     |             |p
     V    fstProj  V
   P @ X --------> B
       ⟍          |
          ⟍       |o
             ⟍    |
                ↘ V
                   O
```
-/
def sndProj (X : R.Over ⊤ I) :
    (leftAdjoint P.i P.p).obj ((MorphismProperty.Over.forget R ⊤ B).obj (fstProj P X)) ⟶
      (MorphismProperty.Over.forget R ⊤ I).obj X :=
  (counit P.i P.p).app X

section

variable {X Y : R.Over ⊤ I} (f : X ⟶ Y)

@[reassoc (attr := simp)]
lemma map_fstProj :
    ((partialRightAdjoint P.i P.p).map f).left ≫ (fstProj P Y).hom = (fstProj P X).hom :=
  MorphismProperty.Over.w _

lemma sndProj_comp_hom : (sndProj P X).left ≫ X.hom = pullback.snd _ _ ≫ P.i :=
  CategoryTheory.Over.w ((counit P.i P.p).app X)

set_option backward.isDefEq.respectTransparency false in
lemma sndProj_comp : (sndProj P X).left ≫ f.left =
    pullback.map (fstProj P X).hom P.p (fstProj P Y).hom P.p
      ((partialRightAdjoint P.i P.p).map f).left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
      (sndProj P Y).left := by
  have h := congr_arg CommaMorphism.left ((counit P.i P.p).naturality f)
  dsimp [sndProj, MorphismProperty.Over.forget, Comma.forget] at h ⊢
  simpa [pullback.map] using h.symm

end

variable [R.IsStableUnderComposition]

/-- A multivariate polynomial signature
```
         p
      E ---> B
  i ↙         ↘ o
  I               O
```
gives rise to a functor
```
                         pushforward p
                R.Over ⊤ E ---------> R.Over ⊤ B
     pullback i ↗                              ⟍ map o
             ⟋                                    ⟍
          ⟋                                          ↘
  R.Over ⊤ I                                      R.Over ⊤ O
```
-/
def functor : R.Over ⊤ I ⥤ R.Over ⊤ O :=
  MorphismProperty.Over.pullback R ⊤ P.i ⋙
    MorphismProperty.pushforward R P.p ⋙ MorphismProperty.Over.map ⊤ P.ho

/-- The action of a multivariate polynomial on objects. -/
abbrev apply : R.Over ⊤ I → R.Over ⊤ O := (functor P).obj

@[inherit_doc]
infix:90 " @ " => apply

namespace Equiv

variable {P} {Γ : Over O} {X : R.Over ⊤ I}

set_option backward.isDefEq.respectTransparency false in
/-- Extract the base component in `Over B` from a morphism into `(P @ X).toComma`. -/
def fst (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) : Over B :=
  Over.mk (pair.left ≫ (fstProj P X).hom)

/-- The domain of the dependent component `snd pair`. -/
abbrev sndDom (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) : Over I :=
  (leftAdjoint P.i P.p).obj (fst pair)

set_option backward.isDefEq.respectTransparency false in
/-- Extract the fiber component from a morphism into `(P @ X).toComma`. -/
def snd (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) :
    sndDom pair ⟶ (MorphismProperty.Over.forget R ⊤ I).obj X :=
  homEquiv P.i P.p (Over.homMk pair.left rfl)

set_option backward.isDefEq.respectTransparency false in
lemma snd_eq (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) :
    snd pair = (leftAdjoint P.i P.p).map (Over.homMk pair.left rfl) ≫ sndProj P X := by
  apply (homEquiv P.i P.p).symm.injective
  dsimp [snd]
  rw [Equiv.symm_apply_apply]
  erw [← homEquiv_comp_symm]
  simp [sndProj, counit]

/-- Construct a morphism into `(P @ X).toComma` from a pair of morphisms. -/
def mk (f : Over B) (hf : Γ = (Over.map P.o).obj f)
    (s : (leftAdjoint P.i P.p).obj f ⟶ (MorphismProperty.Over.forget R ⊤ I).obj X) :
    Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X) :=
  eqToHom hf ≫ (Over.map P.o).map ((homEquiv P.i P.p).symm s)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma fst_mk (f : Over B) (hf : Γ = (Over.map P.o).obj f)
    (s : (leftAdjoint P.i P.p).obj f ⟶ (MorphismProperty.Over.forget R ⊤ I).obj X) :
    fst (mk f hf s) = f := by
  subst hf
  dsimp [fst, mk]
  simp only [Category.id_comp]
  exact congrArg Over.mk (CategoryTheory.Over.w ((homEquiv P.i P.p).symm s))

set_option backward.isDefEq.respectTransparency false in
lemma snd_mk (f : Over B) (hf : Γ = (Over.map P.o).obj f)
    (s : (leftAdjoint P.i P.p).obj f ⟶ (MorphismProperty.Over.forget R ⊤ I).obj X) :
    snd (mk f hf s) = eqToHom (by dsimp [sndDom]; rw [fst_mk]) ≫ s := by
  subst hf
  have hfst : fst (mk f rfl s) = f := fst_mk f rfl s
  calc snd (mk f rfl s)
    _ = (leftAdjoint P.i P.p).map (eqToHom hfst) ≫ s := by
      apply (homEquiv P.i P.p).symm.injective
      dsimp [snd]
      rw [Equiv.symm_apply_apply]
      erw [← homEquiv_comp_symm]
      ext
      simp [mk]
    _ = eqToHom (by dsimp [sndDom]; rw [hfst]) ≫ s := by
      simp only [eqToHom_map]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma map_fst (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) :
    (Over.map P.o).obj (fst pair) = Γ := by
  have h := Over.w pair
  dsimp [fst]
  change Over.mk ((pair.left ≫ ((MorphismProperty.Over.forget R ⊤ B).obj
    (fstProj P X)).hom) ≫ P.o) = Γ
  rw [Category.assoc]
  exact congrArg Over.mk h

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma eta (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (P @ X)) :
    mk (fst pair) (by simp) (snd pair) = pair := by
  ext
  dsimp [mk, snd]
  erw [Equiv.symm_apply_apply]
  simp

end Equiv

/-- `P.functor` preserves any connected limit whose `Over.forget` image is a limit in
`CategoryTheory.Over I`.

Note that unconditional `PreservesLimitsOfShape WalkingCospan P.functor` fails when `I` is not
terminal (e.g., on `(Grpd, SplitIsofibration)` via `Over.map ⊤ P.ho`). -/
noncomputable def isLimit_forget_functor_of_isLimit_forget
    {J : Type*} [Category J] [IsConnected J]
    {D : J ⥤ R.Over ⊤ I} {c : Cone D}
    (hc : IsLimit ((MorphismProperty.Over.forget R ⊤ I).mapCone c)) :
    IsLimit ((MorphismProperty.Over.forget R ⊤ O).mapCone ((MvPoly.functor P).mapCone c)) :=
  MorphismProperty.Over.isLimit_forget_map_mapCone R P.ho
    (isLimit_forget_pushforward_mapCone (q := P.p)
      (MorphismProperty.Over.isLimit_forget_pullback_mapCone P.i hc))

/-- `P.functor` sends a connected cone in `R.Over ⊤ I` whose `Over.forget` image is a limit in
`CategoryTheory.Over I` to a limit cone in `R.Over ⊤ O`. -/
noncomputable def isLimit_functor_of_isLimit_forget
    {J : Type*} [Category J] [IsConnected J]
    {D : J ⥤ R.Over ⊤ I} {c : Cone D}
    (hc : IsLimit ((MorphismProperty.Over.forget R ⊤ I).mapCone c)) :
    IsLimit ((MvPoly.functor P).mapCone c) :=
  isLimitOfReflects (MorphismProperty.Over.forget R ⊤ O)
    (P.isLimit_forget_functor_of_isLimit_forget hc)

/-- `P.functor` maps squares whose `Over.forget` image is a pullback in `CategoryTheory.Over I`
to pullback squares in `CategoryTheory.Over O`. -/
lemma isPullback_forget_map_of_isPullback_forget
    {W X Y Z : R.Over ⊤ I} {fst : W ⟶ X} {snd : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (hp : IsPullback
      ((MorphismProperty.Over.forget R ⊤ I).map fst)
      ((MorphismProperty.Over.forget R ⊤ I).map snd)
      ((MorphismProperty.Over.forget R ⊤ I).map u)
      ((MorphismProperty.Over.forget R ⊤ I).map v)) :
    IsPullback
      ((MorphismProperty.Over.forget R ⊤ O).map ((MvPoly.functor P).map fst))
      ((MorphismProperty.Over.forget R ⊤ O).map ((MvPoly.functor P).map snd))
      ((MorphismProperty.Over.forget R ⊤ O).map ((MvPoly.functor P).map u))
      ((MorphismProperty.Over.forget R ⊤ O).map ((MvPoly.functor P).map v)) := by
  let c : PullbackCone u v := PullbackCone.mk fst snd (by
    apply (MorphismProperty.Over.forget R ⊤ I).map_injective
    simp only [Functor.map_comp]
    exact hp.w)
  have hc : IsLimit ((MorphismProperty.Over.forget R ⊤ I).mapCone c) :=
    (PullbackCone.isLimitMapConeEquiv c (MorphismProperty.Over.forget R ⊤ I)).symm hp.isLimit
  exact ⟨⟨by
      simp only [← Functor.map_comp]
      exact congrArg (fun k => (MorphismProperty.Over.forget R ⊤ O).map
        ((MvPoly.functor P).map k)) c.condition⟩,
    ⟨(PullbackCone.isLimitMapConeEquiv c
        (MvPoly.functor P ⋙ MorphismProperty.Over.forget R ⊤ O)).toFun
      (P.isLimit_forget_functor_of_isLimit_forget hc)⟩⟩

/-- `P.functor` maps squares whose `Over.forget` image is a pullback in `CategoryTheory.Over I`
to pullback squares in `R.Over ⊤ O`. -/
lemma isPullback_map_of_isPullback_forget
    {W X Y Z : R.Over ⊤ I} {fst : W ⟶ X} {snd : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (hp : IsPullback
      ((MorphismProperty.Over.forget R ⊤ I).map fst)
      ((MorphismProperty.Over.forget R ⊤ I).map snd)
      ((MorphismProperty.Over.forget R ⊤ I).map u)
      ((MorphismProperty.Over.forget R ⊤ I).map v)) :
    IsPullback ((MvPoly.functor P).map fst) ((MvPoly.functor P).map snd)
      ((MvPoly.functor P).map u) ((MvPoly.functor P).map v) :=
  (MorphismProperty.Over.forget R ⊤ O).reflect_isPullback _ _ _ _
    (P.isPullback_forget_map_of_isPullback_forget hp)

/-- `P.functor` maps any square in `R.Over ⊤ I` whose underlying square in `C` is a pullback
to a pullback square in `R.Over ⊤ O`. -/
theorem preservesPullbacks
    {W X Y Z : R.Over ⊤ I} {fst : W ⟶ X} {snd : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (hp : IsPullback fst.left snd.left u.left v.left) :
    IsPullback ((MvPoly.functor P).map fst) ((MvPoly.functor P).map snd)
      ((MvPoly.functor P).map u) ((MvPoly.functor P).map v) := by
  apply P.isPullback_map_of_isPullback_forget
  exact (CategoryTheory.Over.forget I).reflect_isPullback _ _ _ _ hp

/-- A commutative triangle
```
      I
    ↗  ↖
P.i/      \Q.i
  /    ρ   \
 E -------> F
  \        /
P.p\      / Q.p
    ↘  ↙
      B
```
induces a natural transformation `Q.functor ⟶ P.functor` when `P.o = Q.o`,
obtained by pasting the following 2-cells
```
        pullback Q.i     pushforward Q.p     map Q.o
R.Over ⊤ I ---->  R.Over ⊤ F ----> R.Over ⊤ B -----> R.Over ⊤ O
    ‖                 |                  ‖                ‖
    ‖                 |                  ‖                ‖
    ‖       ↙         |ρ*      ↙         ‖       =        ‖
    ‖                 |                  ‖                ‖
    ‖                 V                  ‖                ‖
R.Over ⊤ I ---->  R.Over ⊤ E ----> R.Over ⊤ B -----> R.Over ⊤ O
        pullback P.i     pushforward P.p     map P.o
```
-/
def verticalNatTrans {F : C} (P : MvPoly R I O E B) (Q : MvPoly R I O F B)
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong Q.p] [R.HasPushforwardsAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p]
    (ρ : E ⟶ F) (hi : P.i = ρ ≫ Q.i) (hp : P.p = ρ ≫ Q.p) (ho : P.o = Q.o) :
    Q.functor ⟶ P.functor :=
  let cellMap : MorphismProperty.Over.map ⊤ Q.ho ⟶ MorphismProperty.Over.map ⊤ P.ho :=
    { app := fun X => MorphismProperty.Over.homMk (𝟙 _) (by
        change 𝟙 X.left ≫ (X.hom ≫ P.o) = X.hom ≫ Q.o
        rw [Category.id_comp, ho])
      naturality := fun _ _ _ => by
        apply MorphismProperty.Over.Hom.ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  (Functor.associator _ _ _).inv ≫
    ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp) ◫ cellMap) ≫
    (Functor.associator _ _ _).hom

section

variable {F : C} (Q : MvPoly R I O F B) [HasPullbacksAlong Q.p] [R.HasPushforwardsAlong Q.p]
  [R.IsStableUnderPushforwardsAlong Q.p]
  (ρ : E ⟶ F) (hi : P.i = ρ ≫ Q.i) (hp : P.p = ρ ≫ Q.p) (ho : P.o = Q.o)

@[simp]
lemma verticalNatTrans_app_left (X : R.Over ⊤ I) :
    ((verticalNatTrans P Q ρ hi hp ho).app X).left =
      ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app
        X).left := by
  dsimp [verticalNatTrans, MvPoly.functor]
  simp only [NatTrans.hcomp_app, MorphismProperty.Comma.comp_left, Category.id_comp,
    Category.comp_id, MorphismProperty.Over.map_map_left]
  erw [Category.id_comp]

@[reassoc (attr := simp)]
lemma verticalNatTrans_app_fstProj (X : R.Over ⊤ I) :
    ((verticalNatTrans P Q ρ hi hp ho).app X).left ≫ (P.fstProj X).hom = (Q.fstProj X).hom := by
  rw [verticalNatTrans_app_left]
  exact MorphismProperty.Over.w
    ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app X)

set_option backward.isDefEq.respectTransparency false in
lemma fst_verticalNatTrans_app {Γ : Over O} {X : R.Over ⊤ I}
    (pair : Γ ⟶ (MorphismProperty.Over.forget R ⊤ O).obj (Q @ X)) :
    Equiv.fst (pair ≫
      (MorphismProperty.Over.forget R ⊤ O).map ((verticalNatTrans P Q ρ hi hp ho).app X)) =
      Equiv.fst pair := by
  dsimp [Equiv.fst]
  congr 1
  rw [Category.assoc]
  erw [verticalNatTrans_app_fstProj P Q ρ hi hp ho X]
  rfl

omit [R.IsStableUnderComposition] in
private lemma partialRightAdjointMap_app_eq (X : R.Over ⊤ I) :
    (PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app X =
      (MorphismProperty.Over.pullbackId R ⊤ B).inv.app (Q.fstProj X) ≫
        (pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 _) (by simp [← hp])).app
          ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X) ≫
        (R.pushforward P.p).map
          (((MorphismProperty.Over.pullbackComp ρ Q.i).symm ≪≫
            MorphismProperty.Over.pullbackCongr hi.symm ≪≫
            (Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.i)).symm).hom.app X) := by
  change (MorphismProperty.Over.pullbackId R ⊤ B).inv.app (Q.fstProj X) ≫
    (𝟙 _ ≫ (pushforwardPullbackTwoSquare ρ P.p Q.p (𝟙 _) (by simp [← hp])).app
        ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X) ≫
      𝟙 _ ≫ (R.pushforward P.p).map _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

omit [R.IsStableUnderComposition] in
private lemma partialRightAdjointMap_counit_eq (X : R.Over ⊤ I) :
    (MorphismProperty.Over.pullback R ⊤ P.p).map
        ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app X) ≫
      (pullbackPushforwardAdjunction R P.p).counit.app
        ((MorphismProperty.Over.pullback R ⊤ P.i).obj X) =
    (MorphismProperty.Over.pullback R ⊤ P.p).map
        ((MorphismProperty.Over.pullbackId R ⊤ B).inv.app (Q.fstProj X)) ≫
      (pullbackPullbackTwoSquare ρ P.p Q.p (𝟙 _) (by simp [← hp])).app (Q.fstProj X) ≫
      (MorphismProperty.Over.pullback R ⊤ ρ).map
        ((pullbackPushforwardAdjunction R Q.p).counit.app
          ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X)) ≫
      ((MorphismProperty.Over.pullbackComp ρ Q.i).symm ≪≫
        MorphismProperty.Over.pullbackCongr hi.symm ≪≫
        (Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.i)).symm).hom.app X := by
  let cellLeft :
      (MorphismProperty.Over.pullback R ⊤ ρ).obj
          ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X) ⟶
        (MorphismProperty.Over.pullback R ⊤ P.i).obj X :=
    ((MorphismProperty.Over.pullbackComp ρ Q.i).symm ≪≫
      MorphismProperty.Over.pullbackCongr hi.symm ≪≫
      (Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.i)).symm).hom.app X
  have hnat := (pullbackPushforwardAdjunction R P.p).counit.naturality cellLeft
  have hmate := CategoryTheory.mateEquiv_counit
    (pullbackPushforwardAdjunction R Q.p) (pullbackPushforwardAdjunction R P.p)
    (pullbackPullbackTwoSquare ρ P.p Q.p (𝟙 _) (by simp [← hp]))
    ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X)
  rw [partialRightAdjointMap_app_eq P Q ρ hi hp X, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  erw [hnat]
  congr 1
  erw [reassoc_of% hmate]
  rfl

omit [R.IsStableUnderComposition] in
set_option backward.isDefEq.respectTransparency false in
lemma partialRightAdjointMap_comp_sndProj (X : R.Over ⊤ I) :
    pullback.map (Q.fstProj X).hom P.p (P.fstProj X).hom P.p
      ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app X).left
      (𝟙 E) (𝟙 B) (by simp) (by simp) ≫ (P.sndProj X).left =
    pullback.lift (pullback.fst (Q.fstProj X).hom P.p)
      (pullback.snd (Q.fstProj X).hom P.p ≫ ρ)
      (by rw [Category.assoc, ← hp]; exact pullback.condition) ≫
      (Q.sndProj X).left := by
  have hP_snd : (P.sndProj X).left =
      ((pullbackPushforwardAdjunction R P.p).counit.app
        ((MorphismProperty.Over.pullback R ⊤ P.i).obj X)).left ≫
        pullback.fst X.hom P.i := by
    dsimp [sndProj, counit]
    unfold PolynomialPartialAdjunction.homEquiv
    dsimp [Trans.trans]
    rw [← pullbackPushforwardAdjunction_counit_app]
    simp [MorphismProperty.pullback.homEquiv]
  have hQ_snd : (Q.sndProj X).left =
      ((pullbackPushforwardAdjunction R Q.p).counit.app
        ((MorphismProperty.Over.pullback R ⊤ Q.i).obj X)).left ≫
        pullback.fst X.hom Q.i := by
    dsimp [sndProj, counit]
    unfold PolynomialPartialAdjunction.homEquiv
    dsimp [Trans.trans]
    rw [← pullbackPushforwardAdjunction_counit_app]
    simp [MorphismProperty.pullback.homEquiv]
  have hmap : pullback.map (Q.fstProj X).hom P.p (P.fstProj X).hom P.p
      ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app X).left
      (𝟙 E) (𝟙 B) (by simp) (by simp) =
      ((MorphismProperty.Over.pullback R ⊤ P.p).map
        ((PolynomialPartialAdjunction.partialRightAdjointMap P.i P.p Q.i Q.p ρ hi hp).app
          X)).left := by
    rw [MorphismProperty.Over.pullback_map_left]
    apply pullback.hom_ext <;> simp
  have hcomp_left := congrArg (fun m => m.left ≫ pullback.fst X.hom P.i)
    (partialRightAdjointMap_counit_eq P Q ρ hi hp X)
  have hcell_fst :
      (((MorphismProperty.Over.pullbackComp ρ Q.i).symm ≪≫
        MorphismProperty.Over.pullbackCongr hi.symm ≪≫
        (Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.i)).symm).hom.app X).left ≫
          pullback.fst X.hom P.i =
      pullback.fst (pullback.snd X.hom Q.i) ρ ≫ pullback.fst X.hom Q.i := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      MorphismProperty.Comma.comp_left, Category.assoc,
      MorphismProperty.Over.pullbackComp_inv_app_left,
      MorphismProperty.Over.pullbackCongr_hom_app_left, pullback.congrHom_hom,
      Functor.leftUnitor_inv_app, MorphismProperty.Comma.id_hom, CategoryTheory.Comma.id_left,
      Category.id_comp]
    simp only [pullback.map, pullback.lift_fst, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_fst]
  rw [hmap, hP_snd, hQ_snd, ← Category.assoc]
  erw [hcomp_left]
  simp only [MorphismProperty.Comma.comp_left, Category.assoc, hcell_fst]
  rw [← Category.assoc _ _ (pullback.fst X.hom Q.i)]
  erw [MorphismProperty.Over.pullback_map_left, pullback.lift_fst]
  simp only [Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  have hL2 :
      ((pullbackPullbackTwoSquare ρ P.p Q.p (𝟙 B) (by simp [← hp])).app (Q.fstProj X)).left ≫
        pullback.fst ((MorphismProperty.Over.pullback R ⊤ Q.p).obj (Q.fstProj X)).hom ρ =
      pullback.map ((MorphismProperty.Over.pullback R ⊤ (𝟙 B)).obj (Q.fstProj X)).hom P.p
        (Q.fstProj X).hom Q.p (pullback.fst (Q.fstProj X).hom (𝟙 B)) ρ (𝟙 B)
        (by simp [MorphismProperty.Over.pullback_obj_hom, pullback.condition])
        (by simp [← hp]) := by
    rw [pullbackPullbackTwoSquare_app_left]
    erw [pullback.lift_fst]
  rw [Category.assoc, hL2]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      MorphismProperty.Over.pullbackId_inv_app_left,
      (IsPullback.id_horiz (Q.fstProj X).hom).isoPullback_hom_fst, Category.comp_id]
    rfl
  · simp only [Category.assoc, pullback.map]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
    rfl

end

open TwoSquare

/-- A cartesian map
```
               P.p
          E  -------->  B
  P.i ↙  |             |  ↘ P.o
     I   φ|    (pb)     | δ  O
  P'.i ↖ v             v  ↗ P'.o
          E' -------->  B'
               P'.p
```
induces a natural transformation between their associated functors obtained by pasting the
following 2-cells
```
        pullback P'.i      pushforward P'.p       map P'.o
R.Over I ------ >  R.Over E' --------> R.Over B' --------> R.Over O
    ‖                |                     |                  ‖
    ‖                |                     |                  ‖
    ‖       ↗    pullback φ   ↗     pullback δ     ↗          ‖
    ‖                |                     |                  ‖
    ‖                v                     v                  ‖
R.Over I ------ >  R.Over E  --------> R.Over B  --------> R.Over O
        pullback P.i       pushforward P.p        map P.o
```
-/
def cartesianNatTrans {E' B' : C} (P : MvPoly R I O E B) (P' : MvPoly R I O E' B')
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong P'.p] [R.HasPushforwardsAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (hφ : P.i = φ ≫ P'.i) (pb : IsPullback φ P.p P'.p δ)
    (hδ : δ ≫ P'.o = P.o) :
    P.functor ⟶ P'.functor :=
  let cellLeft : TwoSquare (𝟭 (R.Over ⊤ I)) (MorphismProperty.Over.pullback R ⊤ P'.i)
      (MorphismProperty.Over.pullback R ⊤ P.i) (MorphismProperty.Over.pullback R ⊤ φ) :=
    (Functor.leftUnitor _ ≪≫ MorphismProperty.Over.pullbackCongr hφ ≪≫
      MorphismProperty.Over.pullbackComp φ P'.i).hom
  let cellMid : TwoSquare (MorphismProperty.Over.pullback R ⊤ φ)
      (R.pushforward P'.p) (R.pushforward P.p) (MorphismProperty.Over.pullback R ⊤ δ) :=
    (pushforwardPullbackIso φ P.p P'.p δ pb).inv
  let cellRight : TwoSquare (MorphismProperty.Over.pullback R ⊤ δ)
      (MorphismProperty.Over.map ⊤ P'.ho) (MorphismProperty.Over.map ⊤ P.ho) (𝟭 _) :=
    (pullbackMapTwoSquare R P.o δ (𝟙 _) P'.o P'.ho P.ho (by simp [hδ])) ≫
      Functor.whiskerLeft _ (MorphismProperty.Over.pullbackId R ⊤ O).hom
  cellLeft ≫ᵥ cellMid ≫ᵥ cellRight

lemma cartesianNatTrans_app_left {E' B' : C} (P : MvPoly R I O E B) (P' : MvPoly R I O E' B')
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong P'.p] [R.HasPushforwardsAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (hφ : P.i = φ ≫ P'.i) (pb : IsPullback φ P.p P'.p δ)
    (hδ : δ ≫ P'.o = P.o) (X : R.Over ⊤ I) :
    ((cartesianNatTrans P P' δ φ hφ pb hδ).app X).left =
      ((R.pushforward P.p).map
        (((Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.i) ≪≫
          MorphismProperty.Over.pullbackCongr hφ ≪≫
          MorphismProperty.Over.pullbackComp φ P'.i).hom).app X)).left ≫
      ((pushforwardPullbackIso φ P.p P'.p δ pb).inv.app
        ((MorphismProperty.Over.pullback R ⊤ P'.i).obj X)).left ≫
      ((pullbackMapTwoSquare R P.o δ (𝟙 _) P'.o P'.ho P.ho (by simp [hδ])).app
        ((R.pushforward P'.p).obj ((MorphismProperty.Over.pullback R ⊤ P'.i).obj X))).left ≫
      ((MorphismProperty.Over.pullbackId R ⊤ O).hom.app
        ((MorphismProperty.Over.map ⊤ P'.ho).obj
          ((R.pushforward P'.p).obj ((MorphismProperty.Over.pullback R ⊤ P'.i).obj X)))).left := by
  dsimp [cartesianNatTrans, TwoSquare.vComp, TwoSquare.natTrans, TwoSquare.mk]
  simp only [Category.id_comp, Category.comp_id, MorphismProperty.Over.map_map_left]
  rfl

open NatTrans in
theorem isCartesian_cartesianNatTrans {E' B' : C} (P : MvPoly R I O E B) (P' : MvPoly R I O E' B')
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong P'.p] [R.HasPushforwardsAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (hφ : P.i = φ ≫ P'.i) (pb : IsPullback φ P.p P'.p δ)
    (hδ : δ ≫ P'.o = P.o) :
    (cartesianNatTrans P P' δ φ hφ pb hδ).IsCartesian :=
  IsCartesian.vCompIsIso <|
  IsCartesian.vCompIsIso <|
  IsCartesian.comp
    (isCartesian_pullbackMapTwoSquare ..)
    (IsCartesian.whiskerLeft (isCartesian_of_isIso _) _)

end MvPoly

/-- `P : UvPoly R E B` is the type of signatures for univariate polynomial functors
```
         p
      E ---> B
```
We read this as `∑ b : B, X ^ (E b)`,
for some `R`-object `X` (meaning the unique map to the terminal object is in `R`).

This notion of polynomial makes sense when `R` is a π-clan.
Typical instances used are:
- `[R.IsStableUnderBaseChange] [R.HasPullbacks]` for pullbacks of `R`-maps along `p`;
- `[R.IsStableUnderComposition]` and `[R.HasObjects]` with `[ChosenTerminal C]`
  for the left adjoint to pullback along `B ⟶ 1`;
- `[R.IsStableUnderPushforwards R] [R.HasPushforwards R]` for pushforwards along `p`.
-/
structure UvPoly (R : MorphismProperty C) (E B : C) where
  (p : E ⟶ B)
  (morphismProperty : R p)

namespace UvPoly

section

variable {R : MorphismProperty C} [ChosenTerminal C] [R.HasObjects]
open ChosenTerminal

lemma isTerminal_from (X : C) : R (isTerminal.from X) :=
  HasObjects.obj_mem _ ChosenTerminal.isTerminal

lemma hasPullbacksAlong_isTerminal_from [R.HasPullbacks] (X : C) :
    HasPullbacksAlong (isTerminal.from X) :=
  hasPullbacksAlong_of_hasPullbacks (isTerminal_from (R := R) X)

abbrev toOverTerminal : C ⥤ R.Over ⊤ (𝟭_ C) :=
  (MorphismProperty.Over.equivalenceOfHasObjects R isTerminal).inverse

abbrev fromOverTerminal : R.Over ⊤ (𝟭_ C) ⥤ C :=
  (MorphismProperty.Over.equivalenceOfHasObjects R isTerminal).functor

@[simp]
lemma toOverTerminal_obj_left (X : C) : (toOverTerminal (R := R).obj X).left = X := rfl

@[simp]
lemma toOverTerminal_obj_toComma_left (X : C) :
    ((toOverTerminal (R := R).obj X).toComma).left = X := rfl

@[simp]
lemma forget_toOverTerminal_obj_left (X : C) :
    ((MorphismProperty.Over.forget R ⊤ (𝟭_ C)).obj (toOverTerminal (R := R).obj X)).left = X :=
  rfl

@[simp]
lemma toOverTerminal_obj_hom (X : C) :
    (toOverTerminal (R := R).obj X).hom = isTerminal.from X := rfl

@[simp]
lemma toOverTerminal_map_left {X Y : C} (f : X ⟶ Y) :
    (toOverTerminal (R := R).map f).left = f := rfl

@[simp]
lemma fromOverTerminal_obj (X : R.Over ⊤ (𝟭_ C)) :
    (fromOverTerminal (R := R)).obj X = X.left := rfl

@[simp]
lemma fromOverTerminal_map {X Y : R.Over ⊤ (𝟭_ C)} (f : X ⟶ Y) :
    (fromOverTerminal (R := R)).map f = f.left := rfl

variable {E B : C} (P : UvPoly R E B)
  [R.IsStableUnderComposition] [R.HasPullbacks] [R.IsStableUnderBaseChange]
  [HasPullbacksAlong P.p] [R.IsStableUnderPushforwardsAlong P.p] [R.HasPushforwardsAlong P.p]

instance (P : UvPoly R E B) : HasPullbacksAlong P.p :=
  hasPullbacksAlong_of_hasPullbacks P.morphismProperty

instance (P : UvPoly R E B) [R.HasPushforwards R] : R.HasPushforwardsAlong P.p :=
  HasPushforwards.hasPushforwardsAlong P.p P.morphismProperty

instance (P : UvPoly R E B) [R.IsStableUnderPushforwards R] :
    R.IsStableUnderPushforwardsAlong P.p :=
  IsStableUnderPushforwards.of_isPushforward P.p P.morphismProperty

instance (P : UvPoly R E B) {Γ : C} (A : Γ ⟶ B) : HasPullback P.p A :=
  hasPullback_symmetry _ _

@[simps]
def mvPoly : MvPoly R (𝟭_ C) (𝟭_ C) E B where
  i := isTerminal.from _
  hi := isTerminal_from _
  p := P.p
  o := isTerminal.from _
  ho := isTerminal_from _

instance : HasPullbacksAlong P.mvPoly.p := by
  dsimp [mvPoly]; infer_instance

instance : R.HasPushforwardsAlong P.mvPoly.p := by
  dsimp [mvPoly]; infer_instance

instance : R.IsStableUnderPushforwardsAlong P.mvPoly.p := by
  dsimp [mvPoly]; infer_instance

/-- The polynomial endofunctor `C ⥤ C` associated to `P : UvPoly R E B`. -/
def functor : C ⥤ C :=
  toOverTerminal ⋙
  MvPoly.functor P.mvPoly ⋙
  fromOverTerminal

/-- The action of a univariate polynomial on objects. -/
abbrev apply : C → C := P.functor.obj

@[inherit_doc]
infix:90 " @ " => apply

/-- Every univariate polynomial functor preserves all connected limits without requiring
`[HasPullbacks C]`. -/
instance preservesConnectedLimitsOfShape
    {J : Type*} [Category J] [IsConnected J] :
    Limits.PreservesLimitsOfShape J P.functor where
  preservesLimit :=
    { preserves := fun hc => by
        have hIso : toOverTerminal (R := R) ⋙ MorphismProperty.Over.forget R ⊤ (𝟭_ C) ≅
            (CategoryTheory.Over.equivalenceOfIsTerminal isTerminal).inverse :=
          NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
            ext
            erw [Category.comp_id, Category.id_comp]
            rfl)
        have : PreservesLimitsOfShape J
            (toOverTerminal (R := R) ⋙ MorphismProperty.Over.forget R ⊤ (𝟭_ C)) :=
          preservesLimitsOfShape_of_natIso hIso.symm
        let hc' : IsLimit ((MorphismProperty.Over.forget R ⊤ (𝟭_ C)).mapCone
            (toOverTerminal.mapCone _)) :=
          isLimitOfPreserves
            (toOverTerminal (R := R) ⋙ MorphismProperty.Over.forget R ⊤ (𝟭_ C)) hc
        have hmv := P.mvPoly.isLimit_forget_functor_of_isLimit_forget hc'
        exact ⟨isLimitOfPreserves (CategoryTheory.Over.forget (𝟭_ C)) hmv⟩ }

/-- Every univariate polynomial functor preserves pullback squares without requiring
`[HasPullbacks C]`. -/
theorem preservesPullbacks
    {Pb X Y Z : C} (fst : Pb ⟶ X) (snd : Pb ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsPullback fst snd f g) :
    IsPullback (P.functor.map fst) (P.functor.map snd) (P.functor.map f) (P.functor.map g) :=
  P.functor.map_isPullback h

end

section

variable {R : MorphismProperty C}

/-- The identity polynomial functor in a single variable. -/
@[simps!]
def id (R : MorphismProperty C) [R.ContainsIdentities] (B : C) : UvPoly R B B :=
  ⟨𝟙 B, R.id_mem _⟩

/-- Vertical composition of two univariate polynomial signatures `E ⟶ B` and `B ⟶ D`. -/
@[simps!]
def vcomp [R.IsStableUnderComposition] {X Y Z : C}
    (P : UvPoly R X Y) (Q : UvPoly R Y Z) : UvPoly R X Z :=
  ⟨P.p ≫ Q.p, R.comp_mem _ _ P.morphismProperty Q.morphismProperty⟩

lemma hasPushforwardsAlong_vcomp [R.IsStableUnderComposition] [R.HasPullbacks]
    [R.HasPushforwards R] {X Y Z : C} {P : UvPoly R X Y} {Q : UvPoly R Y Z}
    (hP : R P.p) (hQ : R Q.p) :
    have : HasPullbacksAlong (vcomp P Q).p :=
      hasPullbacksAlong_of_hasPullbacks (R.comp_mem _ _ hP hQ)
    R.HasPushforwardsAlong (vcomp P Q).p :=
  HasPushforwards.hasPushforwardsAlong _ (R.comp_mem _ _ hP hQ)

lemma isStableUnderPushforwardsAlong_vcomp [R.IsStableUnderComposition] [R.HasPullbacks]
    [R.IsStableUnderPushforwards R] {X Y Z : C} {P : UvPoly R X Y} {Q : UvPoly R Y Z}
    (hP : R P.p) (hQ : R Q.p) :
    have : HasPullbacksAlong (vcomp P Q).p :=
      hasPullbacksAlong_of_hasPullbacks (R.comp_mem _ _ hP hQ)
    R.IsStableUnderPushforwardsAlong (vcomp P Q).p :=
  IsStableUnderPushforwards.of_isPushforward _ (R.comp_mem _ _ hP hQ)

instance [R.ContainsIdentities] (B : C) [h : HasPullbacksAlong (𝟙 B)] :
    HasPullbacksAlong (UvPoly.id R B).p := h

instance [R.ContainsIdentities] (B : C) [HasPullbacksAlong (𝟙 B)]
    [h : R.HasPushforwardsAlong (𝟙 B)] :
    R.HasPushforwardsAlong (UvPoly.id R B).p := h

instance [R.ContainsIdentities] (B : C) [HasPullbacksAlong (𝟙 B)]
    [h : R.IsStableUnderPushforwardsAlong (𝟙 B)] :
    R.IsStableUnderPushforwardsAlong (UvPoly.id R B).p := h

instance [R.HasPullbacks] [R.ContainsIdentities] [R.HasPushforwards R] (B : C) :
    R.HasPushforwardsAlong (𝟙 B) :=
  HasPushforwards.hasPushforwardsAlong (𝟙 B) (R.id_mem B)

instance [R.HasPullbacks] [R.ContainsIdentities] [R.IsStableUnderPushforwards R] (B : C) :
    R.IsStableUnderPushforwardsAlong (𝟙 B) :=
  IsStableUnderPushforwards.of_isPushforward (𝟙 B) (R.id_mem B)

open ChosenTerminal in
lemma id_map_mem (B : C) [R.IsStableUnderComposition] [R.HasPullbacks]
    [R.IsStableUnderBaseChange] [R.HasObjects] [R.ContainsIdentities] [ChosenTerminal C]
    [HasPullbacksAlong (𝟙 B)] [R.HasPushforwardsAlong (𝟙 B)]
    [R.IsStableUnderPushforwardsAlong (𝟙 B)]
    {X Y : C} (f : X ⟶ Y) (hf : R f) :
    R ((UvPoly.id R B).functor.map f) := by
  have : HasPullbacksAlong (isTerminal.from B) :=
    hasPullbacksAlong_isTerminal_from (R := R) B
  let X' : R.Over ⊤ (𝟭_ C) := toOverTerminal.obj X
  let Y' : R.Over ⊤ (𝟭_ C) := toOverTerminal.obj Y
  let f' : X' ⟶ Y' := toOverTerminal.map f
  let pbX := (MorphismProperty.Over.pullback R ⊤ (isTerminal.from B)).obj X'
  let pbY := (MorphismProperty.Over.pullback R ⊤ (isTerminal.from B)).obj Y'
  let g := (MorphismProperty.Over.pullback R ⊤ (isTerminal.from B)).map f'
  have hg : R g.left :=
    R.overPullbackMap (isTerminal.from B) ((MorphismProperty.Over.forget R ⊤ (𝟭_ C)).map f') hf
  have hnat := (pushforwardIdIso R B).hom.naturality g
  let e : Arrow.mk ((R.pushforward (𝟙 B)).map g).left ≅ Arrow.mk g.left :=
    Arrow.isoMk
      ((CategoryTheory.Over.forget B).mapIso
        ((MorphismProperty.Over.forget R ⊤ B).mapIso ((pushforwardIdIso R B).app pbX)))
      ((CategoryTheory.Over.forget B).mapIso
        ((MorphismProperty.Over.forget R ⊤ B).mapIso ((pushforwardIdIso R B).app pbY)))
      (by
        dsimp
        exact (congrArg (fun m => m.left) hnat).symm)
  exact (R.arrow_mk_iso_iff e).mpr hg

end

section

variable {R : MorphismProperty C} {E B : C} [ChosenTerminal C]
open ChosenTerminal

variable (P : UvPoly R E B)
  [R.IsStableUnderComposition] [R.HasPullbacks] [R.IsStableUnderBaseChange] [R.HasObjects]
  [HasPullbacksAlong P.p] [R.IsStableUnderPushforwardsAlong P.p] [R.HasPushforwardsAlong P.p]

/-- The first projection morphism from `∑ b : B, X ^ (E b)` to `B`. -/
def fstProj (X : C) : P @ X ⟶ B :=
  (P.mvPoly.fstProj (toOverTerminal.obj X)).hom

@[reassoc (attr := simp)]
lemma map_fstProj {X Y : C} (f : X ⟶ Y) :
    P.functor.map f ≫ fstProj P Y = fstProj P X :=
  P.mvPoly.map_fstProj (toOverTerminal.map f)

/-- The second projection morphism from `P @ X = ∑ b : B, X ^ (E b)` to `X`. -/
def sndProj (X : C) :
    Limits.pullback (fstProj P X) P.p ⟶ X :=
  (P.mvPoly.sndProj (toOverTerminal.obj X)).left

lemma sndProj_comp {X Y : C} (f : X ⟶ Y) :
    sndProj P X ≫ f =
      pullback.map (fstProj P X) P.p (fstProj P Y) P.p
        (P.functor.map f) (𝟙 _) (𝟙 _) (by simp [map_fstProj]) (by simp) ≫ sndProj P Y :=
  P.mvPoly.sndProj_comp (toOverTerminal.map f)

open TwoSquare

/-- A commutative triangle
```
      ρ
  E ----> F
   \     /
 P.p\   /Q.p
     ↘ ↙
      B
```
induces a natural transformation `Q.functor ⟶ P.functor`. -/
def verticalNatTrans {F : C} (Q : UvPoly R F B) (ρ : E ⟶ F)
    [HasPullbacksAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p] [R.HasPushforwardsAlong Q.p]
    (h : P.p = ρ ≫ Q.p) : Q.functor ⟶ P.functor :=
  let mv : Q.mvPoly.functor ⟶ P.mvPoly.functor :=
    MvPoly.verticalNatTrans P.mvPoly Q.mvPoly ρ (isTerminal.hom_ext ..) h (isTerminal.hom_ext ..)
  (toOverTerminal).whiskerLeft (Functor.whiskerRight mv fromOverTerminal)

/-- A cartesian map of polynomials
```
           φ
      E  -------->  E'
      |             |
  P.p |    (pb)     | P'.p
      v             v
      B  -------->  B'
            δ
```
induces a cartesian natural transformation `P.functor ⟶ P'.functor`. -/
def cartesianNatTrans {E' B' : C} (P' : UvPoly R E' B')
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (pb : IsPullback φ P.p P'.p δ) : P.functor ⟶ P'.functor :=
  let mv := P.mvPoly.cartesianNatTrans P'.mvPoly δ φ (isTerminal.hom_ext ..)
    pb (isTerminal.hom_ext ..)
  (toOverTerminal).whiskerLeft (Functor.whiskerRight mv fromOverTerminal)

open NatTrans in
theorem isCartesian_cartesianNatTrans {D F : C} (Q : UvPoly R F D)
    [HasPullbacksAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p] [R.HasPushforwardsAlong Q.p]
    (δ : B ⟶ D) (φ : E ⟶ F) (pb : IsPullback φ P.p Q.p δ) :
    (cartesianNatTrans P Q δ φ pb).IsCartesian := by
  apply IsCartesian.whiskerLeft
  apply IsCartesian.whiskerRight
  apply MvPoly.isCartesian_cartesianNatTrans

/-- A morphism from a polynomial `P` to a polynomial `Q`. -/
structure Hom {F D : C} (P : UvPoly R E B) (Q : UvPoly R F D) where
  Pb : C
  δ : B ⟶ D
  φ : Pb ⟶ F
  ψ : Pb ⟶ B
  ρ : Pb ⟶ E
  is_pb : IsPullback ψ φ δ Q.p
  w : ρ ≫ P.p = ψ

namespace Hom

open IsPullback

/-- The identity morphism in the category of polynomials. -/
def id (P : UvPoly R E B) : Hom P P :=
  ⟨E, 𝟙 B, 𝟙 _, P.p, 𝟙 _, IsPullback.of_id_snd, by simp⟩

end Hom

/-- The domain of the composition of two polynomial signatures. See `UvPoly.comp`. -/
abbrev compDom {E' B' : C} (P' : UvPoly R E' B')
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p] :
    C :=
  Limits.pullback (sndProj P B') P'.p

/-- The composition of two polynomial signatures satisfying
`P.functor ⋙ P'.functor ≅ (comp P P').functor`.
```
   E' <---- compDom
   |           |
p' |   (pb)    |
   |           |
   V           V
   B' <-----   • -------> E
      sndProj  |          |
               |   (pb)   |p
               |          |
               V          V
             P @ B' -----> B
                    fstProj
```
-/
def comp {E' B' : C} (P' : UvPoly R E' B')
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p] :
    UvPoly R (compDom P P') (P @ B') where
  p := Limits.pullback.fst (sndProj P B') P'.p ≫ pullback.fst (fstProj P B') P.p
  morphismProperty := R.comp_mem _ _
    (R.of_isPullback (IsPullback.of_hasPullback (sndProj P B') P'.p).flip P'.morphismProperty)
    (R.of_isPullback (IsPullback.of_hasPullback (fstProj P B') P.p).flip P.morphismProperty)

/-- The projection morphism `(P.comp P').p : compDom P P' ⟶ P @ B'`. -/
abbrev compP {E' B' : C} (P' : UvPoly R E' B')
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p] :
    compDom P P' ⟶ P @ B' :=
  (P.comp P').p

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma cartesianNatTrans_fstProj {E' B' : C} (P' : UvPoly R E' B')
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (pb : IsPullback φ P.p P'.p δ) (X : C) :
    (P.cartesianNatTrans P' δ φ pb).app X ≫ P'.fstProj X = P.fstProj X ≫ δ := by
  dsimp [cartesianNatTrans, MvPoly.cartesianNatTrans, TwoSquare.vComp, TwoSquare.natTrans,
    TwoSquare.mk, fstProj, MvPoly.fstProj, PolynomialPartialAdjunction.partialRightAdjoint]
  let X' : R.Over ⊤ (𝟭_ C) := toOverTerminal.obj X
  let A := (MorphismProperty.Over.pullback R ⊤ P.mvPoly.i).obj X'
  let A' := (MorphismProperty.Over.pullback R ⊤ P'.mvPoly.i).obj X'
  let m₁ := (R.pushforward P.p).map
      (((Functor.leftUnitor (MorphismProperty.Over.pullback R ⊤ P.mvPoly.i) ≪≫
        MorphismProperty.Over.pullbackCongr
          (isTerminal.hom_ext P.mvPoly.i (φ ≫ P'.mvPoly.i)) ≪≫
        MorphismProperty.Over.pullbackComp φ P'.mvPoly.i).hom).app X') ≫
    (pushforwardPullbackIso φ P.p P'.p δ pb).inv.app A'
  let W : R.Over ⊤ B' := (R.pushforward P'.p).obj A'
  have hm₁ : m₁.left ≫ pullback.snd W.hom δ = P.fstProj X := by
    have h := MorphismProperty.Over.w m₁
    dsimp [m₁, W, A, A', MorphismProperty.Over.pullback_obj_hom, mvPoly] at h
    exact h
  have hcell :
      ((pullbackMapTwoSquare R P.mvPoly.o δ (𝟙 _) P'.mvPoly.o P'.mvPoly.ho P.mvPoly.ho
          (isTerminal.hom_ext _ _)).app W).left ≫
        ((MorphismProperty.Over.pullbackId R ⊤ (𝟭_ C)).hom.app
          ((MorphismProperty.Over.map ⊤ P'.mvPoly.ho).obj W)).left ≫
        P'.fstProj X =
      pullback.snd W.hom δ ≫ δ := by
    rw [MorphismProperty.Over.pullbackId_hom_app_left]
    have hinv :
        (IsPullback.id_horiz
          ((MorphismProperty.Over.map ⊤ P'.mvPoly.ho).obj W).hom).isoPullback.inv =
          pullback.fst _ (𝟙 (𝟭_ C)) :=
      (Category.comp_id _).symm.trans (IsPullback.id_horiz _).isoPullback_inv_fst
    rw [hinv]
    erw [pullbackMapTwoSquare_app_left]
    dsimp [pullback.map]
    erw [pullback.lift_fst_assoc, Category.comp_id]
    exact pullback.condition
  have hsq :
      (((MorphismProperty.Over.map ⊤ P.mvPoly.ho).map m₁).left ≫
        ((pullbackMapTwoSquare R P.mvPoly.o δ (𝟙 _) P'.mvPoly.o P'.mvPoly.ho P.mvPoly.ho
          (isTerminal.hom_ext _ _)).app W).left ≫
        ((MorphismProperty.Over.pullbackId R ⊤ (𝟭_ C)).hom.app
          ((MorphismProperty.Over.map ⊤ P'.mvPoly.ho).obj W)).left) ≫
        P'.fstProj X =
      P.fstProj X ≫ δ := by
    simp only [Category.assoc]
    erw [MorphismProperty.Over.map_map_left, hcell]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) hm₁)
  simpa [TwoSquare.vComp, TwoSquare.natTrans, TwoSquare.mk, MvPoly.functor, m₁, W, A', X',
    fstProj, MvPoly.fstProj, PolynomialPartialAdjunction.partialRightAdjoint, mvPoly] using hsq

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma sndProj_cartesianNatTrans {E' B' : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (e : E ⟶ E') (b : B ⟶ B') (X : C) (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj X) P.p (P'.fstProj X) P'.p
      ((P.cartesianNatTrans P' b e hp.flip).app X) e b
      (by simp) hp.w ≫ P'.sndProj X = P.sndProj X := by
  let X' : R.Over ⊤ (𝟭_ C) := toOverTerminal.obj X
  let adj₁ := pullbackPushforwardAdjunction R P'.p
  let adj₂ := pullbackPushforwardAdjunction R P.p
  let A := (MorphismProperty.Over.pullback R ⊤ P'.mvPoly.i).obj X'
  let cellLeft :
      (MorphismProperty.Over.pullback R ⊤ P.mvPoly.i).obj X' ⟶
        (MorphismProperty.Over.pullback R ⊤ e).obj A :=
    (Functor.leftUnitor _ ≪≫
      MorphismProperty.Over.pullbackCongr (isTerminal.hom_ext P.mvPoly.i (e ≫ P'.mvPoly.i)) ≪≫
      MorphismProperty.Over.pullbackComp e P'.mvPoly.i).hom.app X'
  let W : R.Over ⊤ B' := (R.pushforward P'.p).obj A
  let c₁ := (R.pushforward P.p).map cellLeft
  let c₂ := (pushforwardPullbackIso e P.p P'.p b hp.flip).inv.app A
  have hpb :
      ((pullbackMapTwoSquare R P.mvPoly.o b (𝟙 _) P'.mvPoly.o P'.mvPoly.ho P.mvPoly.ho
          (by simp)).app
          ((R.pushforward P'.mvPoly.p).obj
            ((MorphismProperty.Over.pullback R ⊤ P'.mvPoly.i).obj X'))).left ≫
        ((MorphismProperty.Over.pullbackId R ⊤ (𝟭_ C)).hom.app
          ((MorphismProperty.Over.map ⊤ P'.mvPoly.ho).obj
            ((R.pushforward P'.mvPoly.p).obj
              ((MorphismProperty.Over.pullback R ⊤ P'.mvPoly.i).obj X')))).left =
      pullback.fst W.hom b := by
    rw [pullbackMapTwoSquare_app_left, MorphismProperty.Over.pullbackId_hom_app_left]
    have hinv :
        (IsPullback.id_horiz
          ((MorphismProperty.Over.map ⊤ P'.mvPoly.ho).obj
            ((R.pushforward P'.mvPoly.p).obj
              ((MorphismProperty.Over.pullback R ⊤ P'.mvPoly.i).obj X'))).hom).isoPullback.inv =
          pullback.fst _ (𝟙 (𝟭_ C)) :=
      (Category.comp_id _).symm.trans (IsPullback.id_horiz _).isoPullback_inv_fst
    rw [hinv]
    dsimp [pullback.map]
    erw [pullback.lift_fst, Category.comp_id]
    rfl
  have hcart : ((P.cartesianNatTrans P' b e hp.flip).app X) =
      c₁.left ≫ c₂.left ≫ pullback.fst W.hom b := by
    change ((P.mvPoly.cartesianNatTrans P'.mvPoly b e (isTerminal.hom_ext ..) hp.flip
        (isTerminal.hom_ext ..)).app X').left = _
    rw [MvPoly.cartesianNatTrans_app_left, hpb]
    rfl
  have hcounit_P : P.sndProj X =
      (adj₂.counit.app ((MorphismProperty.Over.pullback R ⊤ P.mvPoly.i).obj X')).left ≫
        pullback.fst X'.hom P.mvPoly.i := by
    dsimp [sndProj, MvPoly.sndProj, PolynomialPartialAdjunction.counit, mvPoly]
    unfold PolynomialPartialAdjunction.homEquiv
    dsimp [Trans.trans]
    rw [← pullbackPushforwardAdjunction_counit_app]
    simp only [MorphismProperty.pullback.homEquiv]
    rfl
  have hcounit_P' : P'.sndProj X =
      (adj₁.counit.app A).left ≫ pullback.fst X'.hom P'.mvPoly.i := by
    dsimp [sndProj, MvPoly.sndProj, PolynomialPartialAdjunction.counit, mvPoly]
    unfold PolynomialPartialAdjunction.homEquiv
    dsimp [Trans.trans]
    rw [← pullbackPushforwardAdjunction_counit_app]
    simp only [MorphismProperty.pullback.homEquiv]
    rfl
  let Bobj : R.Over ⊤ B := (MorphismProperty.Over.pullback R ⊤ e ⋙ R.pushforward P.p).obj A
  have hc₂_w : Bobj.hom ≫ b = (c₂.left ≫ pullback.fst W.hom b) ≫ W.hom := by
    have hw := MorphismProperty.Over.w c₂
    dsimp [Bobj, c₂, MorphismProperty.Over.pullback_obj_hom] at hw
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ b) hw).symm
  have hc₂_pb :
      pullback.map Bobj.hom P.p W.hom P'.p (c₂.left ≫ pullback.fst W.hom b) e b hc₂_w hp.w ≫
        (adj₁.counit.app A).left =
      (adj₂.counit.app ((MorphismProperty.Over.pullback R ⊤ e).obj A)).left ≫
        pullback.fst A.hom e := by
    have hm := congrArg (fun m => m.left ≫ pullback.fst A.hom e)
      (pushforwardPullbackIso_inv_counit e P.p P'.p b hp.flip A)
    simp only [MorphismProperty.Comma.comp_left, Category.assoc] at hm
    rw [hm]
    have h1 :
        ((MorphismProperty.Over.pullback R ⊤ e).map (adj₁.counit.app A)).left ≫
          pullback.fst A.hom e =
        pullback.fst (pullback.snd W.hom P'.p) e ≫ (adj₁.counit.app A).left := by
      rw [MorphismProperty.Over.pullback_map_left]
      erw [pullback.lift_fst]
      rfl
    have h2 :
        ((pullbackPullbackTwoSquare e P.p P'.p b hp.flip.w).app W).left ≫
          pullback.fst (pullback.snd W.hom P'.p) e =
        pullback.map (pullback.snd W.hom b) P.p W.hom P'.p (pullback.fst W.hom b) e b
          (by simp [pullback.condition]) hp.w := by
      rw [pullbackPullbackTwoSquare_app_left]
      erw [pullback.lift_fst]
      rfl
    rw [h1, reassoc_of% h2, ← Category.assoc]
    congr 1
    rw [MorphismProperty.Over.pullback_map_left]
    apply pullback.hom_ext
    · dsimp [pullback.map]
      simp only [Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
      rfl
    · dsimp [pullback.map]
      simp only [Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
      rfl
  have hnat : ((MorphismProperty.Over.pullback R ⊤ P.p).map c₁).left ≫
      (adj₂.counit.app ((MorphismProperty.Over.pullback R ⊤ e).obj A)).left =
      (adj₂.counit.app ((MorphismProperty.Over.pullback R ⊤ P.mvPoly.i).obj X')).left ≫
        cellLeft.left :=
    congrArg (fun m => m.left) (adj₂.counit.naturality cellLeft)
  have hcell_fst : cellLeft.left ≫ pullback.fst A.hom e ≫ pullback.fst X'.hom P'.mvPoly.i =
      pullback.fst X'.hom P.mvPoly.i := by
    have hpb_fst :
        (pullbackLeftPullbackSndIso X'.hom P'.mvPoly.i e).inv ≫
            pullback.fst (pullback.snd X'.hom P'.mvPoly.i) e ≫ pullback.fst X'.hom P'.mvPoly.i =
          pullback.fst X'.hom (e ≫ P'.mvPoly.i) :=
      pullbackLeftPullbackSndIso_inv_fst X'.hom P'.mvPoly.i e
    dsimp [cellLeft]
    simp only [Category.assoc, MorphismProperty.Over.pullbackComp_hom_app_left,
      MorphismProperty.Over.pullbackCongr_hom_app_left, pullback.congrHom_hom]
    erw [hpb_fst]
    dsimp [pullback.map]
    rw [Category.id_comp]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, Category.comp_id]
  have hsplit :
      pullback.map (P.fstProj X) P.p (P'.fstProj X) P'.p
        ((P.cartesianNatTrans P' b e hp.flip).app X) e b (by simp) hp.w =
      ((MorphismProperty.Over.pullback R ⊤ P.p).map c₁).left ≫
        pullback.map Bobj.hom P.p W.hom P'.p
          (c₂.left ≫ pullback.fst W.hom b) e b hc₂_w hp.w := by
    rw [MorphismProperty.Over.pullback_map_left]
    apply pullback.hom_ext
    · dsimp [pullback.map]
      simp only [Category.assoc]
      rw [pullback.lift_fst, hcart]
      erw [pullback.lift_fst, pullback.lift_fst_assoc]
      simp only [Category.assoc]
      rfl
    · dsimp [pullback.map]
      simp only [Category.assoc]
      rw [pullback.lift_snd]
      erw [pullback.lift_snd, pullback.lift_snd_assoc]
      rfl
  rw [hsplit, hcounit_P, hcounit_P', Category.assoc, ← Category.assoc _ _ (pullback.fst _ _),
    hc₂_pb]
  simp only [Category.assoc]
  rw [← Category.assoc ((MorphismProperty.Over.pullback R ⊤ P.p).map c₁).left, hnat,
    Category.assoc, hcell_fst]

namespace Equiv

variable {P} {Γ X Y : C}

/-- Convert the morphism `pair` into a morphism in `Over (𝟭_ C)`. -/
@[simp]
abbrev homMk (pair : Γ ⟶ P @ X) : Over.mk (isTerminal.from Γ) ⟶
    (MorphismProperty.Over.forget R ⊤ (𝟭_ C)).obj
      ((toOverTerminal ⋙ MvPoly.functor P.mvPoly).obj X) :=
  Over.homMk pair (isTerminal.hom_ext ..)

/-- A morphism `pair : Γ ⟶ P @ X` corresponds to `fst : Γ ⟶ B` and `snd : pullback fst P.p ⟶ X`:
```
    snd
X <---- pb ------> E
        |          |
        |          |p
        |          |
        V          V
        Γ -------> B
             fst
```
-/
def fst (pair : Γ ⟶ P @ X) : Γ ⟶ B :=
  (MvPoly.Equiv.fst (homMk pair)).hom

lemma fst_eq (pair : Γ ⟶ P @ X) : fst pair = pair ≫ P.fstProj X :=
  rfl

def snd (pair : Γ ⟶ P @ X) : Limits.pullback (fst pair) P.p ⟶ X :=
  (MvPoly.Equiv.snd (homMk pair)).left

set_option backward.isDefEq.respectTransparency false in
lemma snd_eq (pair : Γ ⟶ P @ X) :
    snd pair =
      Limits.pullback.map (fst pair) P.p (P.fstProj X) P.p pair (𝟙 E) (𝟙 B) (by simp [fst_eq])
        (by simp) ≫ sndProj P X := by
  have h := congrArg CommaMorphism.left (MvPoly.Equiv.snd_eq (homMk pair))
  simpa [snd, sndProj, fst, mvPoly, Limits.pullback.map] using h.trans (by rfl)

def snd' (pair : Γ ⟶ P @ X) {pb f g} (H : IsPullback (P := pb) f g (fst pair) P.p) :
    pb ⟶ X :=
  H.isoPullback.hom ≫ snd pair

theorem snd_eq_snd' (pair : Γ ⟶ P @ X) : snd pair = snd' pair (.of_hasPullback ..) := by
  simp [snd']

/-- Convert the morphism `x` into a morphism in `Over (𝟭_ C)`. -/
@[simp]
abbrev mkAux (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    (PolynomialPartialAdjunction.leftAdjoint P.mvPoly.i P.mvPoly.p).obj (Over.mk b) ⟶
      (MorphismProperty.Over.forget R ⊤ (𝟭_ C)).obj ((toOverTerminal (R := R)).obj X) :=
  Over.homMk x (isTerminal.hom_ext ..)

def mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) : Γ ⟶ P @ X :=
  (MvPoly.Equiv.mk (P := P.mvPoly) (Γ := Over.mk (isTerminal.from Γ))
    (Over.mk b) (by congr; apply isTerminal.hom_ext) (mkAux b x)).left

def mk' (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X) : Γ ⟶ P @ X :=
  mk b (H.isoPullback.inv ≫ x)

theorem mk_eq_mk' (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    mk b x = mk' b (.of_hasPullback ..) x := by
  simp [mk']

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma fst_mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    fst (mk b x) = b := by
  dsimp [fst, mk]
  rw! (castMode := .all) [MvPoly.Equiv.fst_mk]
  simp [← heq_eq_eq]
  rfl

@[simp]
lemma fst_mk' (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X) :
    fst (mk' b H x) = b := by
  simp [mk']

@[simp]
lemma mk'_comp_fstProj (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X) :
    mk' b H x ≫ P.fstProj X = b := by
  simp [← fst_eq]

theorem fst_comp_left (pair : Γ ⟶ P @ X) {Δ : C} (f : Δ ⟶ Γ) :
    fst (f ≫ pair) = f ≫ fst pair := by
  simp [fst_eq]

theorem fst_comp_right (pair : Γ ⟶ P @ X) (f : X ⟶ Y) :
    fst (pair ≫ P.functor.map f) = fst pair := by
  simp [fst_eq]

set_option backward.isDefEq.respectTransparency false in
lemma snd'_eq (pair : Γ ⟶ P @ X) {pb f g} (H : IsPullback (P := pb) f g (fst pair) P.p) :
    snd' pair H =
      pullback.lift (f ≫ pair) g (by simpa [fst_eq] using H.w) ≫ sndProj P X := by
  rw [snd', snd_eq, ← Category.assoc]
  congr 1
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Switch the selected pullback `pb` used in `UvPoly.Equiv.snd'` with a different pullback
`pb'`. -/
lemma snd'_eq_snd' (pair : Γ ⟶ P @ X) {pb f g} (H : IsPullback (P := pb) f g (fst pair) P.p)
    {pb' f' g'} (H' : IsPullback (P := pb') f' g' (fst pair) P.p) :
    snd' pair H = (H.isoIsPullback _ _ H').hom ≫ snd' pair H' := by
  simp [snd'_eq, ← Category.assoc]
  congr 2
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma snd_mk (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    snd (mk b x) = eqToHom (by simp) ≫ x := by
  have := MvPoly.Equiv.snd_mk (P := P.mvPoly) (Γ := Over.mk (isTerminal.from Γ))
    (Over.mk b) (by congr; apply isTerminal.hom_ext) (mkAux b x)
  have h := congr_arg CommaMorphism.left this
  simp only [Over.comp_left, CategoryTheory.Over.eqToHom_left, mkAux, Over.homMk_left,
    mvPoly] at h
  exact h.trans (by rfl)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma snd'_mk' (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X) :
    snd' (mk' b H x) (by rwa [fst_mk']) = x := by
  simp only [snd', mk', snd_mk]
  rw! [fst_mk]
  simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma snd'_mk'' (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X)
    {pb' f' g'} (H' : IsPullback (P := pb') f' g' (fst (mk' b H x)) P.p := by exact H) :
    snd' (mk' b H x) H' = H.lift f' g' (by rw [fst_mk'] at H'; simp [H'.w]) ≫ x := by
  simp only [snd', mk', snd_mk]
  rw! [fst_mk]
  simp only [← Category.assoc]
  congr 1
  apply H.hom_ext <;> simp

lemma snd_mk_heq (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) :
    snd (mk b x) ≍ x := by
  simp

set_option backward.isDefEq.respectTransparency false in
theorem snd'_comp_left (pair : Γ ⟶ P @ X)
    {pb f g} (H : IsPullback (P := pb) f g (fst pair) P.p)
    {Δ : C} (σ : Δ ⟶ Γ)
    {pb' f' g'} (H' : IsPullback (P := pb') f' g' (σ ≫ fst pair) P.p) :
    snd' (σ ≫ pair) (by convert H'; rw [fst_comp_left]) =
      H.lift (f' ≫ σ) g' (by simp [H'.w]) ≫ snd' pair H := by
  simp only [snd'_eq, ← Category.assoc]
  congr 2
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem snd'_comp_right (pair : Γ ⟶ P @ X) (f : X ⟶ Y)
    {pb f1 f2} (H : IsPullback (P := pb) f1 f2 (fst pair) P.p) :
    snd' (pair ≫ P.functor.map f) (by rwa [fst_comp_right]) = snd' pair H ≫ f := by
  simp only [snd'_eq, assoc]
  conv_rhs => rw [sndProj_comp, ← Category.assoc]
  congr 1
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem snd_comp_right (pair : Γ ⟶ P @ X) (f : X ⟶ Y) :
    snd (pair ≫ P.functor.map f) =
      eqToHom (by congr 1; apply fst_comp_right) ≫ snd pair ≫ f := by
  simp only [snd_eq, assoc, sndProj_comp]
  conv_rhs => simp only [← Category.assoc]
  congr 1
  have : fst (pair ≫ P.functor.map f) = fst pair := by simp [fst_eq]
  rw! [this]
  ext <;> simp

@[simp]
lemma eta (pair : Γ ⟶ P @ X) :
    mk (fst pair) (snd pair) = pair := by
  have := MvPoly.Equiv.eta (P := P.mvPoly) (Γ := Over.mk (isTerminal.from Γ)) (homMk pair)
  exact congr_arg CommaMorphism.left this

@[simp]
lemma eta' (pair : Γ ⟶ P @ X)
    {pb f1 f2} (H : IsPullback (P := pb) f1 f2 (fst pair) P.p) :
    mk' (fst pair) H (snd' pair H) = pair := by
  simp only [mk', snd']
  simp

set_option backward.isDefEq.respectTransparency false in
lemma ext' {pair₁ pair₂ : Γ ⟶ P @ X}
    {pb f g} (H : IsPullback (P := pb) f g (fst pair₁) P.p)
    (h1 : fst pair₁ = fst pair₂)
    (h2 : snd' pair₁ H = snd' pair₂ (by rwa [h1] at H)) :
    pair₁ = pair₂ := by
  have aux : ∀ {b₁ b₂ : Γ ⟶ B} (hb : b₁ = b₂) (H₁ : IsPullback f g b₁ P.p) (x₁ x₂ : pb ⟶ X),
      x₁ = x₂ → mk' b₁ H₁ x₁ = mk' b₂ (hb ▸ H₁) x₂ := by
    rintro b _ rfl H₁ x _ rfl; rfl
  rw [← eta' pair₁ H, ← eta' pair₂ (by rwa [h1] at H)]
  exact aux h1 H _ _ h2

/-- Switch the selected pullback `pb` used in `UvPoly.Equiv.mk'` with a different pullback
`pb'`. -/
theorem mk'_eq_mk' (b : Γ ⟶ B) {pb f g} (H : IsPullback (P := pb) f g b P.p) (x : pb ⟶ X)
    {pb' f' g'} (H' : IsPullback (P := pb') f' g' b P.p) :
    mk' b H x = mk' b H' ((IsPullback.isoIsPullback _ _ H H').inv ≫ x) := by
  apply ext' (R := R) (f := f) (g := g) (by convert H; simp)
  · have : ∀ h, H'.lift f g h ≫ (IsPullback.isoIsPullback Γ E H H').inv = 𝟙 pb := by
      intro; apply H.hom_ext <;> simp
    simp [← Category.assoc, this]
  · simp

lemma mk'_comp_right (b : Γ ⟶ B) {pb f1 f2} (H : IsPullback (P := pb) f1 f2 b P.p) (x : pb ⟶ X)
    (f : X ⟶ Y) : mk' b H x ≫ P.functor.map f = mk' b H (x ≫ f) := by
  refine .symm <| ext' (by rwa [fst_mk']) (by rw [fst_comp_right, fst_mk', fst_mk']) ?_
  rw [snd'_comp_right (H := by rwa [fst_mk'])]; simp

lemma mk_comp_right (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) (f : X ⟶ Y) :
    mk b x ≫ P.functor.map f = mk b (x ≫ f) := by
  simp [mk_eq_mk', mk'_comp_right]

set_option backward.isDefEq.respectTransparency false in
theorem mk'_comp_left {Δ : C}
    (b : Γ ⟶ B) {pb f g} (H : IsPullback f g b P.p) (x : pb ⟶ X) (σ : Δ ⟶ Γ)
    (σb : Δ ⟶ B) (eq : σ ≫ b = σb)
    {pb' f' g'} (H' : IsPullback (P := pb') f' g' σb P.p) :
    σ ≫ UvPoly.Equiv.mk' b H x =
      UvPoly.Equiv.mk' σb H' (H.lift (f' ≫ σ) g' (by simp [eq, H'.w]) ≫ x) := by
  apply ext' (f := f') (g := g') (H := by convert H'; simp [eq, fst_eq])
  · rw [snd'_comp_left (H := by convert H; rw [fst_mk'])
      (H' := by convert H'; rw [← eq, fst_mk'])]
    simp
  · simp [eq, fst_comp_left]

set_option backward.isDefEq.respectTransparency false in
theorem mk_comp_left {Δ : C} (b : Γ ⟶ B) (x : pullback b P.p ⟶ X) (σ : Δ ⟶ Γ) :
    σ ≫ UvPoly.Equiv.mk b x =
      UvPoly.Equiv.mk (σ ≫ b)
        (pullback.map _ _ _ _ σ (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ x) := by
  simp only [mk_eq_mk']
  rw [mk'_comp_left (H := .of_hasPullback _ _) (H' := .of_hasPullback _ _) (eq := rfl)]
  congr 2; ext <;> simp

@[simp]
lemma fst_cartesianNatTrans_app {E' B' : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (δ : B ⟶ B') (φ : E ⟶ E') (pb : IsPullback φ P.p P'.p δ) (pair : Γ ⟶ P @ X) :
    fst (pair ≫ (P.cartesianNatTrans P' δ φ pb).app X) = fst pair ≫ δ := by
  simp [fst_eq]

set_option backward.isDefEq.respectTransparency false in
lemma snd'_cartesianNatTrans_app {E' B' : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (e : E ⟶ E') (b : B ⟶ B') (hp : IsPullback P.p e b P'.p)
    (pair : Γ ⟶ P @ X) {pb f g} (H : IsPullback (P := pb) f g (fst pair) P.p) :
    snd' (pair ≫ (P.cartesianNatTrans P' b e hp.flip).app X)
      (by simpa [fst_cartesianNatTrans_app] using H.paste_vert hp) =
    snd' pair H := by
  conv_lhs => rw [snd'_eq]
  conv_rhs => rw [snd'_eq]
  rw [← sndProj_cartesianNatTrans P e b X hp]
  conv_rhs => rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma mk'_comp_cartesianNatTrans_app {E' B' Γ X : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (y : Γ ⟶ B) (pb f g) (H : IsPullback (P := pb) f g y P.p)
    (x : pb ⟶ X) (e : E ⟶ E') (b : B ⟶ B')
    (hp : IsPullback P.p e b P'.p) :
    Equiv.mk' y H x ≫ (P.cartesianNatTrans P' b e hp.flip).app X =
      Equiv.mk' (y ≫ b) (H.paste_vert hp) x := by
  refine ext' (by simpa [fst_cartesianNatTrans_app] using H.paste_vert hp)
    (by simp [fst_cartesianNatTrans_app]) ?_
  rw [snd'_cartesianNatTrans_app e b hp (Equiv.mk' y H x) (by simpa using H)]
  simp

end Equiv

namespace compDomEquiv

variable {Γ E' B' : C} {P} {P' : UvPoly R E' B'}
  [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]

/-- Extract the first variable component `Γ ⟶ E` from a morphism into `compDom P P'`. -/
def fst (triple : Γ ⟶ compDom P P') : Γ ⟶ E :=
  triple ≫ pullback.fst _ _ ≫ pullback.snd _ _

@[simp]
abbrev base (triple : Γ ⟶ compDom P P') : Γ ⟶ B := Equiv.fst (triple ≫ (P.comp P').p)

set_option backward.isDefEq.respectTransparency false in
theorem fst_comp_p (triple : Γ ⟶ compDom P P') :
    fst triple ≫ P.p = base triple := by
  simp [fst, Equiv.fst_eq, pullback.condition, comp]

abbrev dependent (triple : Γ ⟶ compDom P P') {pb} (f : pb ⟶ Γ) (g : pb ⟶ E)
    (H : IsPullback f g (fst triple ≫ P.p) P.p) : pb ⟶ B' :=
  Equiv.snd' (triple ≫ (P.comp P').p) (by convert H; simp only [fst_comp_p])

def snd (triple : Γ ⟶ compDom P P') : Γ ⟶ E' :=
  triple ≫ pullback.snd _ _

set_option backward.isDefEq.respectTransparency false in
theorem snd_comp_p (triple : Γ ⟶ compDom P P')
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g (fst triple ≫ P.p) P.p) :
    snd triple ≫ P'.p = H.lift (𝟙 Γ) (fst triple) (by simp) ≫ dependent triple f g H :=
  calc (triple ≫ pullback.snd _ _) ≫ P'.p
    _ = triple ≫ pullback.fst _ _ ≫ sndProj P B' := by
      simp [pullback.condition, compDom]
    _ = H.lift (𝟙 Γ) (fst triple) (by simp) ≫ dependent triple f g H := by
      simp only [← assoc, dependent, comp, Equiv.snd'_eq]
      congr 1
      ext <;> simp [fst]

set_option backward.isDefEq.respectTransparency false in
def mk (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    Γ ⟶ P.compDom P' :=
  pullback.lift (pullback.lift (Equiv.mk' b H b') e) e' (by
    have : b' = Equiv.snd' (Equiv.mk' b H b') (by convert H; simp) := by rw [Equiv.snd'_mk']
    conv_rhs => rw [he', this, Equiv.snd'_eq, ← Category.assoc]
    congr 1
    ext <;> simp)

set_option backward.isDefEq.respectTransparency false in
lemma mk_comp (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    mk b e he f g H b' e' he' ≫ (P.comp P').p = Equiv.mk' b H b' := by
  simp [mk, comp, ← Category.assoc]

@[simp]
lemma base_mk (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    base (mk b e he f g H b' e' he') = b := by
  simp [mk_comp]

@[simp]
lemma fst_mk (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    fst (mk b e he f g H b' e' he') = e := by
  dsimp [mk, fst]
  rw [← Category.assoc, pullback.lift_fst]
  erw [pullback.lift_snd]

@[simp]
lemma dependent_mk (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b')
    {pb'} (f' : pb' ⟶ Γ) (g' : pb' ⟶ E)
    (H' : IsPullback f' g' (fst (mk b e he f g H b' e' he') ≫ P.p) P.p) :
    dependent (mk b e he f g H b' e' he') f' g' H' = H.lift f' g' (by simp [← H'.w, he]) ≫ b' := by
  simp [dependent, mk_comp]

@[simp]
lemma snd_mk (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E) (H : IsPullback f g b P.p)
    (b' : pb ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    snd (mk b e he f g H b' e' he') = e' := by
  dsimp [mk, snd]
  rw [pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma eta (triple : Γ ⟶ compDom P P') {pb} (f : pb ⟶ Γ) (g : pb ⟶ E)
    (H : IsPullback f g (base triple) P.p) (b' : pb ⟶ B')
    (hbase' : b' = Equiv.snd' (triple ≫ (P.comp P').p) H) :
    mk (base triple) (fst triple) (fst_comp_p ..) f g H b' (snd triple) (by
      simp only [snd, assoc, ← pullback.condition, base, comp]
      simp only [hbase', Equiv.snd'_eq, ← Category.assoc]
      congr 1
      ext <;> simp [fst, comp]) = triple := by
  have he' :
      pullback.lift (Equiv.mk' (base triple) H b') (fst triple)
          (by rw [Equiv.mk'_comp_fstProj, fst_comp_p]) ≫ P.sndProj B' =
        snd triple ≫ P'.p := by
    simp only [snd, assoc]
    rw [← pullback.condition]
    have hη := Equiv.eta' (triple ≫ (P.comp P').p) H
    rw [← hbase'] at hη
    have hfst :
        pullback.lift (Equiv.mk' (base triple) H b') (fst triple)
            (by rw [Equiv.mk'_comp_fstProj, fst_comp_p]) =
          triple ≫ pullback.fst (P.sndProj B') P'.p := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact hη.trans (by rw [comp, Category.assoc])
      · rw [pullback.lift_snd, Category.assoc]
        rfl
    rw [hfst, Category.assoc]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have h1 := pullback.lift_fst
        (pullback.lift (Equiv.mk' (base triple) H b') (fst triple)
          (by rw [Equiv.mk'_comp_fstProj, fst_comp_p]))
        (snd triple) he'
      have h2 := pullback.lift_fst (Equiv.mk' (base triple) H b') (fst triple)
        (by rw [Equiv.mk'_comp_fstProj, fst_comp_p])
      change (mk (base triple) (fst triple) (fst_comp_p ..) f g H b' (snd triple) _ ≫
          pullback.fst (P.sndProj B') P'.p) ≫ pullback.fst (P.fstProj B') P.p =
        (triple ≫ pullback.fst (P.sndProj B') P'.p) ≫ pullback.fst (P.fstProj B') P.p
      dsimp [mk]
      rw [h1, h2, Category.assoc]
      change Equiv.mk' (Equiv.fst (triple ≫ (P.comp P').p)) H b' = triple ≫ (P.comp P').p
      rw [hbase']
      exact Equiv.eta' (triple ≫ (P.comp P').p) H
    · have h1 := pullback.lift_fst
        (pullback.lift (Equiv.mk' (base triple) H b') (fst triple)
          (by rw [Equiv.mk'_comp_fstProj, fst_comp_p]))
        (snd triple) he'
      have h2 := pullback.lift_snd (Equiv.mk' (base triple) H b') (fst triple)
        (by rw [Equiv.mk'_comp_fstProj, fst_comp_p])
      change (mk (base triple) (fst triple) (fst_comp_p ..) f g H b' (snd triple) _ ≫
          pullback.fst (P.sndProj B') P'.p) ≫ pullback.snd (P.fstProj B') P.p =
        (triple ≫ pullback.fst (P.sndProj B') P'.p) ≫ pullback.snd (P.fstProj B') P.p
      dsimp [mk]
      rw [h1, h2, Category.assoc]
      rfl
  · simp [mk, snd]

set_option backward.isDefEq.respectTransparency false in
lemma ext (triple triple' : Γ ⟶ compDom P P')
    (hfst : fst triple = fst triple')
    (hsnd : snd triple = snd triple')
    {pb} (f : pb ⟶ Γ) (g : pb ⟶ E)
    (H : IsPullback f g (fst triple ≫ P.p) P.p)
    (hd : dependent triple f g H = dependent triple' f g (by rwa [← hfst])) :
    triple = triple' := by
  have hbase : base triple = base triple' := by
    rw [← fst_comp_p, ← fst_comp_p, hfst]
  have aux : ∀ (b₁ b₂ : Γ ⟶ B) (hb : b₁ = b₂) (e₁ e₂ : Γ ⟶ E) (he : e₁ = e₂)
      (he₁ : e₁ ≫ P.p = b₁) (he₂ : e₂ ≫ P.p = b₂) (H₁ : IsPullback f g b₁ P.p)
      (b'₁ b'₂ : pb ⟶ B') (hb' : b'₁ = b'₂) (e'₁ e'₂ : Γ ⟶ E') (he' : e'₁ = e'₂)
      (he'₁ : e'₁ ≫ P'.p = H₁.lift (𝟙 Γ) e₁ (by simp [he₁]) ≫ b'₁)
      (he'₂ : e'₂ ≫ P'.p = (hb ▸ H₁).lift (𝟙 Γ) e₂ (by simp [he₂]) ≫ b'₂),
      mk b₁ e₁ he₁ f g H₁ b'₁ e'₁ he'₁ = mk b₂ e₂ he₂ f g (hb ▸ H₁) b'₂ e'₂ he'₂ := by
    rintro _ _ rfl _ _ rfl _ _ _ _ _ rfl _ _ rfl _ _; rfl
  rw [← eta triple f g (by convert H; simp [fst_comp_p]) (dependent triple f g H) rfl,
    ← eta triple' f g (by rwa [← fst_comp_p, ← hfst])
      (dependent triple' f g (by rwa [← hfst])) rfl]
  exact aux _ _ hbase _ _ hfst _ _ _ _ _ hd _ _ hsnd _ _

lemma fst_comp {Δ : C} (σ : Δ ⟶ Γ) (triple : Γ ⟶ compDom P P') :
    fst (σ ≫ triple) = σ ≫ fst triple := by
  simp [fst]

lemma snd_comp {Δ : C} (σ : Δ ⟶ Γ) (triple : Γ ⟶ compDom P P') :
    snd (σ ≫ triple) = σ ≫ snd triple := by
  dsimp [snd, compDom]
  rw [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma dependent_comp {Δ : C} (σ : Δ ⟶ Γ) (triple : Γ ⟶ compDom P P')
    {pb'} (f' : pb' ⟶ Γ) (g' : pb' ⟶ E) (H' : IsPullback f' g' (fst triple ≫ P.p) P.p)
    {pb} (f : pb ⟶ Δ) (g : pb ⟶ E) (H : IsPullback f g (fst (σ ≫ triple) ≫ P.p) P.p) :
    dependent (σ ≫ triple) f g H =
      H'.lift (f ≫ σ) g (by simp [← H.w, fst_comp]) ≫ dependent triple f' g' H' := by
  simp only [dependent, comp, ← assoc, Equiv.snd'_eq]
  congr
  ext <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma comp_mk {Δ : C} (σ : Δ ⟶ Γ) (b : Γ ⟶ B) (e : Γ ⟶ E) (he : e ≫ P.p = b)
    {pb'} (f' : pb' ⟶ Γ) (g' : pb' ⟶ E) (H' : IsPullback f' g' b P.p)
    {pb} (f : pb ⟶ Δ) (g : pb ⟶ E) (H : IsPullback f g (σ ≫ b) P.p)
    (b' : pb' ⟶ B') (e' : Γ ⟶ E') (he' : e' ≫ P'.p = H'.lift (𝟙 Γ) e (by simp [he]) ≫ b') :
    σ ≫ mk b e he f' g' H' b' e' he' =
      mk (σ ≫ b) (σ ≫ e) (by simp [he]) f g H (H'.lift (f ≫ σ) g (by simp [← H.w]) ≫ b')
        (σ ≫ e') (by simp [he']; simp [← assoc]; congr 1; apply H'.hom_ext <;> simp) := by
  simp [mk]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [assoc, limit.lift_π, PullbackCone.mk_π_app]
      rw [Equiv.mk'_comp_left]
      rfl
    · simp
  · simp

end compDomEquiv

section CompDomMap

set_option backward.isDefEq.respectTransparency false in
lemma sndProj_map' {E' B' : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (e : E ⟶ E') (b : B ⟶ B') (X : C) (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj X) P.p (P'.fstProj X) P'.p
      ((P.cartesianNatTrans P' b e hp.flip).app X) e b (by simp) hp.w ≫ P'.sndProj X =
    P.sndProj X :=
  sndProj_cartesianNatTrans P e b X hp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma sndProj_map {E' B' A A' : C} {P' : UvPoly R E' B'}
    [HasPullbacksAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p] [R.HasPushforwardsAlong P'.p]
    (e : E ⟶ E') (b : B ⟶ B') (a : A ⟶ A') (hp : IsPullback P.p e b P'.p) :
    pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p
      ((P.cartesianNatTrans P' b e hp.flip).app A ≫ P'.functor.map a) e b
      (by simp) hp.w ≫ P'.sndProj A' =
    P.sndProj A ≫ a := by
  have hfact :
      pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p
        ((P.cartesianNatTrans P' b e hp.flip).app A ≫ P'.functor.map a) e b (by simp) hp.w =
      pullback.map (P.fstProj A) P.p (P'.fstProj A) P'.p
        ((P.cartesianNatTrans P' b e hp.flip).app A) e b (by simp) hp.w ≫
        pullback.map (P'.fstProj A) P'.p (P'.fstProj A') P'.p
          (P'.functor.map a) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [hfact, Category.assoc, ← P'.sndProj_comp a, ← Category.assoc, sndProj_map' P e b A hp]

set_option backward.isDefEq.respectTransparency false in
/-- Functorial action of cartesian squares on `compDom`. -/
def compDomMap {E B D A E' B' D' A' : C}
    {P : UvPoly R E B} {Q : UvPoly R D A} {P' : UvPoly R E' B'} {Q' : UvPoly R D' A'}
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong Q.p] [R.HasPushforwardsAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p]
    [HasPullbacksAlong P'.p] [R.HasPushforwardsAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p]
    [HasPullbacksAlong Q'.p] [R.HasPushforwardsAlong Q'.p] [R.IsStableUnderPushforwardsAlong Q'.p]
    (e : E ⟶ E') (d : D ⟶ D') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) (hq : IsPullback Q.p d a Q'.p) :
    compDom P Q ⟶ compDom P' Q' :=
  let p := P.cartesianNatTrans P' b e hp.flip
  let pa := p.app A ≫ P'.functor.map a
  let r := pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p pa e b
    (by simp [pa, p]) hp.w
  pullback.map (P.sndProj A) Q.p (P'.sndProj A') Q'.p r d a
    (sndProj_map P e b a hp).symm hq.w

set_option backward.isDefEq.respectTransparency false in
theorem compDomMap_isPullback {E B D A E' B' D' A' : C}
    {P : UvPoly R E B} {Q : UvPoly R D A} {P' : UvPoly R E' B'} {Q' : UvPoly R D' A'}
    [HasPullbacksAlong P.p] [R.HasPushforwardsAlong P.p] [R.IsStableUnderPushforwardsAlong P.p]
    [HasPullbacksAlong Q.p] [R.HasPushforwardsAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p]
    [HasPullbacksAlong P'.p] [R.HasPushforwardsAlong P'.p] [R.IsStableUnderPushforwardsAlong P'.p]
    [HasPullbacksAlong Q'.p] [R.HasPushforwardsAlong Q'.p] [R.IsStableUnderPushforwardsAlong Q'.p]
    (e : E ⟶ E') (d : D ⟶ D') (b : B ⟶ B') (a : A ⟶ A')
    (hp : IsPullback P.p e b P'.p) (hq : IsPullback Q.p d a Q'.p) :
    IsPullback
      (compDomMap e d b a hp hq)
      (P.compP Q) (P'.compP Q')
      ((P.cartesianNatTrans P' b e hp.flip).app A ≫ P'.functor.map a) := by
  let p := P.cartesianNatTrans P' b e hp.flip
  let pa := p.app A ≫ P'.functor.map a
  let r := pullback.map (P.fstProj A) P.p (P'.fstProj A') P'.p pa e b
    (by simp [pa, p]) hp.w
  have htop :
      IsPullback (compDomMap e d b a hp hq)
        (pullback.fst (P.sndProj A) Q.p) (pullback.fst (P'.sndProj A') Q'.p) r := by
    refine IsPullback.back_face_of_comm_cube
      (pullback.fst (P.sndProj A) Q.p) (compDomMap e d b a hp hq)
      r (pullback.fst (P'.sndProj A') Q'.p)
      Q.p d a Q'.p
      (P.sndProj A) (pullback.snd (P'.sndProj A') Q'.p) (P'.sndProj A')
      (pullback.snd (P.sndProj A) Q.p)
      ⟨by simp [compDomMap]⟩ ⟨sndProj_map P e b a hp⟩
      ⟨by dsimp [compDomMap]; rw [pullback.lift_fst]⟩
      hq.flip (IsPullback.of_hasPullback (P.sndProj A) Q.p).flip
      (IsPullback.of_hasPullback (P'.sndProj A') Q'.p).flip
  have hbot :
      IsPullback r (pullback.fst (P.fstProj A) P.p) (pullback.fst (P'.fstProj A') P'.p) pa := by
    refine IsPullback.back_face_of_comm_cube
      (pullback.fst (P.fstProj A) P.p) r pa (pullback.fst (P'.fstProj A') P'.p)
      P.p e b P'.p
      (P.fstProj A) (pullback.snd (P'.fstProj A') P'.p) (P'.fstProj A')
      (pullback.snd (P.fstProj A) P.p)
      ⟨by simp [r]⟩ ⟨by simp [pa, p]⟩ ⟨by simp [r]⟩
      hp.flip (IsPullback.of_hasPullback (P.fstProj A) P.p).flip
      (IsPullback.of_hasPullback (P'.fstProj A') P'.p).flip
  exact htop.paste_vert hbot

end CompDomMap

section

variable {F : C} (Q : UvPoly R F B)
  [HasPullbacksAlong Q.p] [R.HasPushforwardsAlong Q.p] [R.IsStableUnderPushforwardsAlong Q.p]
  (ρ : E ⟶ F) (h : P.p = ρ ≫ Q.p)

@[reassoc (attr := simp)]
lemma verticalNatTrans_app_fstProj (X : C) :
    (verticalNatTrans P Q ρ h).app X ≫ P.fstProj X = Q.fstProj X :=
  MvPoly.verticalNatTrans_app_fstProj P.mvPoly Q.mvPoly ρ
    (isTerminal.hom_ext ..) h (isTerminal.hom_ext ..) (toOverTerminal.obj X)

lemma fst_verticalNatTrans_app {Γ : C} (X : C) (pair : Γ ⟶ Q @ X) :
    Equiv.fst (pair ≫ (verticalNatTrans P Q ρ h).app X) = Equiv.fst pair := by
  simp [Equiv.fst_eq]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma sndProj_verticalNatTrans (X : C) :
    pullback.map (Q.fstProj X) P.p (P.fstProj X) P.p
      ((verticalNatTrans P Q ρ h).app X) (𝟙 E) (𝟙 B) (by simp) (by simp) ≫
      P.sndProj X =
    pullback.lift (pullback.fst (Q.fstProj X) P.p) (pullback.snd (Q.fstProj X) P.p ≫ ρ)
      (by rw [Category.assoc, ← h]; exact pullback.condition) ≫ Q.sndProj X := by
  have hm := MvPoly.partialRightAdjointMap_comp_sndProj P.mvPoly Q.mvPoly ρ
    (isTerminal.hom_ext ..) h (toOverTerminal.obj X)
  have hleft : (P.verticalNatTrans Q ρ h).app X =
      ((PolynomialPartialAdjunction.partialRightAdjointMap P.mvPoly.i P.mvPoly.p
        Q.mvPoly.i Q.mvPoly.p ρ (isTerminal.hom_ext ..) h).app (toOverTerminal.obj X)).left :=
    MvPoly.verticalNatTrans_app_left P.mvPoly Q.mvPoly ρ (isTerminal.hom_ext ..) h
      (isTerminal.hom_ext ..) (toOverTerminal.obj X)
  have hmap :
      pullback.map (Q.fstProj X) P.p (P.fstProj X) P.p
          ((P.verticalNatTrans Q ρ h).app X) (𝟙 E) (𝟙 B) (by simp) (by simp) =
        pullback.map (Q.mvPoly.fstProj (toOverTerminal.obj X)).hom P.mvPoly.p
          (P.mvPoly.fstProj (toOverTerminal.obj X)).hom P.mvPoly.p
          ((PolynomialPartialAdjunction.partialRightAdjointMap P.mvPoly.i P.mvPoly.p
            Q.mvPoly.i Q.mvPoly.p ρ (isTerminal.hom_ext ..) h).app (toOverTerminal.obj X)).left
          (𝟙 E) (𝟙 B) (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp only [pullback.map, pullback.lift_fst]
      erw [pullback.lift_fst, hleft]
      rfl
    · simp only [pullback.map, pullback.lift_snd]
      erw [pullback.lift_snd]
      rfl
  rw [hmap]
  exact hm

set_option backward.isDefEq.respectTransparency false in
lemma snd'_verticalNatTrans_app {Γ : C} (X : C) (pair : Γ ⟶ Q @ X) {pb f g}
    (H : IsPullback (P := pb) f g (Equiv.fst pair) Q.p) {pb' f' g'}
    (H' : IsPullback (P := pb') f' g' (Equiv.fst pair) P.p) :
    Equiv.snd' (pair ≫ (verticalNatTrans P Q ρ h).app X) (by
      rw [← fst_verticalNatTrans_app P Q] at H'
      exact H') =
    (H.lift f' (g' ≫ ρ) (by simp [H'.w, h])) ≫
    Equiv.snd' pair H := by
  conv_lhs => rw [Equiv.snd'_eq]
  conv_rhs => rw [Equiv.snd'_eq]
  have h1 :
      pullback.lift (f' ≫ pair ≫ (verticalNatTrans P Q ρ h).app X) g'
        (by
          simp only [Category.assoc, verticalNatTrans_app_fstProj]
          simpa [Equiv.fst_eq] using H'.w) =
      pullback.lift (f' ≫ pair) g' (by simpa [Equiv.fst_eq] using H'.w) ≫
        pullback.map (Q.fstProj X) P.p (P.fstProj X) P.p
          ((verticalNatTrans P Q ρ h).app X) (𝟙 E) (𝟙 B) (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp
  rw [h1, Category.assoc, sndProj_verticalNatTrans, ← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma mk'_comp_verticalNatTrans_app {Γ : C} (X : C) (b : Γ ⟶ B) {pb f g}
    (H : IsPullback (P := pb) f g b Q.p) (x : pb ⟶ X) {pb' f' g'}
    (H' : IsPullback (P := pb') f' g' b P.p) :
    Equiv.mk' b H x ≫ (verticalNatTrans P Q ρ h).app X = Equiv.mk' b H'
      (H.lift f' (g' ≫ ρ) (by simp [H'.w, h]) ≫ x) := by
  refine Equiv.ext' (by simpa [fst_verticalNatTrans_app] using H')
    (by simp [Equiv.fst_eq]) ?_
  rw [snd'_verticalNatTrans_app P Q ρ h X (Equiv.mk' b H x) (by simpa using H) (by simpa using H')]
  simp

end

end

end UvPoly

end CategoryTheory

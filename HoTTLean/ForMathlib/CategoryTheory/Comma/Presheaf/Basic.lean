import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.Tactic.DepRewrite
import HoTTLean.ForMathlib
import HoTTLean.ForMathlib.CategoryTheory.Adjunction.Basic
import HoTTLean.ForMathlib.CategoryTheory.Yoneda

/-! ## Slice categories over representable presheaves -/

namespace CategoryTheory

open Category Opposite

universe w v u u₁

section

namespace costructuredArrowYonedaEquivOver

variable {C : Type u} [Category.{v} C] {A : C}

/-- Functor from `CostructuredArrow yoneda (yoneda.obj A)` to `Over A`. -/
@[simps!]
def functor : CostructuredArrow yoneda (yoneda.obj A) ⥤ Over A where
  obj X := Over.mk ((CategoryTheory.Yoneda.fullyFaithful).preimage X.hom)
  map {X Y} f := Over.homMk f.left (by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    simp only [Over.mk_left, Over.mk_hom, Functor.map_comp,
      Functor.FullyFaithful.map_preimage]
    simp [CostructuredArrow.w f])

/-- Inverse functor from `Over A` to `CostructuredArrow yoneda (yoneda.obj A)`. -/
@[simps!]
def inverse : Over A ⥤ CostructuredArrow yoneda (yoneda.obj A) where
  obj X := CostructuredArrow.mk (yoneda.map X.hom)
  map f := CostructuredArrow.homMk f.left

/-- Unit isomorphism for `costructuredArrowYonedaEquivOver`. -/
@[simps!]
def unitIso : 𝟭 (CostructuredArrow yoneda (yoneda.obj A)) ≅ functor ⋙ inverse :=
  NatIso.ofComponents
    (fun _ => CostructuredArrow.isoMk (Iso.refl _) (by
      dsimp [functor, inverse]
      simp [Functor.FullyFaithful.map_preimage]))
    (fun _ => by
      ext
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      simp)

/-- Counit isomorphism for `costructuredArrowYonedaEquivOver`. -/
@[simps!]
def counitIso : inverse ⋙ functor (A := A) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun _ => Over.isoMk (Iso.refl _) (by
      dsimp [functor, inverse]
      simp [Functor.FullyFaithful.preimage_map]))
    (fun f => by
      ext
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp)

end costructuredArrowYonedaEquivOver

open costructuredArrowYonedaEquivOver

variable {C : Type u} [Category.{v} C] {A : C}

/-- Equivalence between `CostructuredArrow yoneda (yoneda.obj A)` and `Over A`. -/
@[simps]
def costructuredArrowYonedaEquivOver :
    CostructuredArrow yoneda (yoneda.obj A) ≌ CategoryTheory.Over A where
  functor := functor
  inverse := inverse
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp _ := by
    ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- Composition of `inverse` and `CostructuredArrow.toOver` equals `Over.post yoneda`. -/
def costructuredArrowYonedaEquivOver.inverseCompToOverIso :
    inverse ⋙ CostructuredArrow.toOver yoneda (yoneda.obj A) ≅ Over.post yoneda :=
  Iso.refl _

/-- Equivalence between `Over (yoneda.obj A)` and presheaves on `Over A`. -/
def overYonedaEquivPresheafOver :
    CategoryTheory.Over (yoneda.obj A) ≌ ((CategoryTheory.Over A)ᵒᵖ ⥤ Type v) :=
  (overEquivPresheafCostructuredArrow (yoneda.obj A)).trans
    costructuredArrowYonedaEquivOver.op.congrLeft

/-- `overYonedaEquivPresheafOver.functor` sends `Over.mk (yoneda.map B.hom)` to `yoneda.obj B`. -/
def overYonedaEquivPresheafOver.functorObjMkYonedaIso (B : Over A) :
    overYonedaEquivPresheafOver.functor.obj (Over.mk (yoneda.map B.hom)) ≅ yoneda.obj B :=
  calc overYonedaEquivPresheafOver.functor.obj (Over.mk (yoneda.map B.hom))
    _ ≅ _ := Functor.isoWhiskerLeft inverse.op <|
      (CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow (yoneda.obj A)).app
      (.mk (yoneda.map B.hom))
    _ ≅ yoneda.obj B := NatIso.ofComponents (fun _ =>
        costructuredArrowYonedaEquivOver.fullyFaithfulInverse.homEquiv.symm.toIso)
      (fun {X Y} f => by
        apply ConcreteCategory.hom_ext
        intro a
        change costructuredArrowYonedaEquivOver.fullyFaithfulInverse.homEquiv.symm
            (inverse.map f.unop ≫ a) =
          f.unop ≫ costructuredArrowYonedaEquivOver.fullyFaithfulInverse.homEquiv.symm a
        apply costructuredArrowYonedaEquivOver.fullyFaithfulInverse.map_injective
        simp only [Functor.map_comp]
        erw [Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.homEquiv_symm_apply,
          Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
        rfl)

/-- Representability of `overYonedaEquivPresheafOver.functor.obj X` via `inverse.op`. -/
def overYonedaEquivPresheafOver.yonedaObjFunctorObjIso (X : Over y(A)) :
    y(overYonedaEquivPresheafOver.functor.obj X) ≅
    overYonedaEquivPresheafOver.inverse.op ⋙ yoneda.obj X :=
  (overYonedaEquivPresheafOver.symm.toAdjunction.representableBy X).toIso

/-- Composition of `Over.post yoneda` with `overYonedaEquivPresheafOver.functor` is `yoneda`. -/
def overYonedaEquivPresheafOver.postYonedaCompFunctorIso :
    Over.post yoneda ⋙ (overYonedaEquivPresheafOver (A := A)).functor ≅ yoneda :=
  calc _
    _ ≅ (inverse ⋙ CostructuredArrow.toOver yoneda (yoneda.obj A)) ⋙
        (overYonedaEquivPresheafOver (A := A)).functor :=
      Functor.isoWhiskerRight inverseCompToOverIso _
    _ ≅ ((inverse ⋙ CostructuredArrow.toOver yoneda (yoneda.obj A)) ⋙
        (overEquivPresheafCostructuredArrow y(A)).functor) ⋙
        costructuredArrowYonedaEquivOver.op.congrLeft.functor :=
      (Functor.associator ..).symm
    _ ≅ (inverse ⋙ (CostructuredArrow.toOver yoneda (yoneda.obj A)) ⋙
        (overEquivPresheafCostructuredArrow y(A)).functor) ⋙
        costructuredArrowYonedaEquivOver.op.congrLeft.functor :=
      Functor.isoWhiskerRight (Functor.associator ..) _
    _ ≅ (inverse ⋙ yoneda) ⋙ costructuredArrowYonedaEquivOver.op.congrLeft.functor :=
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
        (CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow ..)) _
    _ ≅ inverse ⋙ yoneda ⋙ costructuredArrowYonedaEquivOver.op.congrLeft.functor :=
      Functor.associator ..
    _ ≅ inverse ⋙ functor ⋙ yoneda :=
      Functor.isoWhiskerLeft _ costructuredArrowYonedaEquivOver.yonedaCompCongrLeftFunctorIso
    _ ≅ 𝟭 _ ⋙ yoneda :=
      (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight counitIso _
    _ ≅ yoneda :=
      yoneda.leftUnitor

/-- Composition of `yoneda` with `overYonedaEquivPresheafOver.inverse` is `Over.post yoneda`. -/
def overYonedaEquivPresheafOver.yonedaCompInverseIso :
    yoneda ⋙ (overYonedaEquivPresheafOver (A := A)).inverse ≅ Over.post yoneda :=
  (Iso.isoCompInverse postYonedaCompFunctorIso).symm

end

section

variable {C : Type u} [SmallCategory C] {A : C} {D : Type*} [Category D]

open overYonedaEquivPresheafOver

/-- The natural hom-set bijection as an isomorphism of profunctors
```
  Psh(Over A) (y(-), overYonedaEquivPresheafOver.functor (⋆)) ≅
  Over (y(A)) (yoneda ⋙ inverse (-), ⋆) ≅
  Over (y(A)) (Over.post yoneda (-), ⋆)
```
-/
def overYonedaEquivPresheafOver.homIso : overYonedaEquivPresheafOver.functor ⋙ yoneda ⋙
    (Functor.whiskeringLeft (Over A)ᵒᵖ ((Over A)ᵒᵖ ⥤ Type u)ᵒᵖ (Type u)).obj yoneda.op ≅
    yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
  calc overYonedaEquivPresheafOver.functor ⋙ yoneda ⋙
      (Functor.whiskeringLeft _ _ _).obj yoneda.op
    -- `Psh(Over A) (y(-), functor (⋆))`
    _ ≅ (overYonedaEquivPresheafOver.functor ⋙ yoneda) ⋙
        (Functor.whiskeringLeft _ _ _).obj yoneda.op :=
      (Functor.associator ..).symm
    -- `Over (y(A)) (yoneda ⋙ inverse (-), ⋆)`
    _ ≅ (yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj overYonedaEquivPresheafOver.inverse.op) ⋙
        (Functor.whiskeringLeft _ _ _).obj yoneda.op :=
      Functor.isoWhiskerRight overYonedaEquivPresheafOver.symm.toAdjunction.homIso.symm _
    _ ≅ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj overYonedaEquivPresheafOver.inverse.op ⋙
        (Functor.whiskeringLeft _ _ _).obj yoneda.op :=
      Functor.associator ..
    _ ≅ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
        (yoneda.op ⋙ overYonedaEquivPresheafOver.inverse.op) :=
      Functor.isoWhiskerLeft _ (Functor.whiskeringLeftObjCompIso ..).symm
    _ ≅ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
        (yoneda ⋙ overYonedaEquivPresheafOver.inverse).op :=
      Functor.isoWhiskerLeft _ (Functor.mapIso _ (Functor.opComp ..).symm)
    -- `Over (y(A)) (Over.post yoneda (-), ⋆)`
    _ ≅ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
      Functor.isoWhiskerLeft _ (Functor.mapIso _
        (NatIso.op overYonedaEquivPresheafOver.yonedaCompInverseIso.symm))

/-- To show that `F ≅ G : D ⥤ Over y(A)`
it suffices to show the natural isomorphism of profunctors
`Over (y(A)) (Over.post yoneda (-), F(⋆)) ≅ Over (y(A)) (Over.post yoneda (-), G(⋆))` -/
def Over.yonedaNatIsoMk {F G : D ⥤ Over (yoneda.obj A)}
    (α : F ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op ≅
      G ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op) :
    F ≅ G :=
  -- `Psh(Over A) (y(-), F ⋙ functor (⋆)) ≅ Over (y(A)) (Over.post yoneda (-), F(⋆))`
  let β (F) : (F ⋙ (overYonedaEquivPresheafOver).functor) ⋙
        yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj yoneda.op ≅
      F ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
    (Functor.associator ..).symm ≪≫ Functor.isoWhiskerLeft F overYonedaEquivPresheafOver.homIso
  -- to show `F ≅ G : D ⥤ Over (yoneda.obj A)`
  (overYonedaEquivPresheafOver.fullyFaithfulFunctor.whiskeringRight _).preimageIso
  -- it suffices to compose with the equivalence
  -- `overYonedaEquivPresheafOver : Over (y(A)) ≌ Psh (Over A)` and show
  -- `F ⋙ overYonedaEquivPresheafOver.functor ≅ G ⋙ overYonedaEquivPresheafOver.functor`
  (functorToPresheafIsoMk (β F ≪≫ α ≪≫ (β G).symm))
  -- an isomorphism `F ⋙ functor ≅ G ⋙ functor : Psh C` amounts to
  -- an isomorphism `Psh(Over A) (y(-), F ⋙ functor (⋆)) ≅ Psh(Over A) (y(-), G ⋙ functor (⋆))`
  -- amounts to
  -- an isomorphism
  -- `Over (y(A)) (Over.post yoneda (-), F(⋆)) ≅ Over (y(A)) (Over.post yoneda (-), G(⋆))`

end

end CategoryTheory

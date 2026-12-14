import Mathlib.CategoryTheory.Adjunction.Basic

/-! ## Adjunction and equivalence helpers -/

namespace CategoryTheory

open CategoryTheory.Functor NatIso Category

-- declare the `v`'s first; see `CategoryTheory.Category` for an explanation
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂}

/-- The natural hom-set isomorphism `C(F(-),⋆) ≅ D(-,G(⋆))` given by an adjunction. -/
def Adjunction.homIso [Category.{v₁} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op ≅ G ⋙ yoneda :=
  NatIso.ofComponents
    (fun X => (adj.representableBy X).toIso.symm)
    (fun {_ _} _ => by
      ext
      simp [Functor.RepresentableBy.toIso, Functor.representableByEquiv,
        adj.homEquiv_naturality_right])

namespace Equivalence

variable [Category.{v₂} D] {e : C ≌ D}

/-- Equivalence between natural isomorphisms `X ⋙ e.functor ≅ Y` and `X ≅ Y ⋙ e.inverse`. -/
@[simps]
def compFunctorNatIsoEquiv {J : Type*} [Category J] (X : J ⥤ C) (Y : J ⥤ D) :
    (X ⋙ e.functor ≅ Y) ≃ (X ≅ Y ⋙ e.inverse) where
  toFun := Iso.isoCompInverse
  invFun α := (Iso.isoCompInverse (H := e.symm) α.symm).symm
  left_inv := by cat_disch
  right_inv := by cat_disch

end Equivalence

end CategoryTheory

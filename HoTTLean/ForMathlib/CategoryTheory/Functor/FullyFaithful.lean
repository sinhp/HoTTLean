import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Yoneda

/-! ## Fully faithful functor hom-set isomorphism -/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory
namespace Functor
namespace FullyFaithful

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₁} D]
variable {F : C ⥤ D} (hF : F.FullyFaithful)

/-- The natural isomorphism of hom-sets `C(-,⋆) ≅ D(F(-),F(⋆))`. -/
def homIso : yoneda ≅ F ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => hF.homEquiv.toIso))

end FullyFaithful
end Functor
end CategoryTheory

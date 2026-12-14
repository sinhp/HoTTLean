import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! ## Pullbacks along identities -/

noncomputable section

open CategoryTheory

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

instance {X : C} : HasPullbacksAlong (𝟙 X) := by
  intro _ h
  exact IsPullback.hasPullback (IsPullback.id_horiz h)

end CategoryTheory.Limits

import Mathlib.CategoryTheory.Localization.Predicate

import HoTTLean.ForMathlib.CategoryTheory.Groupoid
import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.Basic

noncomputable section

namespace CategoryTheory.Localization
open Category Functor

variable {C D : Type*} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C) (E : Type*)
  [Category E]

variable {D₁ D₂ : Type _} [Category D₁] [Category D₂] (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂)
  (W' : MorphismProperty C) [L₁.IsLocalization W'] [L₂.IsLocalization W']

end CategoryTheory.Localization

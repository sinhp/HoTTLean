/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Joël Riou
-/
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Relation of morphism properties with limits

This file extends `Mathlib.CategoryTheory.MorphismProperty.Limits` with `HasObjects`,
stating that every morphism into a terminal object belongs to the morphism property.
-/

universe v u

namespace CategoryTheory

open Category Limits

namespace MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A morphism property satisfies `HasObjects` when any map `! : X ⟶ Y` to a terminal
object `Y` satisfies the morphism property. -/
class HasObjects (P : MorphismProperty C) : Prop where
  obj_mem {X Y : C} (f : X ⟶ Y) : Limits.IsTerminal Y → P f

end MorphismProperty

end CategoryTheory

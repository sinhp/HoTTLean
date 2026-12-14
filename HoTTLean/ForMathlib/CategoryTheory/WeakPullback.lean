import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

noncomputable section

namespace CategoryTheory

open Limits

/-- A weak pullback square: a commutative square with chosen (not necessarily unique) lifts. -/
structure WeakPullback {C : Type*} [Category C]
    {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    extends CommSq fst snd f g where
  lift {W : C} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) : W ⟶ P
  lift_fst' {W : C} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) : lift a b h ≫ fst = a
  lift_snd' {W : C} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) : lift a b h ≫ snd = b

namespace WeakPullback

variable {C : Type*} [Category C]
  {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (wp : WeakPullback fst snd f g)

/-- A weak pullback is coherent when its chosen lifts commute with precomposition. -/
class IsCoherent : Prop where
  comp_left {W W' : C} {σ : W' ⟶ W}
    {a : W ⟶ X} {b : W ⟶ Y} (h : a ≫ f = b ≫ g)
    {a' : W' ⟶ X} {b' : W' ⟶ Y}
    (σ_a : σ ≫ a = a') (σ_b : σ ≫ b = b') :
    σ ≫ wp.lift a b h = wp.lift a' b' (by simp [h, ← σ_a, ← σ_b])

section

variable {W : C} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g)

@[simp]
lemma lift_fst : wp.lift a b h ≫ fst = a := lift_fst' _ _ _ _

@[simp]
lemma lift_snd : wp.lift a b h ≫ snd = b := lift_snd' _ _ _ _

/-- Factor a weak pullback lift through the canonical pullback to make it coherent. -/
def coherentLift [HasPullback f g] : W ⟶ P :=
  pullback.lift a b h ≫ wp.lift (pullback.fst _ _) (pullback.snd _ _) pullback.condition

@[simp]
lemma coherentLift_fst [HasPullback f g] : wp.coherentLift a b h ≫ fst = a := by
  simp only [coherentLift, Category.assoc, wp.lift_fst, pullback.lift_fst]

@[simp]
lemma coherentLift_snd [HasPullback f g] : wp.coherentLift a b h ≫ snd = b := by
  simp only [coherentLift, Category.assoc, wp.lift_snd, pullback.lift_snd]

lemma coherentLift_comp_left [HasPullback f g] {W'} (σ : W' ⟶ W) :
    σ ≫ wp.coherentLift a b h =
    wp.coherentLift (σ ≫ a) (σ ≫ b) (by simp [h]) := by
  simp only [coherentLift, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

end

lemma coherentLift_comp_left' [HasPullback f g]
    {W W' : C} {σ : W' ⟶ W}
    {a : W ⟶ X} {b : W ⟶ Y} (h : a ≫ f = b ≫ g)
    {a' : W' ⟶ X} {b' : W' ⟶ Y} (σ_a : σ ≫ a = a') (σ_b : σ ≫ b = b') :
    σ ≫ wp.coherentLift a b h =
    wp.coherentLift a' b' (by simp [h, ← σ_a, ← σ_b]) := by
  subst σ_a σ_b
  exact wp.coherentLift_comp_left a b h σ

/-- Replace the lifts of a weak pullback with coherent lifts when `HasPullback f g` holds. -/
def coherent [HasPullback f g] : WeakPullback fst snd f g where
  w := wp.w
  lift a b h := wp.coherentLift a b h
  lift_fst' a b h := wp.coherentLift_fst a b h
  lift_snd' a b h := wp.coherentLift_snd a b h

instance [HasPullback f g] : IsCoherent (coherent wp) where
  comp_left h _ _ σ_a σ_b := wp.coherentLift_comp_left' h σ_a σ_b

end WeakPullback
end CategoryTheory
end

import HoTTLean.Frontend.Commands
import HoTTLean.Model.Structured.Interpretation
import HoTTLean.Groupoids.StructuredModel

noncomputable section

/-! ## Theory -/

declare_theory unitt

namespace UniTT

unitt axiom funext {α : Type} {β : α → Type} (f g : (a : α) → β a) :
  (∀ a, Identity (f a) (g a)) → Identity f g

unitt axiom Unit : Type
unitt axiom u : Unit
unitt axiom uniq_u (u' : Unit) : Identity u' u

unitt #print u -- Prints `axiom u : Unit`
#print u -- Prints `def u : CheckedAx (Axioms.empty.snoc Unit) := …`

unitt def uniq_fn {A : Type} (f g : A → Unit) : Identity f g := by
  apply funext; intro; exact (uniq_u _).trans₀ (uniq_u _).symm₀

/-! ## Interpretation -/

open SynthLean
open CategoryTheory ChosenTerminal Model StructuredUniverse GroupoidModel

theorem slen : univMax ≤ liftSeq.length := by decide

def Groupoid.asTy (G : Type 0) [Groupoid.{0, 0} G] : (𝟭_ Ctx.{4}) ⟶ liftSeq[0].Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj (Grpd.of G))

def sUnit : (𝟭_ Ctx.{4}) ⟶ liftSeq[0].Ty :=
  Groupoid.asTy (Discrete _root_.Unit)

def sUnit' : (𝟭_ Ctx.{4}) ⟶ liftSeq[1].Tm :=
  liftSeq.code (Nat.zero_lt_succ _) sUnit

@[simp]
theorem sUnit'_tp : sUnit' ≫ liftSeq[1].tp = (liftSeq.homSucc 0).wkU _ := by
  exact liftSeq.code_tp (Nat.zero_lt_succ _) sUnit

def I : Interpretation Lean.Name liftSeq where
  ax := fun
    | ``Unit, 1, _ => some sUnit'
    | _, _, _ => none

theorem I_wf : I.Wf slen Unit.snocAxioms where
  ax := by
    intro _ _ Ec
    unfold CheckedAx.snocAxioms Axioms.snoc at Ec
    split_ifs at Ec <;> cases Ec
    refine ⟨sUnit', ?_, sUnit' ≫ liftSeq[1].tp, ?_, rfl⟩
    · subst_vars
      rfl
    · subst_vars
      exact I.mem_ofType_univ.2 ⟨rfl, sUnit'_tp⟩

instance : Fact (I.Wf slen Unit.snocAxioms) := ⟨I_wf⟩

example : I.interpTm Unit.wf_val = sUnit' := by
  have hmem : I.interpTm Unit.wf_val ∈ I.ofTerm _ Unit.l Unit.val :=
    I.interpTm_mem Unit.wf_val
  obtain ⟨sc, hsc, hcomp⟩ := I.mem_ofTerm_ax.1 hmem
  have hax : I.ax Unit.name Unit.l = some sUnit' := rfl
  cases hsc.symm.trans hax
  exact hcomp.trans (by
    change isTerminal.from terminal ≫ sUnit' = sUnit'
    rw [isTerminal.hom_ext (isTerminal.from terminal) (𝟙 terminal), Category.id_comp])

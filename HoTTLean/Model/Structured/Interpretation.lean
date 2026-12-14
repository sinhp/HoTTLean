import HoTTLean.Model.Structured.UHom
import HoTTLean.Model.Unstructured.Interpretation

/-!
# Interpretation of syntax into structured π-clan universes

This file defines `Model.StructuredUniverse.Interpretation`, semantic typing
and term interpretation (`ofCtx`, `ofType`, `ofTerm`), well-formedness (`Wf`),
soundness (`ofType_ofTerm_sound`), and total evaluation (`interpCtx`, `interpTy`,
`interpTm`) for sequences of structured universes `Model.StructuredUniverse.UHomSeq`
in a π-clan, delegating cleanly to `Model.UnstructuredUniverse.Interpretation`.
-/

universe v u

noncomputable section

open CategoryTheory Limits ChosenTerminal SynthLean

namespace Model

namespace StructuredUniverse

variable {𝒞 : Type u} [Category.{v} 𝒞] {R : MorphismProperty 𝒞} [ChosenTerminal 𝒞]

namespace UHomSeq

/-- `s.ExtSeq Γ Γ'` is a sequence of context extension steps from `Γ` to `Γ'`. -/
abbrev ExtSeq (s : UHomSeq R) (Γ : 𝒞) : 𝒞 → Type (max u v) :=
  UnstructuredUniverse.UHomSeq.ExtSeq s.toUnstructured Γ

/-- A contextual object `1.Aₙ₋₁.….A₀` built in `s`. -/
abbrev CObj (s : UHomSeq R) : Type (max u v) :=
  UnstructuredUniverse.UHomSeq.CObj s.toUnstructured

/-- The empty contextual object `1`. -/
abbrev nilCObj (s : UHomSeq R) : s.CObj :=
  UnstructuredUniverse.UHomSeq.nilCObj s.toUnstructured

end UHomSeq

/-- An interpretation of a signature consists of a semantic term for each named axiom. -/
structure Interpretation (χ : Type*) (s : UHomSeq R) where
  ax (c : χ) (l : Nat) (_ : l < s.length + 1 := by get_elem_tactic) :
    Option ((𝟭_ 𝒞) ⟶ s[l].Tm)

namespace Interpretation

/-- Forget the `MorphismProperty R` witnesses in an `Interpretation`. -/
def toUnstructured {s : UHomSeq R} {χ : Type*} (I : Interpretation χ s) :
    UnstructuredUniverse.Interpretation χ s.toUnstructured where
  ax c l h := I.ax c l h

/-- Lift an unstructured `Interpretation` to a structured `Interpretation`. -/
def ofUnstructured {s : UHomSeq R} {χ : Type*}
    (I : UnstructuredUniverse.Interpretation χ s.toUnstructured) :
    Interpretation χ s where
  ax c l h := I.ax c l h

def empty (χ : Type*) (s : UHomSeq R) : Interpretation χ s where
  ax _ _ _ := none

def snoc {χ : Type*} [DecidableEq χ] {s : UHomSeq R} (I : Interpretation χ s) (c : χ) (l : Nat)
    (l_lt : l < s.length) (sc : (𝟭_ 𝒞) ⟶ s[l].Tm) :
    Interpretation χ s where
  ax d k _ := if h : c = d ∧ k = l then some (h.2 ▸ sc) else I.ax d k

section

variable [R.HasPullbacks] [R.IsStableUnderBaseChange] [R.HasObjects] [R.IsMultiplicative]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R]
  {s : UHomSeq R} {χ : Type*} (I : Interpretation χ s)
  [s.PiSeq] [s.SigSeq] [s.IdSeq]

def ofType (Γ : s.CObj) (l : Nat) (A : Expr χ)
    (llen : l < s.length + 1 := by get_elem_tactic) : Part (Γ.1 ⟶ s[l].Ty) :=
  UnstructuredUniverse.Interpretation.ofType I.toUnstructured Γ l A llen

def ofTerm (Γ : s.CObj) (l : Nat) (t : Expr χ)
    (llen : l < s.length + 1 := by get_elem_tactic) : Part (Γ.1 ⟶ s[l].Tm) :=
  UnstructuredUniverse.Interpretation.ofTerm I.toUnstructured Γ l t llen

def ofCtx (Γ : Ctx χ) : Part s.CObj :=
  UnstructuredUniverse.Interpretation.ofCtx I.toUnstructured Γ

@[simp]
theorem mem_ofType_pi {Γ l i j A B} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.pi i j A B) llen ↔
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (B' : ((Γ.snoc ilen A').fst) ⟶ s[j].Ty), B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    x = lij ▸ (s.polyPi i j ilen jlen).mkPi A' B' := by
  dsimp only [ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofType_pi I.toUnstructured

@[simp]
theorem mem_ofType_sigma {Γ l i j A B} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.sigma i j A B) llen ↔
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (B' : ((Γ.snoc ilen A').fst) ⟶ s[j].Ty), B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    x = lij ▸ (s.polySig i j ilen jlen).mkSig A' B' := by
  dsimp only [ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofType_sigma I.toUnstructured

@[simp]
theorem mem_ofType_Id {Γ l i A a b} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.Id i A a b) llen ↔
    ∃ (A' : Γ.fst ⟶ s[l].Ty), A' ∈ I.ofType Γ l A ∧
    ∃ (a' : Γ.fst ⟶ s[l].Tm), a' ∈ I.ofTerm Γ l a ∧
    ∃ (b' : Γ.fst ⟶ s[l].Tm), b' ∈ I.ofTerm Γ l b ∧
    ∃ eq : a' ≫ s[l].tp = A',
    ∃ eq' : b' ≫ s[l].tp = A',
    x = (s.idIntro l llen).toUnstructured.Id a' b' eq eq' := by
  dsimp only [ofType, ofTerm]
  exact UnstructuredUniverse.Interpretation.mem_ofType_Id I.toUnstructured

@[simp]
theorem mem_ofType_el {Γ l t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.el t) llen ↔
    ∃ llen : l < s.length,
    ∃ A : Γ.1 ⟶ s[l + 1].Tm, A ∈ I.ofTerm Γ (l + 1) t ∧
    ∃ A_tp : A ≫ s[l + 1].tp = (s.homSucc l).wkU Γ.1,
    x = s.el llen A A_tp := by
  dsimp only [ofType, ofTerm]
  exact UnstructuredUniverse.Interpretation.mem_ofType_el I.toUnstructured

@[simp]
theorem ofTerm_bvar {Γ l i} {llen : l < s.length + 1} :
    I.ofTerm Γ l (.bvar i) llen = Γ.var llen i := rfl

@[simp]
theorem mem_ofTerm_ax {Γ c A l} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.ax c A) llen ↔
    ∃ sc, I.ax c l = some sc ∧
    x = isTerminal.from Γ.1 ≫ sc := by
  dsimp only [ofTerm]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_ax I.toUnstructured

@[simp]
theorem mem_ofTerm_lam {Γ l i j A e} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.lam i j A e) llen ↔
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    ∃ (A' : Γ.1 ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (e' : ((Γ.snoc ilen A').1) ⟶ s[j].Tm), e' ∈ I.ofTerm (Γ.snoc ilen A') j e ∧
    x = lij ▸ (s.polyPi i j ilen jlen).mkLam A' e' := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_lam I.toUnstructured

@[simp]
theorem mem_ofTerm_app {Γ l i j B f a} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.app i j B f a) llen ↔
    ∃ ilen : i < s.length + 1,
    ∃ f' : Γ.1 ⟶ s[max i l].Tm, f' ∈ I.ofTerm Γ (max i l) f ∧
    ∃ a' : Γ.1 ⟶ s[i].Tm, a' ∈ I.ofTerm Γ i a ∧
    ∃ A', ∃ eq : a' ≫ s[i].tp = A',
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[l].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') l B ∧
    ∃ h, x = (s.polyPi i l ilen llen).mkApp A' B' f' h a' eq := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_app I.toUnstructured

@[simp]
theorem mem_ofTerm_pair {Γ l i j B t u} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.pair i j B t u) llen ↔
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    ∃ t' : Γ.1 ⟶ s[i].Tm, t' ∈ I.ofTerm Γ i t ∧
    ∃ A', ∃ eq : t' ≫ s[i].tp = A',
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[j].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    ∃ u' : Γ.1 ⟶ s[j].Tm, u' ∈ I.ofTerm Γ j u ∧
    ∃ u_tp : u' ≫ s[j].tp = (s[i].sec _ t' eq) ≫ B',
    x = lij ▸ (s.polySig i j ilen jlen).mkPair A' B' t' eq u' u_tp := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_pair I.toUnstructured

@[simp]
theorem mem_ofTerm_fst {Γ l i j A B p} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.fst i j A B p) llen ↔
    have ilen : l < s.length + 1 := by omega
    ∃ jlen : j < s.length + 1,
    ∃ (A' : Γ.fst ⟶ s[l].Ty), A' ∈ I.ofType Γ l A ∧
    ∃ B' : ((Γ.snoc llen A').1) ⟶ s[j].Ty,
      B' ∈ I.ofType (Γ.snoc llen A') j B ∧
    ∃ p' : Γ.1 ⟶ s[max l j].Tm, p' ∈ I.ofTerm Γ (max l j) p ∧
    ∃ p_tp : p' ≫ s[max l j].tp = (s.polySig l j llen jlen).mkSig A' B',
    x = (s.polySig l j llen jlen).mkFst A' B' p' p_tp := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_fst I.toUnstructured

@[simp]
theorem mem_ofTerm_snd {Γ l i j A B p} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.snd i j A B p) llen ↔
    have llen : l < s.length + 1 := by omega
    ∃ ilen : i < s.length + 1,
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[l].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') l B ∧
    ∃ p' : Γ.1 ⟶ s[max i l].Tm, p' ∈ I.ofTerm Γ (max i l) p ∧
    ∃ p_tp : p' ≫ s[max i l].tp = (s.polySig i l ilen llen).mkSig A' B',
    x = (s.polySig i l ilen llen).mkSnd A' B' p' p_tp := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_snd I.toUnstructured

@[simp]
theorem mem_ofTerm_refl {Γ l i t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.refl i t) llen ↔
    ∃ t' ∈ I.ofTerm Γ l t llen, x = (s.idIntro l llen).toUnstructured.refl t' rfl := by
  dsimp only [ofTerm]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_refl I.toUnstructured

@[simp]
theorem mem_ofTerm_idRec {Γ l i j t M r u h} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.idRec i j t M r u h) llen ↔
    ∃ ilen : i < s.length + 1,
    ∃ t' : Γ.1 ⟶ s[i].Tm, t' ∈ I.ofTerm Γ i t ∧
    ∃ A' : Γ.1 ⟶ s[i].Ty, ∃ t_tp : t' ≫ s[i].tp = A',
    ∃ I', ∃ I_eq : I' = (s.idIntro i ilen).toUnstructured.weakenId t' t_tp,
    ∃ M' : ((Γ.snoc ilen A').snoc ilen I').1 ⟶ s[l].Ty,
      M' ∈ I.ofType ((Γ.snoc ilen A').snoc ilen I') l M ∧
    ∃ r' : Γ.1 ⟶ s[l].Tm, r' ∈ I.ofTerm Γ l r ∧
    ∃ r_tp,
    ∃ u' : Γ.1 ⟶ s[i].Tm, u' ∈ I.ofTerm Γ i u ∧
    ∃ u_tp : u' ≫ s[i].tp = A',
    ∃ h' : Γ.1 ⟶ s[i].Tm, h' ∈ I.ofTerm Γ i h ∧
    ∃ h_tp : h' ≫ s[i].tp = (s.idIntro i ilen).toUnstructured.Id t' u' t_tp u_tp,
    x = (letI := UHomSeq.IdSeq.coherent s i l ilen llen
      (s.idElim i l ilen llen).toUnstructured.idRec
        t' t_tp I' I_eq M' r' r_tp u' u_tp h' h_tp) := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_idRec I.toUnstructured

@[simp]
theorem mem_ofTerm_code {Γ l t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.code t) llen ↔
    ∃ i, ∃ li : l = i + 1,
    ∃ (t' : Γ.fst ⟶ s[i].Ty), t' ∈ I.ofType Γ i t ∧
    x = li ▸ s.code (by omega) t' := by
  dsimp only [ofTerm, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofTerm_code I.toUnstructured

@[simp]
theorem mem_ofType_univ {Γ l i} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.univ i) llen ↔
    ∃ li : l = i + 1,
    x = li ▸ (s.homSucc i).wkU Γ.1 := by
  dsimp only [ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofType_univ I.toUnstructured

@[simp]
theorem ofCtx_nil : I.ofCtx [] = s.nilCObj := rfl

@[simp]
theorem mem_ofCtx_snoc {Γ A l sΓ'} :
    sΓ' ∈ I.ofCtx ((A, l) :: Γ) ↔
    ∃ sΓ ∈ I.ofCtx Γ, ∃ llen, ∃ sA ∈ I.ofType sΓ l A llen, sΓ' = sΓ.snoc llen sA := by
  dsimp only [ofCtx, ofType]
  exact UnstructuredUniverse.Interpretation.mem_ofCtx_snoc I.toUnstructured

section

variable (slen : univMax ≤ s.length)

/-- `I` is a well-formed interpretation of the axiom environment `E`. -/
structure Wf (I : Interpretation χ s) (E : Axioms χ) : Prop where
  ax {c Al} (Ec : E c = some Al) :
    ∃ sc, I.ax c Al.1.2 = some sc ∧
    ∃ sA : (𝟭_ 𝒞) ⟶ s[Al.1.2].Ty,
      sA ∈ I.ofType s.nilCObj Al.1.2 Al.1.1 ∧
      sc ≫ s[Al.1.2].tp = sA

theorem Wf.toUnstructured {I : Interpretation χ s} {E : Axioms χ} (h : I.Wf slen E) :
    I.toUnstructured.Wf slen E :=
  ⟨h.ax⟩

theorem Wf.ofUnstructured {I : Interpretation χ s} {E : Axioms χ}
    (h : I.toUnstructured.Wf slen E) :
    I.Wf slen E :=
  ⟨h.ax⟩

end

abbrev WfCtxIH (Γ : Ctx χ) : Prop :=
  UnstructuredUniverse.Interpretation.WfCtxIH I.toUnstructured Γ

abbrev WfTpIH (Γ : Ctx χ) (l : Nat) (A : Expr χ) : Prop :=
  UnstructuredUniverse.Interpretation.WfTpIH I.toUnstructured Γ l A

abbrev EqTpIH (Γ : Ctx χ) (l : Nat) (A B : Expr χ) : Prop :=
  UnstructuredUniverse.Interpretation.EqTpIH I.toUnstructured Γ l A B

abbrev WfTmIH (Γ : Ctx χ) (l : Nat) (A t : Expr χ) : Prop :=
  UnstructuredUniverse.Interpretation.WfTmIH I.toUnstructured Γ l A t

abbrev EqTmIH (Γ : Ctx χ) (l : Nat) (A t u : Expr χ) : Prop :=
  UnstructuredUniverse.Interpretation.EqTmIH I.toUnstructured Γ l A t u

section

variable {I} {E : Axioms χ} {slen : univMax ≤ s.length} [Iwf : Fact (I.Wf slen E)]
include Iwf

theorem ofType_ofTerm_sound :
    (∀ {Γ}, WfCtx E Γ → I.WfCtxIH Γ) ∧
    (∀ {Γ l A}, (Awf : E ∣ Γ ⊢[l] A) → I.WfTpIH Γ l A) ∧
    (∀ {Γ l A B}, (Aeq : E ∣ Γ ⊢[l] A ≡ B) → I.EqTpIH Γ l A B) ∧
    (∀ {Γ l A t}, (twf : E ∣ Γ ⊢[l] t : A) → I.WfTmIH Γ l A t) ∧
    (∀ {Γ l A t u}, (teq : E ∣ Γ ⊢[l] t ≡ u : A) → I.EqTmIH Γ l A t u) := by
  have : Fact (I.toUnstructured.Wf slen E) := ⟨Iwf.out.toUnstructured⟩
  exact UnstructuredUniverse.Interpretation.ofType_ofTerm_sound (I := I.toUnstructured)

/-! ## Interpretation API -/

variable {Γ : Ctx χ} {A B t u : Expr χ} {l : Nat}

/-- Given `Γ` s.t. `WfCtx E Γ`, return `⟦Γ⟧`. -/
def interpCtx (H : WfCtx E Γ) : s.CObj :=
  (I.ofCtx Γ).get <| Part.dom_iff_mem.mpr (I.ofType_ofTerm_sound.1 H)

@[simp]
theorem interpCtx_mem (H : WfCtx E Γ) : I.interpCtx H ∈ I.ofCtx Γ :=
  Part.get_mem ..

/-- Given `Γ, l, A` s.t. `E ∣ Γ ⊢[l] A`, return `⟦A⟧_⟦Γ⟧`. -/
def interpTy (H : E ∣ Γ ⊢[l] A) :
    (I.interpCtx H.wf_ctx |>.1) ⟶ (s[l]'(H.lt_slen (s := s.toUnstructured) slen)).Ty :=
  (I.ofType _ l A (H.lt_slen (s := s.toUnstructured) slen)).get <| by
    have ⟨_, h1, _, h2⟩ := I.ofType_ofTerm_sound.2.1 H
    cases Part.mem_unique (I.interpCtx_mem H.wf_ctx) h1
    apply Part.dom_iff_mem.mpr h2

@[simp]
theorem interpTy_mem (H : E ∣ Γ ⊢[l] A) : I.interpTy H ∈ I.ofType _ l A :=
  Part.get_mem ..

theorem interpTy_eq (H : E ∣ Γ ⊢[l] A ≡ B) :
    I.interpTy H.wf_left = I.interpTy H.wf_right := by
  have ⟨_, h1, _, _, ⟨_, eq⟩, _, rfl⟩ := I.ofType_ofTerm_sound.2.2.1 H
  unfold interpTy
  cases Part.mem_unique (I.interpCtx_mem H.wf_ctx) h1
  exact eq

/-- Given `Γ, l, t, A` s.t. `E ∣ Γ ⊢[l] t : A`, return `⟦t⟧_⟦Γ⟧`. -/
def interpTm (H : E ∣ Γ ⊢[l] t : A) :
    (I.interpCtx H.wf_ctx |>.1) ⟶ (s[l]'(H.lt_slen (s := s.toUnstructured) slen)).Tm :=
  (I.ofTerm _ l t (H.lt_slen (s := s.toUnstructured) slen)).get <| by
    have ⟨_, h1, _, _, _, _, ⟨h2, rfl⟩, _⟩ := I.ofType_ofTerm_sound.2.2.2.1 H
    cases Part.mem_unique (I.interpCtx_mem H.wf_ctx) h1
    exact h2

@[simp]
theorem interpTm_mem (H : E ∣ Γ ⊢[l] t : A) : I.interpTm H ∈ I.ofTerm _ l t :=
  Part.get_mem ..

@[simp]
theorem interpTm_tp (H : E ∣ Γ ⊢[l] t : A) :
    I.interpTm H ≫ (s[l]'(H.lt_slen (s := s.toUnstructured) slen)).tp = I.interpTy H.wf_tp := by
  have ⟨_, h1, _, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, h2⟩ := I.ofType_ofTerm_sound.2.2.2.1 H
  cases Part.mem_unique (I.interpCtx_mem H.wf_ctx) h1
  exact h2

theorem interpTm_eq (H : E ∣ Γ ⊢[l] t ≡ u : A) :
    I.interpTm H.wf_left = I.interpTm H.wf_right := by
  have ⟨_, h1, _, _, _, _, ⟨_, h2⟩, ⟨_, rfl⟩, _⟩ := I.ofType_ofTerm_sound.2.2.2.2 H
  cases Part.mem_unique (I.interpCtx_mem H.wf_ctx) h1
  exact h2

end

end

end Interpretation

end StructuredUniverse

end Model

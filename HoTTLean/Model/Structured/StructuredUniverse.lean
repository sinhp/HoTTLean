import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.Tactic.DepRewrite
import HoTTLean.ForMathlib
import HoTTLean.ForMathlib.Tactic.CategoryTheory.FunctorMap
import HoTTLean.ForMathlib.CategoryTheory.RepPullbackCone
import HoTTLean.ForMathlib.CategoryTheory.WeakPullback
import HoTTLean.ForMathlib.CategoryTheory.Polynomial
import HoTTLean.Model.Unstructured.UnstructuredUniverse

/-!
# Structured universes in a π-clan

This file defines `Model.StructuredUniverse R`, an unstructured universe whose display map
`tp : Tm ⟶ Ty` belongs to a morphism property `R` (typically a `PiClan`), together with
its associated univariate polynomial endofunctor `Ptp`, polynomial composition `compDom`/`compP`,
and structured encodings of `PolymorphicPi`, `PolymorphicSigma`, `IdIntro`, and `Id`,
each equipped with bidirectional equivalences (`toUnstructured` / `ofUnstructured`) with the
corresponding `UnstructuredUniverse` structures.
-/

universe v u

noncomputable section

open CategoryTheory Limits Opposite

namespace Model

open Model.UnstructuredUniverse

/-- A structured universe in a clan `(Ctx, R)`: an unstructured universe whose display map
`tp : Tm ⟶ Ty` belongs to `R`. -/
structure StructuredUniverse {Ctx : Type u} [Category.{v} Ctx] (R : MorphismProperty Ctx)
    extends UnstructuredUniverse Ctx where
  morphismProperty : R tp

namespace StructuredUniverse

section

variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx} (M : StructuredUniverse R)
  [R.IsStableUnderBaseChange]

lemma disp_mem {Γ : Ctx} (A : Γ ⟶ M.Ty) : R (M.disp A) :=
  R.of_isPullback (M.disp_pullback A) M.morphismProperty

variable [R.HasPullbacks]

instance {Γ : Ctx} (A : Γ ⟶ M.Ty) : HasPullback A M.tp :=
  have := MorphismProperty.HasPullbacks.hasPullback A M.morphismProperty
  hasPullback_symmetry _ _

@[simps! hom inv]
def pullbackIsoExt {Γ : Ctx} (A : Γ ⟶ M.Ty) :
    pullback A M.tp ≅ M.ext A :=
  IsPullback.isoPullback (M.disp_pullback A).flip |>.symm

/-! ## Pullback of representable natural transformation -/

/-- Pull a structured universe back along a type. -/
protected def pullback {Γ : Ctx} (A : Γ ⟶ M.Ty) : StructuredUniverse R where
  __ := UnstructuredUniverse.pullback M.toUnstructuredUniverse A
  morphismProperty := M.disp_mem A

/--
Given the pullback square on the right,
with a structured universe structure on `tp : Tm ⟶ Ty`,
construct a structured universe structure on `π : E ⟶ U` by pullback pasting.
```
  Γ.A -.-.- var -.-,-> E ------ toTm ------> Tm
   |                   |                      |
 M.disp                π                     tp
   |                   |                      |
   V                   V                      V
  Γ ------- A -------> U ------ toTy ------> Ty
```
-/
def ofIsPullback {U E : Ctx} {π : E ⟶ U}
    {toTy : U ⟶ M.Ty} {toTm : E ⟶ M.Tm}
    (pb : IsPullback toTm π M.tp toTy) :
    StructuredUniverse R where
  __ := UnstructuredUniverse.ofIsPullback M.toUnstructuredUniverse pb
  morphismProperty := R.of_isPullback pb M.morphismProperty

/-! ## Polynomial functor on `tp`

Specializations of results from `UvPoly` to structured universes. -/

/-- The univariate polynomial signature associated to `M.tp`. -/
@[simps]
def uvPolyTp : UvPoly R M.Tm M.Ty := ⟨M.tp, M.morphismProperty⟩

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] in
lemma disp_pullback_uvPolyTp {Γ : Ctx} (A : Γ ⟶ M.Ty) :
    IsPullback (M.disp A) (M.var A) A M.uvPolyTp.p :=
  (M.disp_pullback A).flip

instance : HasPullbacksAlong M.tp :=
  MorphismProperty.hasPullbacksAlong_of_hasPullbacks M.morphismProperty

instance [R.HasPushforwards R] : R.HasPushforwardsAlong M.tp :=
  MorphismProperty.HasPushforwards.hasPushforwardsAlong M.tp M.morphismProperty

instance [R.IsStableUnderPushforwards R] : R.IsStableUnderPushforwardsAlong M.tp :=
  MorphismProperty.IsStableUnderPushforwards.of_isPushforward M.tp M.morphismProperty

variable [ChosenTerminal Ctx] [R.HasObjects] [R.IsMultiplicative]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R]

/-- The univariate polynomial endofunctor associated to `M.tp`. -/
abbrev Ptp : Ctx ⥤ Ctx := M.uvPolyTp.functor

namespace PtpEquiv

variable {Γ : Ctx} {X : Ctx}

/--
A map `(AB : Γ ⟶ M.Ptp.obj X)` is equivalent to a pair of maps
`A : Γ ⟶ M.Ty` and `B : M.ext (fst M AB) ⟶ X`.
`PtpEquiv.fst` extracts `A`.
-/
def fst (AB : Γ ⟶ M.Ptp.obj X) : Γ ⟶ M.Ty :=
  UvPoly.Equiv.fst AB

/--
A map `(AB : Γ ⟶ M.Ptp.obj X)` is equivalent to a pair of maps
`A : Γ ⟶ M.Ty` and `B : M.ext (fst M AB) ⟶ X`.
`PtpEquiv.snd` extracts `B`.
-/
def snd (AB : Γ ⟶ M.Ptp.obj X) (A := fst M AB) (eq : fst M AB = A := by rfl) : M.ext A ⟶ X :=
  UvPoly.Equiv.snd' AB (by rw [← fst, eq]; exact M.disp_pullback_uvPolyTp A)

/--
A map `(AB : Γ ⟶ M.Ptp.obj X)` is equivalent to a pair of maps
`A : Γ ⟶ M.Ty` and `B : M.ext (fst M AB) ⟶ X`.
`PtpEquiv.mk` constructs such a map `AB` from `A` and `B`.
-/
def mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) : Γ ⟶ M.Ptp.obj X :=
  UvPoly.Equiv.mk' A (M.disp_pullback_uvPolyTp A) B

@[simp]
lemma fst_mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    fst M (mk M A B) = A := by
  simp [fst, mk]

@[simp]
lemma snd_mk (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    snd M (mk M A B) _ (fst_mk ..) = B := by
  dsimp only [snd, mk]
  rw! [UvPoly.Equiv.snd'_mk' (P := M.uvPolyTp)]
  rfl

section
variable {Δ : Ctx} {σ : Δ ⟶ Γ} {AB : Γ ⟶ M.Ptp.obj X}

theorem fst_comp_left (σ : Δ ⟶ Γ) : fst M (σ ≫ AB) = σ ≫ fst M AB :=
  UvPoly.Equiv.fst_comp_left ..

@[simp]
theorem fst_comp_right {Y} (σ : X ⟶ Y) : fst M (AB ≫ M.Ptp.map σ) = fst M AB :=
  UvPoly.Equiv.fst_comp_right ..

theorem snd_comp_right {Y} (σ : X ⟶ Y) {A} (eq : fst M AB = A) :
    snd M (AB ≫ M.Ptp.map σ) _ (by simpa using eq) = snd M AB _ eq ≫ σ := by
  simp only [snd]
  rw [UvPoly.Equiv.snd'_comp_right (P := M.uvPolyTp)]

theorem snd_comp_left {A} (eqA : fst M AB = A) {σA} (eqσ : σ ≫ A = σA) :
    snd M (σ ≫ AB) σA (by simp [fst_comp_left, eqA, eqσ]) =
    M.substWk σ _ _ eqσ ≫ snd M AB _ eqA := by
  have H1 : IsPullback (M.disp A) (M.var A) (UvPoly.Equiv.fst AB) M.uvPolyTp.p := by
    rw [← fst, eqA]; exact M.disp_pullback_uvPolyTp A
  have H2 : IsPullback (M.disp σA) (M.var σA)
      (σ ≫ UvPoly.Equiv.fst AB) M.uvPolyTp.p := by
    rw [← fst, eqA, eqσ]; exact M.disp_pullback_uvPolyTp σA
  dsimp only [snd]
  rw [UvPoly.Equiv.snd'_comp_left AB H1 σ H2]
  congr 1
  apply H1.hom_ext <;> simp [substWk]

theorem mk_comp_left {Δ Γ : Ctx} (M : StructuredUniverse R) (σ : Δ ⟶ Γ)
    {X : Ctx} (A : Γ ⟶ M.Ty) (σA) (eq : σ ≫ A = σA) (B : M.ext A ⟶ X) :
    σ ≫ PtpEquiv.mk M A B = PtpEquiv.mk M σA (M.substWk σ A _ eq ≫ B) := by
  dsimp only [PtpEquiv.mk]
  rw [UvPoly.Equiv.mk'_comp_left (P := M.uvPolyTp) A (M.disp_pullback_uvPolyTp A) B
    σ σA eq (M.disp_pullback_uvPolyTp σA)]
  congr 2
  apply (M.disp_pullback A).hom_ext <;> simp [substWk]

theorem mk_comp_right {Γ : Ctx} (M : StructuredUniverse R)
    {X Y : Ctx} (σ : X ⟶ Y) (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    PtpEquiv.mk M A B ≫ M.Ptp.map σ = PtpEquiv.mk M A (B ≫ σ) :=
  UvPoly.Equiv.mk'_comp_right ..

theorem ext {AB AB' : Γ ⟶ M.Ptp.obj X} (A := fst M AB) (eq : fst M AB = A := by rfl)
    (h1 : fst M AB = fst M AB') (h2 : snd M AB A eq = snd M AB' A (h1 ▸ eq)) :
    AB = AB' :=
  UvPoly.Equiv.ext' (by rw [← fst, eq]; exact M.disp_pullback_uvPolyTp A) h1 h2

theorem eta (AB : Γ ⟶ M.Ptp.obj X) : mk M (fst M AB) (snd M AB) = AB :=
  .symm <| ext _ _ rfl (by simp) (by simp)

end

end PtpEquiv

@[reassoc]
theorem PtpEquiv.mk_map {Γ : Ctx} {X Y : Ctx}
    (A : Γ ⟶ M.Ty) (x : M.ext A ⟶ X) (α : X ⟶ Y) :
    mk M A x ≫ M.Ptp.map α = mk M A (x ≫ α) := by
  simp [mk, UvPoly.Equiv.mk'_comp_right]

/-! ## Polynomial composition `M.tp ▸ N.tp` -/

abbrev compDom (M N : StructuredUniverse R) : Ctx := M.uvPolyTp.compDom N.uvPolyTp

abbrev compP (M N : StructuredUniverse R) : M.compDom N ⟶ M.uvPolyTp @ N.Ty :=
  (M.uvPolyTp.comp N.uvPolyTp).p

namespace compDomEquiv
open UvPoly

variable {M N : StructuredUniverse R} {Γ Δ : Ctx} (σ : Δ ⟶ Γ)

/-- Universal property of `compDom`, decomposition (part 1):
the first component `(a : A)` in `(a : A) × (b : B a)`. -/
abbrev fst (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp) : Γ ⟶ M.Tm :=
  UvPoly.compDomEquiv.fst ab

/-- Computation of `comp` (part 1):
the first projection `α ≫ tp` agrees with `PtpEquiv.fst`. -/
theorem fst_tp (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp) :
    fst ab ≫ M.tp = PtpEquiv.fst M (ab ≫ M.compP N) :=
  UvPoly.compDomEquiv.fst_comp_p ..

@[reassoc]
theorem fst_comp (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp) (σ : Δ ⟶ Γ) :
    fst (σ ≫ ab) = σ ≫ fst ab :=
  UvPoly.compDomEquiv.fst_comp ..

/-- Universal property of `compDom`, decomposition (part 2):
the dependent family `B : A ⟶ Type` in `(a : A) × (b : B a)`. -/
def dependent (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp)
    (A := fst ab ≫ M.tp) (eq : fst ab ≫ M.tp = A := by rfl) :
    M.ext A ⟶ N.Ty :=
  UvPoly.compDomEquiv.dependent ab (M.disp A) (M.var A)
    (by rw [uvPolyTp_p M, eq]; exact (M.disp_pullback A).flip)

lemma dependent_eq (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp)
    (A := fst ab ≫ M.tp) (eq : fst ab ≫ M.tp = A := by rfl) :
    dependent ab A eq = PtpEquiv.snd M (ab ≫ M.compP N) A (by simp [← eq, fst_tp]) := by
  simp only [dependent, UvPoly.compDomEquiv.dependent, PtpEquiv.snd]

theorem comp_dependent (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp)
    {A} (eq1 : fst ab ≫ M.tp = A)
    {σA} (eq2 : σ ≫ A = σA) :
    M.substWk σ _ _ eq2 ≫ dependent ab A eq1 =
    dependent (σ ≫ ab) σA (by simp [fst_comp, eq1, eq2]) := by
  dsimp [dependent]
  rw [UvPoly.compDomEquiv.dependent_comp σ ab (M.disp A) (M.var A)
    (by rw [uvPolyTp_p M, eq1]; exact (M.disp_pullback A).flip)]
  congr 1
  simp [substWk, substCons]
  apply (M.disp_pullback A).hom_ext <;> simp

/-- Universal property of `compDom`, decomposition (part 3):
the second component `(b : B a)` in `(a : A) × (b : B a)`. -/
abbrev snd (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp) : Γ ⟶ N.Tm :=
  UvPoly.compDomEquiv.snd ab

@[reassoc]
theorem snd_comp (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp) (σ : Δ ⟶ Γ) :
    snd (σ ≫ ab) = σ ≫ snd ab :=
  UvPoly.compDomEquiv.snd_comp ..

/-- Universal property of `compDom`, decomposition (part 4):
typing of the second component `b : B a`. -/
theorem snd_tp (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp)
    {A} (eq : fst ab ≫ M.tp = A := by rfl) :
    snd ab ≫ N.tp = M.sec _ (fst ab) eq ≫ dependent ab A eq := by
  rw [← uvPolyTp_p N, UvPoly.compDomEquiv.snd_comp_p ab (M.disp A) (M.var A)
    (by rw [uvPolyTp_p M, eq]; exact (M.disp_pullback A).flip)]
  congr 1
  apply (disp_pullback ..).hom_ext <;> simp

/-- Universal property of `compDom`, constructing a map into `compDom`. -/
def mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty) (β : Γ ⟶ N.Tm)
    (h : β ≫ N.tp = M.sec _ α eq ≫ B) : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp :=
  UvPoly.compDomEquiv.mk A α (by rw [uvPolyTp_p]; exact eq) (M.disp A) (M.var A)
    (M.disp_pullback_uvPolyTp A) B β (by
      rw [uvPolyTp_p N]
      convert h
      apply (disp_pullback ..).hom_ext <;> simp)

@[simp]
theorem fst_mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A := by rfl) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (h : β ≫ N.tp = M.sec _ α eq ≫ B) : fst (mk α eq B β h) = α := by
  simp [mk, fst]

@[simp]
theorem dependent_mk (α : Γ ⟶ M.Tm) {A A'} (eq : α ≫ M.tp = A) (hA' : A' = A)
    (B : M.ext A ⟶ N.Ty) (β : Γ ⟶ N.Tm)
    (h : β ≫ N.tp = M.sec _ α eq ≫ B) :
    dependent (mk α eq B β h) A' (by simp [hA', fst_mk, eq]) = eqToHom (by rw [hA']) ≫ B := by
  subst hA'
  dsimp only [mk, dependent]
  rw [UvPoly.compDomEquiv.dependent_mk]
  simp

@[simp]
theorem snd_mk (α : Γ ⟶ M.Tm) {A} (eq : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty) (β : Γ ⟶ N.Tm)
    (h : β ≫ N.tp = M.sec _ α eq ≫ B) : snd (mk α eq B β h) = β := by
  simp [mk, snd]

theorem ext {ab₁ ab₂ : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp}
    {A} (eq : fst ab₁ ≫ M.tp = A)
    (h1 : fst ab₁ = fst ab₂)
    (h2 : dependent ab₁ A eq = dependent ab₂ A (h1 ▸ eq))
    (h3 : snd ab₁ = snd ab₂) : ab₁ = ab₂ := by
  apply UvPoly.compDomEquiv.ext ab₁ ab₂ h1 h3 (M.disp A) (M.var A)
    (by rw [uvPolyTp_p M, eq]; exact (M.disp_pullback A).flip)
  dsimp only [dependent] at h2
  convert h2

theorem comp_mk (α : Γ ⟶ M.Tm) {A} (e1 : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (e2 : β ≫ N.tp = M.sec A α e1 ≫ B) (σ : Δ ⟶ Γ) {σA} (e3 : σ ≫ A = σA) :
    σ ≫ mk α e1 B β e2 =
    mk (σ ≫ α) (by simp [e1, e3])
      (M.substWk σ A _ e3 ≫ B) (σ ≫ β)
      (by simp [e2]; rw [← Category.assoc, comp_sec]; simp; congr!) := by
  dsimp only [mk]
  rw [UvPoly.compDomEquiv.comp_mk (P := M.uvPolyTp) (P' := N.uvPolyTp) σ A α
    (by rw [uvPolyTp_p]; exact e1) (M.disp _) (M.var _) (M.disp_pullback_uvPolyTp _)
    (M.disp _) (M.var _) (M.disp_pullback_uvPolyTp _)]
  subst e1 e3
  congr 2
  apply (disp_pullback ..).hom_ext <;> simp [substWk_disp]

@[reassoc]
lemma mk_comp (α : Γ ⟶ M.Tm) {A} (e1 : α ≫ M.tp = A) (B : M.ext A ⟶ N.Ty)
    (β : Γ ⟶ N.Tm) (e2 : β ≫ N.tp = M.sec A α e1 ≫ B) :
    mk α e1 B β e2 ≫ M.compP N = PtpEquiv.mk M A B := by
  dsimp only [mk, compP, PtpEquiv.mk]
  rw [UvPoly.compDomEquiv.mk_comp (P := M.uvPolyTp) (P' := N.uvPolyTp)]

theorem eta (ab : Γ ⟶ M.uvPolyTp.compDom N.uvPolyTp)
    {A} (eq : fst ab ≫ M.tp = A) :
    mk (fst ab) eq (dependent ab A eq) (snd ab) (snd_tp ab eq) = ab := by
  symm; apply ext (eq := eq) <;> simp

end compDomEquiv

end

variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx}
  [R.HasPullbacks] [R.IsStableUnderBaseChange]
  [ChosenTerminal Ctx] [R.HasObjects] [R.IsMultiplicative]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R]

/-! ## Pi types -/

/-- The structure on three universes that for
`A : Γ ⟶ U0.Ty` and `B : Γ.A ⟶ U1.Ty` constructs a Π-type `Π_A B : Γ ⟶ U2.Ty`. -/
structure PolymorphicPi (U0 U1 U2 : StructuredUniverse R) where
  Pi : U0.Ptp.obj U1.Ty ⟶ U2.Ty
  lam : U0.Ptp.obj U1.Tm ⟶ U2.Tm
  Pi_pullback : IsPullback lam (U0.Ptp.map U1.tp) U2.tp Pi

set_option linter.dupNamespace false in
/-- A universe `U` has Π-type structure. This is the data of a pullback square
```
       lam
Ptp Tm ------> Tm
  |             |
Ptp tp          |tp
  |             |
  V             V
Ptp Ty ------> Ty
        Pi
``` -/
protected abbrev Pi (U : StructuredUniverse R) := PolymorphicPi U U U

namespace PolymorphicPi

variable {U0 U1 U2 : StructuredUniverse R}

section
variable (P : PolymorphicPi U0 U1 U2) {Γ : Ctx}

/--
```
Γ ⊢₀ A  Γ.A ⊢₁ B
-----------------
Γ ⊢₂ ΠA. B
``` -/
def mkPi {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty) : Γ ⟶ U2.Ty :=
  PtpEquiv.mk U0 A B ≫ P.Pi

theorem comp_mkPi {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (σA) (eq : σ ≫ A = σA)
    (B : U0.ext A ⟶ U1.Ty) :
    σ ≫ P.mkPi A B = P.mkPi σA (U0.substWk σ A _ eq ≫ B) := by
  simp [mkPi, ← Category.assoc, PtpEquiv.mk_comp_left (eq := eq)]

/--
```
Γ ⊢₀ A  Γ.A ⊢₁ t : B
-------------------------
Γ ⊢₂ λA. t : ΠA. B
``` -/
def mkLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (t : U0.ext A ⟶ U1.Tm) : Γ ⟶ U2.Tm :=
  PtpEquiv.mk U0 A t ≫ P.lam

@[simp]
theorem mkLam_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : U0.ext A ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B) :
    P.mkLam A t ≫ U2.tp = P.mkPi A B := by
  simp [mkLam, mkPi, P.Pi_pullback.w, PtpEquiv.mk_map_assoc, t_tp]

theorem comp_mkLam {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (σA) (eq : σ ≫ A = σA) (t : U0.ext A ⟶ U1.Tm) :
    σ ≫ P.mkLam A t = P.mkLam σA (U0.substWk σ A _ eq ≫ t) := by
  simp [mkLam, ← Category.assoc, PtpEquiv.mk_comp_left (eq := eq)]

/--
```
Γ ⊢₀ A  Γ ⊢₂ f : ΠA. B
-----------------------------
Γ.A ⊢₁ unlam f : B
``` -/
def unLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    U0.ext A ⟶ U1.Tm := by
  let total : Γ ⟶ U0.Ptp.obj U1.Tm :=
    P.Pi_pullback.lift f (PtpEquiv.mk U0 A B) (by rw [← mkPi.eq_def]; exact f_tp)
  refine PtpEquiv.snd U0 total _ ?_
  have eq : total ≫ U0.Ptp.map U1.tp = PtpEquiv.mk U0 A B :=
    P.Pi_pullback.lift_snd ..
  apply_fun PtpEquiv.fst U0 at eq
  rw [PtpEquiv.fst_comp_right] at eq
  simpa using eq

@[simp]
theorem unLam_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.unLam A B f f_tp ≫ U1.tp = B := by
  rw [unLam, ← PtpEquiv.snd_comp_right]
  convert PtpEquiv.snd_mk U0 A B using 2
  apply P.Pi_pullback.lift_snd

theorem comp_unLam {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (σA) (eq : σ ≫ A = σA) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    U0.substWk σ A _ eq ≫ P.unLam A B f f_tp =
      P.unLam σA (U0.substWk σ A _ eq ≫ B)
        (σ ≫ f) (by simp [eq, f_tp, comp_mkPi]) := by
  simp only [unLam]
  rw [← PtpEquiv.snd_comp_left]
  dsimp only [PtpEquiv.snd]; congr 1
  apply P.Pi_pullback.hom_ext
  · simp
  · simp only [Category.assoc, P.Pi_pullback.lift_snd]
    rw [PtpEquiv.mk_comp_left]

/--
```
Γ ⊢₂ f : ΠA. B  Γ ⊢₀ a : A
---------------------------------
Γ ⊢₁ f a : B[id.a]
``` -/
def mkApp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) : Γ ⟶ U1.Tm :=
  U0.sec A a a_tp ≫ P.unLam A B f f_tp

@[simp]
theorem mkApp_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    P.mkApp A B f f_tp a a_tp ≫ U1.tp = U0.sec A a a_tp ≫ B := by
  simp [mkApp]

theorem comp_mkApp {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (σA) (eq : σ ≫ A = σA) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B)
    (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    σ ≫ P.mkApp A B f f_tp a a_tp =
      P.mkApp σA (U0.substWk σ A _ eq ≫ B)
        (σ ≫ f) (by simp [f_tp, comp_mkPi (eq := eq)])
        (σ ≫ a) (by simp [a_tp, eq]) := by
  unfold mkApp
  rw [← Category.assoc, comp_sec (eq := eq), Category.assoc, comp_unLam (eq := eq)]

@[simp]
theorem mkLam_unLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.mkLam A (P.unLam A B f f_tp) = f := by
  let total : Γ ⟶ U0.Ptp.obj U1.Tm :=
    P.Pi_pullback.lift f (PtpEquiv.mk U0 A B) (by rw [← mkPi.eq_def]; exact f_tp)
  simp only [mkLam, unLam]
  have : PtpEquiv.fst U0 total = A := by
    rw [← PtpEquiv.fst_comp_right U0 U1.tp, P.Pi_pullback.lift_snd]
    apply PtpEquiv.fst_mk
  slice_lhs 1 1 => equals total =>
    apply PtpEquiv.ext _ (A := A) (by simp) (by simp [this]) (by simp [total])
  apply P.Pi_pullback.lift_fst

@[simp]
theorem unLam_mkLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : U0.ext A ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B)
    (lam_tp : P.mkLam A t ≫ U2.tp = P.mkPi A B) :
    P.unLam A B (P.mkLam A t) lam_tp = t := by
  have htot :
      P.Pi_pullback.lift (P.mkLam A t) (PtpEquiv.mk U0 A B) (by rw [← mkPi.eq_def]; exact lam_tp) =
      PtpEquiv.mk U0 A t := by
    apply P.Pi_pullback.hom_ext
    · simp [mkLam]
    · simp only [IsPullback.lift_snd, mkLam]
      rw [PtpEquiv.mk_map, t_tp]
  dsimp only [unLam]
  rw! [htot]
  exact PtpEquiv.snd_mk U0 A t

/--
```
Γ ⊢₂ f : ΠA. B
--------------------------------------
Γ ⊢₂ λA. f[↑] v₀ : ΠA. B
``` -/
def etaExpand {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    Γ ⟶ U2.Tm :=
  P.mkLam A <|
    P.mkApp
      (U0.disp A ≫ A) (U0.substWk .. ≫ B) (U0.disp A ≫ f)
        (by simp [f_tp, comp_mkPi])
      (U0.var A) (U0.var_tp A)

theorem etaExpand_eq {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (f : Γ ⟶ U2.Tm) (f_tp : f ≫ U2.tp = P.mkPi A B) :
    P.etaExpand A B f f_tp = f := by
  simp [etaExpand]
  convert P.mkLam_unLam A B f f_tp using 2
  simp [mkApp]; rw [← comp_unLam (f_tp := f_tp), ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (P.unLam ..)]
  congr 2
  apply (U0.disp_pullback A).hom_ext <;> simp

/--
```
Γ ⊢₀ A  Γ.A ⊢₁ t : B  Γ ⊢₀ a : A
--------------------------------
Γ.A ⊢₁ (λA. t) a ≡ t[a] : B[a]
``` -/
@[simp]
theorem mkApp_mkLam {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : U0.ext A ⟶ U1.Tm) (t_tp : t ≫ U1.tp = B)
    (lam_tp : P.mkLam A t ≫ U2.tp = P.mkPi A B)
    (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A) :
    P.mkApp A B (P.mkLam A t) lam_tp a a_tp = U0.sec A a a_tp ≫ t := by
  rwa [mkApp, unLam_mkLam]

/-- Convert a structured `PolymorphicPi` into an unstructured `UnstructuredUniverse.PolymorphicPi`.
-/
def toUnstructured :
    UnstructuredUniverse.PolymorphicPi U0.toUnstructuredUniverse
      U1.toUnstructuredUniverse U2.toUnstructuredUniverse where
  Pi := P.mkPi _
  Pi_comp _ _ _ _ _ := (P.comp_mkPi ..).symm
  lam _ b _ := P.mkLam _ b
  lam_comp σ A σA eq _ b _ := (P.comp_mkLam σ A σA eq b).symm
  lam_tp B b b_tp := P.mkLam_tp _ B b b_tp
  unLam := P.unLam _
  unLam_tp B f f_tp := P.unLam_tp _ B f f_tp
  unLam_lam B b b_tp := P.unLam_mkLam _ B b b_tp _
  lam_unLam B := P.mkLam_unLam _ B

end

namespace ofUnstructured

variable {U0 U1 U2 : StructuredUniverse R}
  (P : UnstructuredUniverse.PolymorphicPi U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse)

def PiApp {Γ : Ctx} : (Γ ⟶ U0.Ptp.obj U1.Ty) ⟶ (Γ ⟶ U2.Ty) :=
  TypeCat.ofHom fun AB => P.Pi (PtpEquiv.snd U0 AB)

private lemma PiApp_apply {Γ : Ctx} (AB : Γ ⟶ U0.Ptp.obj U1.Ty) :
    PiApp P AB = P.Pi (PtpEquiv.snd U0 AB) := rfl

lemma Pi_naturality {Δ Γ} (σ : Δ ⟶ Γ) (AB : Γ ⟶ U0.Ptp.obj U1.Ty) :
    PiApp P (σ ≫ AB) = σ ≫ PiApp P AB := by
  dsimp only [PiApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw! [PtpEquiv.fst_comp_left]
  rw! [PtpEquiv.snd_comp_left (eqA := rfl) (eqσ := rfl)]
  rw [← P.Pi_comp]

def Pi : U0.Ptp.obj U1.Ty ⟶ U2.Ty :=
  ofYoneda (PiApp P) (Pi_naturality P)

def lamApp {Γ : Ctx} : (Γ ⟶ U0.Ptp.obj U1.Tm) ⟶ (Γ ⟶ U2.Tm) :=
  TypeCat.ofHom fun b => P.lam _ (PtpEquiv.snd U0 b) rfl

lemma lam_naturality {Δ Γ} (σ : Δ ⟶ Γ) (ab : Γ ⟶ U0.Ptp.obj U1.Tm) :
    lamApp P (σ ≫ ab) = σ ≫ lamApp P ab := by
  dsimp only [lamApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw! [PtpEquiv.fst_comp_left]
  rw! [PtpEquiv.snd_comp_left (eqA := rfl) (eqσ := rfl)]
  simp only [Category.assoc]
  rw [← P.lam_comp σ (σA := σ ≫ PtpEquiv.fst U0 ab) rfl]

def lam : U0.Ptp.obj U1.Tm ⟶ U2.Tm :=
  ofYoneda (lamApp P) (lam_naturality P)

lemma lamApp_tp {Γ : Ctx} (b : Γ ⟶ U0.Ptp.obj U1.Tm) :
    lamApp P b ≫ U2.tp = PiApp P (b ≫ U0.Ptp.map U1.tp) := by
  dsimp only [lamApp, PiApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [P.lam_tp]
  rw! [PtpEquiv.fst_comp_right]
  rw! [PtpEquiv.snd_comp_right (eq := rfl)]
  rfl

def lift {Γ : Ctx} (f : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (f_tp : f ≫ U2.tp = PiApp P AB) : Γ ⟶ U0.Ptp.obj U1.Tm :=
  PtpEquiv.mk _ (PtpEquiv.fst _ AB)
    (P.unLam (PtpEquiv.snd _ AB) f (by rw [← PiApp_apply]; exact f_tp))

lemma lamApp_lift {Γ : Ctx} (f : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (f_tp : f ≫ U2.tp = PiApp P AB) :
    lamApp P (lift P f AB f_tp) = f := by
  simp only [lamApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, lift]
  rw! (castMode := .all) [PtpEquiv.fst_mk, PtpEquiv.snd_mk, P.unLam_tp, P.lam_unLam]
  rfl

lemma lift_Ptp_map_tp {Γ : Ctx} (f : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (f_tp : f ≫ U2.tp = PiApp P AB) :
    ofUnstructured.lift P f AB f_tp ≫ U0.Ptp.map U1.tp = AB := by
  dsimp [lift]
  rw [PtpEquiv.mk_comp_right, P.unLam_tp, PtpEquiv.eta]

lemma lift_uniq {Γ : Ctx} (f : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (f_tp : f ≫ U2.tp = PiApp P AB) (m : Γ ⟶ U0.Ptp.obj U1.Tm)
    (hl : lamApp P m = f) (hr : m ≫ U0.Ptp.map U1.tp = AB) :
    m = lift P f AB f_tp := by
  fapply PtpEquiv.ext _
  · calc PtpEquiv.fst _ m
      _ = PtpEquiv.fst _ (m ≫ U0.Ptp.map U1.tp) := by rw [PtpEquiv.fst_comp_right]
      _ = _ := by simp [hr, lift]
  · subst hl hr
    dsimp only [lift, lamApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    rw! [PtpEquiv.fst_comp_right, PtpEquiv.snd_mk, PtpEquiv.snd_comp_right]
    exact (P.unLam_lam _ _ _).symm

end ofUnstructured

/-- Construct a structured `PolymorphicPi` from an unstructured
`UnstructuredUniverse.PolymorphicPi`. -/
def ofUnstructured (P : UnstructuredUniverse.PolymorphicPi U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse) : PolymorphicPi U0 U1 U2 where
  Pi := ofUnstructured.Pi P
  lam := ofUnstructured.lam P
  Pi_pullback := ofYoneda_isPullback _ _ _ _ _ _ (ofUnstructured.lamApp_tp P)
    (ofUnstructured.lift P)
    (ofUnstructured.lamApp_lift P)
    (ofUnstructured.lift_Ptp_map_tp P)
    (ofUnstructured.lift_uniq P)

end PolymorphicPi

/-! ## Sigma types -/

/-- The structure on three universes that for
`A : Γ ⟶ U0.Ty` and `B : Γ.A ⟶ U1.Ty` constructs a Σ-type `Σ_A B : Γ ⟶ U2.Ty`. -/
structure PolymorphicSigma (U0 U1 U2 : StructuredUniverse R) where
  Sig : U0.Ptp.obj U1.Ty ⟶ U2.Ty
  pair : U0.compDom U1 ⟶ U2.Tm
  Sig_pullback : IsPullback pair (U0.compP U1) U2.tp Sig

/-- A universe `U` has Σ-type structure. This is the data of a pullback square
```
        pair
compDom ------> Tm
  |             |
 compP          |tp
  |             |
  V             V
Ptp Ty ------> Ty
        Sig
``` -/
protected abbrev Sigma (U : StructuredUniverse R) := PolymorphicSigma U U U

namespace PolymorphicSigma

variable {U0 U1 U2 : StructuredUniverse R}

section
variable (S : PolymorphicSigma U0 U1 U2) {Γ : Ctx}

/--
```
Γ ⊢₀ A  Γ.A ⊢₁ B
-----------------
Γ ⊢₂ ΣA. B
``` -/
def mkSig {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty) :
    Γ ⟶ U2.Ty :=
  PtpEquiv.mk U0 A B ≫ S.Sig

theorem comp_mkSig {Δ Γ : Ctx} (σ : Δ ⟶ Γ) (A : Γ ⟶ U0.Ty)
    {σA} (eq : σ ≫ A = σA := by rfl) (B : U0.ext A ⟶ U1.Ty) :
    σ ≫ S.mkSig A B =
      S.mkSig σA (U0.substWk σ A _ eq ≫ B) := by
  simp [mkSig, ← Category.assoc, PtpEquiv.mk_comp_left (eq := eq)]

/--
```
Γ ⊢₀ t : A  Γ ⊢₁ u : B[t]
--------------------------
Γ ⊢₂ ⟨t, u⟩ : ΣA. B
``` -/
def mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    Γ ⟶ U2.Tm :=
  compDomEquiv.mk t t_tp B u u_tp ≫ S.pair

theorem comp_mkPair {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) {σA} (eq : σ ≫ A = σA := by rfl) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    σ ≫ S.mkPair A B t t_tp u u_tp =
      S.mkPair σA (U0.substWk σ A _ eq ≫ B)
        (σ ≫ t) (by simp [t_tp, eq])
        (σ ≫ u) (by simp [u_tp, comp_sec_assoc, eq]) := by
  simp only [← Category.assoc, mkPair]
  rw [compDomEquiv.comp_mk (e3 := eq)]

@[simp]
theorem mkPair_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkPair A B t t_tp u u_tp ≫ U2.tp = S.mkSig A B := by
  simp [mkPair, Category.assoc, S.Sig_pullback.w, mkSig, compDomEquiv.mk_comp_assoc]

def mkFst {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    Γ ⟶ U0.Tm :=
  compDomEquiv.fst (S.Sig_pullback.lift p (PtpEquiv.mk _ A B)
    (by rw [← mkSig.eq_def]; exact p_tp))

@[simp]
theorem mkFst_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkFst A B p p_tp ≫ U0.tp = A := by
  simp [mkFst, compDomEquiv.fst_tp]

@[simp]
theorem mkFst_mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkFst A B (S.mkPair A B t t_tp u u_tp) (by simp) = t := by
  simp only [mkFst, mkPair]
  convert compDomEquiv.fst_mk t t_tp B u u_tp using 2
  apply S.Sig_pullback.hom_ext <;> simp [compDomEquiv.mk_comp]

theorem comp_mkFst {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    σ ≫ S.mkFst A B p p_tp =
      S.mkFst (σ ≫ A) (U0.substWk σ A ≫ B) (σ ≫ p)
        (by simp [p_tp, comp_mkSig]) := by
  simp only [mkFst]
  rw [← compDomEquiv.fst_comp]; congr 1
  apply S.Sig_pullback.hom_ext
  · simp
  · simp only [Category.assoc, S.Sig_pullback.lift_snd]
    rw [PtpEquiv.mk_comp_left]

def mkSnd {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    Γ ⟶ U1.Tm :=
  compDomEquiv.snd (S.Sig_pullback.lift p (PtpEquiv.mk _ A B)
    (by rw [← mkSig.eq_def]; exact p_tp))

@[simp]
theorem mkSnd_mkPair {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (t : Γ ⟶ U0.Tm) (t_tp : t ≫ U0.tp = A)
    (u : Γ ⟶ U1.Tm) (u_tp : u ≫ U1.tp = U0.sec A t t_tp ≫ B) :
    S.mkSnd A B (S.mkPair A B t t_tp u u_tp) (by simp) = u := by
  simp only [mkSnd, mkPair]
  convert compDomEquiv.snd_mk t t_tp B u u_tp using 2
  apply S.Sig_pullback.hom_ext <;> simp [compDomEquiv.mk_comp]

protected theorem dependent_eq {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    compDomEquiv.dependent
      (S.Sig_pullback.lift p (PtpEquiv.mk U0 A B) (by rw [← mkSig.eq_def]; exact p_tp)) A
      (by simp [compDomEquiv.fst_tp]) = B := by
  rw [compDomEquiv.dependent_eq (A := A) (eq := by simp [compDomEquiv.fst_tp])]
  rw! [S.Sig_pullback.lift_snd]
  exact PtpEquiv.snd_mk U0 A B

@[simp]
theorem mkSnd_tp {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkSnd A B p p_tp ≫ U1.tp =
      U0.sec A (S.mkFst A B p p_tp) (by simp) ≫ B := by
  generalize_proofs h
  dsimp only [mkSnd]
  rw [compDomEquiv.snd_tp (eq := h)]
  congr 1
  exact S.dependent_eq A B p p_tp

theorem comp_mkSnd {Δ Γ : Ctx} (σ : Δ ⟶ Γ)
    (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    σ ≫ S.mkSnd A B p p_tp =
      S.mkSnd (σ ≫ A) (U0.substWk σ A ≫ B) (σ ≫ p)
        (by simp [p_tp, comp_mkSig]) := by
  simp only [mkSnd]
  rw [← compDomEquiv.snd_comp]; congr 1
  apply S.Sig_pullback.hom_ext
  · simp
  · simp only [Category.assoc, S.Sig_pullback.lift_snd]
    rw [PtpEquiv.mk_comp_left]

@[simp]
theorem mkPair_mkFst_mkSnd {Γ : Ctx} (A : Γ ⟶ U0.Ty) (B : U0.ext A ⟶ U1.Ty)
    (p : Γ ⟶ U2.Tm) (p_tp : p ≫ U2.tp = S.mkSig A B) :
    S.mkPair A B
      (S.mkFst A B p p_tp) (by simp)
      (S.mkSnd A B p p_tp) (by simp) = p := by
  simp only [mkFst, mkSnd, mkPair]
  have := compDomEquiv.eta (S.Sig_pullback.lift p (PtpEquiv.mk _ A B)
    (by rw [← mkSig.eq_def]; exact p_tp)) (eq := S.mkFst_tp A B p p_tp)
  conv at this => enter [1, 3]; exact S.dependent_eq A B p p_tp
  rw! [this]
  simp

/-- Convert a structured `PolymorphicSigma` into an unstructured
`UnstructuredUniverse.PolymorphicSigma`. -/
def toUnstructured :
    UnstructuredUniverse.PolymorphicSigma U0.toUnstructuredUniverse
      U1.toUnstructuredUniverse U2.toUnstructuredUniverse where
  Sig := S.mkSig _
  Sig_comp σ A _ eq B := (S.comp_mkSig σ A eq B).symm
  pair := S.mkPair _
  pair_comp σ A _ eq B a a_tp b b_tp := (S.comp_mkPair σ A eq B a a_tp b b_tp).symm
  pair_tp B a a_tp b b_tp := S.mkPair_tp _ B a a_tp b b_tp
  fst := S.mkFst _
  fst_tp B s s_tp := S.mkFst_tp _ B s s_tp
  snd := S.mkSnd _
  snd_tp B s s_tp := S.mkSnd_tp _ B s s_tp
  fst_pair B a a_tp b b_tp := S.mkFst_mkPair _ B a a_tp b b_tp
  snd_pair B a a_tp b b_tp := S.mkSnd_mkPair _ B a a_tp b b_tp
  pair_fst_snd B s s_tp := S.mkPair_mkFst_mkSnd _ B s s_tp

end

namespace ofUnstructured

variable {U0 U1 U2 : StructuredUniverse R}
  (S : UnstructuredUniverse.PolymorphicSigma U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse)

def SigApp {Γ : Ctx} : (Γ ⟶ U0.Ptp.obj U1.Ty) ⟶ (Γ ⟶ U2.Ty) :=
  TypeCat.ofHom fun AB => S.Sig (PtpEquiv.snd U0 AB)

private lemma SigApp_apply {Γ : Ctx} (AB : Γ ⟶ U0.Ptp.obj U1.Ty) :
    SigApp S AB = S.Sig (PtpEquiv.snd U0 AB) := rfl

lemma Sig_naturality {Δ Γ} (σ : Δ ⟶ Γ) (AB : Γ ⟶ U0.Ptp.obj U1.Ty) :
    SigApp S (σ ≫ AB) = σ ≫ SigApp S AB := by
  dsimp only [SigApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw! [PtpEquiv.fst_comp_left]
  rw! [PtpEquiv.snd_comp_left (eqA := rfl) (eqσ := rfl)]
  rw [← S.Sig_comp]

def Sig : U0.Ptp.obj U1.Ty ⟶ U2.Ty :=
  ofYoneda (SigApp S) (Sig_naturality S)

def pairApp {Γ : Ctx} : (Γ ⟶ U0.compDom U1) ⟶ (Γ ⟶ U2.Tm) :=
  TypeCat.ofHom fun ab =>
    S.pair (compDomEquiv.dependent ab) (compDomEquiv.fst ab)
      (by rw [compDomEquiv.fst_tp]) (compDomEquiv.snd ab) (by rw [compDomEquiv.snd_tp])

lemma pair_naturality {Δ Γ} (σ : Δ ⟶ Γ) (ab : Γ ⟶ U0.compDom U1) :
    pairApp S (σ ≫ ab) = σ ≫ pairApp S ab := by
  simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [← S.pair_comp σ (by rw [compDomEquiv.fst_tp]) (compDomEquiv.dependent ab)
    (compDomEquiv.fst ab) (by rw [compDomEquiv.fst_tp]) (compDomEquiv.snd ab)
    (by rw [compDomEquiv.snd_tp])]
  rw! [compDomEquiv.comp_dependent, compDomEquiv.fst_comp, compDomEquiv.snd_comp]
  rw! [compDomEquiv.fst_comp, Category.assoc]
  rw! [compDomEquiv.fst_tp]
  rfl

def pair : U0.compDom U1 ⟶ U2.Tm :=
  ofYoneda (pairApp S) (pair_naturality S)

lemma pair_tp {Γ : Ctx} (ab : Γ ⟶ U0.compDom U1) :
    pairApp S ab ≫ U2.tp = SigApp S (ab ≫ U0.compP U1) := by
  simp only [pairApp, SigApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, S.pair_tp]
  rw! [compDomEquiv.dependent_eq, compDomEquiv.fst_tp]
  rfl

def lift {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    Γ ⟶ U0.compDom U1 :=
  let B := PtpEquiv.snd U0 AB
  let htp : ab ≫ U2.tp = S.Sig B := by rw [← SigApp_apply]; exact ab_tp
  compDomEquiv.mk (S.fst B ab htp) (S.fst_tp ..) B (S.snd B ab htp) (S.snd_tp ..)

lemma fst_lift {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    compDomEquiv.fst (lift S ab AB ab_tp) =
    S.fst (PtpEquiv.snd U0 AB) ab (by rw [← SigApp_apply]; exact ab_tp) := by
  rw [lift, compDomEquiv.fst_mk _ _]

lemma snd_lift {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    compDomEquiv.snd (lift S ab AB ab_tp) =
    S.snd (PtpEquiv.snd U0 AB) ab (by rw [← SigApp_apply]; exact ab_tp) := by
  rw [lift, compDomEquiv.snd_mk]

lemma dependent_lift {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    compDomEquiv.dependent (lift S ab AB ab_tp) (PtpEquiv.fst U0 AB)
      (by rw [fst_lift, S.fst_tp]) =
    PtpEquiv.snd U0 AB (PtpEquiv.fst U0 AB) := by
  simp [lift, compDomEquiv.dependent_mk]

lemma pairApp_lift {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    pairApp S (lift S ab AB ab_tp) = ab := by
  simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw! [fst_lift, S.fst_tp, fst_lift, snd_lift, dependent_lift]
  rw [S.pair_fst_snd]

lemma lift_compP {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) :
    lift S ab AB ab_tp ≫ U0.compP U1 = AB := by
  dsimp [lift]
  rw [compDomEquiv.mk_comp, PtpEquiv.eta]

lemma lift_uniq {Γ : Ctx} (ab : Γ ⟶ U2.Tm) (AB : Γ ⟶ U0.Ptp.obj U1.Ty)
    (ab_tp : ab ≫ U2.tp = SigApp S AB) (m : Γ ⟶ U0.compDom U1)
    (hl : pairApp S m = ab) (hr : m ≫ U0.compP U1 = AB) :
    m = lift S ab AB ab_tp := by
  have htp : ab ≫ U2.tp = S.Sig (PtpEquiv.snd U0 AB) := by
    rw [← SigApp_apply]; exact ab_tp
  rw! [← compDomEquiv.eta m]
  fapply compDomEquiv.ext (A := PtpEquiv.fst U0 AB)
  · rw [compDomEquiv.fst_mk, compDomEquiv.fst_tp, hr]
  · rw [fst_lift, compDomEquiv.fst_mk _]
    calc compDomEquiv.fst m
      _ = S.fst (compDomEquiv.dependent m) (pairApp S m) (by
            simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, S.pair_tp]) := by
        simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, S.fst_pair]
      _ = S.fst (PtpEquiv.snd U0 AB) ab htp := by
        subst hl hr
        rw! [compDomEquiv.dependent_eq, compDomEquiv.fst_tp]
        rfl
  · subst hr
    rw [compDomEquiv.dependent_mk, dependent_lift, compDomEquiv.dependent_eq]
    · rw! [compDomEquiv.fst_tp]
      simp
    · exact (compDomEquiv.fst_tp m).symm
  · simp only [compDomEquiv.snd_mk, snd_lift]
    calc compDomEquiv.snd m
      _ = S.snd (compDomEquiv.dependent m) (pairApp S m) (by
            simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, S.pair_tp]) := by
        simp only [pairApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, S.snd_pair]
      _ = S.snd (PtpEquiv.snd U0 AB) ab htp := by
        subst hl hr
        rw! [compDomEquiv.dependent_eq, compDomEquiv.fst_tp]
        rfl

end ofUnstructured

/-- Construct a structured `PolymorphicSigma` from an unstructured
`UnstructuredUniverse.PolymorphicSigma`. -/
def ofUnstructured (S : UnstructuredUniverse.PolymorphicSigma U0.toUnstructuredUniverse
    U1.toUnstructuredUniverse U2.toUnstructuredUniverse) :
    PolymorphicSigma U0 U1 U2 where
  Sig := ofUnstructured.Sig S
  pair := ofUnstructured.pair S
  Sig_pullback := ofYoneda_isPullback _ _ _ _ _ _ (ofUnstructured.pair_tp S)
    (ofUnstructured.lift S)
    (ofUnstructured.pairApp_lift S)
    (ofUnstructured.lift_compP S)
    (ofUnstructured.lift_uniq S)

end PolymorphicSigma

/-! ## Identity types -/

section

variable (U0 U1 U2 : StructuredUniverse R)

/--
Used in `IdIntro`, `diag` is the diagonal substitution into the kernel-pair pullback
`U0.ext U0.tp`, a.k.a. `Tm ×_Ty Tm`.
```
       𝟙 Tm
Tm --------->
 |  ↘diag     var
 |     Tm.tp -----> Tm
 |     |             |
𝟙 Tm   |             |
 |     disp          | tp
 V     |             |
       V             V
      Tm ----------> Ty
              tp
``` -/
abbrev diag : U0.Tm ⟶ U0.ext U0.tp :=
  (U0.disp_pullback U0.tp).lift (𝟙 U0.Tm) (𝟙 U0.Tm) (by simp)

/-- Formation and reflexivity data for identity types on universes `U0` and `U1`.
`IdIntro` consists of a commutative square:
```
       refl
Tm --------> Tm
 |            |
diag          tp
 |            |
 V            V
Tm.tp -----> Ty
       Id
``` -/
structure IdIntro where
  Id : U0.ext U0.tp ⟶ U1.Ty
  refl : U0.Tm ⟶ U1.Tm
  refl_tp : refl ≫ U1.tp = U0.diag ≫ Id

variable {U0 U1 U2}

namespace IdIntro

variable (ii : IdIntro U0 U1) {Γ : Ctx}

/-- Used in `StructuredUniverse.Id`, the comparison map `U0.Tm ⟶ U1.ext ii.Id` induced by
the pullback universal property of `U1.ext ii.Id`.
```
          refl
 U0.Tm --------->
    ↘comparison   var
 | U1.ext ii.Id ------> U1.Tm
 |   |                   |
diag |                   |
 |  disp              U1.tp
 |   |                   |
 |   V                   V
 V  U0.ext U0.tp ---> U1.Ty
                  Id
``` -/
def comparison : U0.Tm ⟶ U1.ext ii.Id :=
  (U1.disp_pullback ii.Id).lift ii.refl U0.diag ii.refl_tp

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
@[simp, reassoc]
lemma comparison_comp_var : comparison ii ≫ U1.var ii.Id = ii.refl := by
  simp [comparison]

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
@[simp, reassoc]
lemma comparison_comp_disp_comp_var : comparison ii ≫ U1.disp ii.Id ≫ U0.var U0.tp =
    𝟙 _ := by
  simp [comparison]

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
@[simp, reassoc]
lemma comparison_comp_disp_comp_disp : ii.comparison ≫ U1.disp ii.Id ≫ U0.disp U0.tp =
    𝟙 _ := by
  simp [comparison]

/-- `dispTpUvPoly` promotes `U0.disp U0.tp` to a `UvPoly`. -/
@[simps]
def dispTpUvPoly : UvPoly R (U0.ext U0.tp) U0.Tm :=
  ⟨U0.disp U0.tp, U0.disp_mem _⟩

/-- `dispIdUvPoly` promotes `U1.disp ii.Id` to a `UvPoly`. -/
@[simps]
def dispIdUvPoly : UvPoly R (U1.ext ii.Id) (U0.ext U0.tp) :=
  ⟨U1.disp ii.Id, U1.disp_mem _⟩

/-- The univariate polynomial signature for `U1.disp ii.Id ≫ U0.disp U0.tp` over `U0.Tm`,
corresponding to context extension `(A : Ty).(a b : A).(p : Id(a, b)) ->> (A : Ty).(a : A)`. -/
@[simps!]
def iUvPoly : UvPoly R (U1.ext ii.Id) U0.Tm :=
  (dispIdUvPoly ii).vcomp IdIntro.dispTpUvPoly

/-- Contravariant slice action `UvPoly.verticalNatTrans` applied to `comparison : Tm ⟶ I`
in `Ctx / Tm`, yielding a natural transformation `P_q ⟶ P_(𝟙 Tm)`. -/
def verticalNatTrans : ii.iUvPoly.functor ⟶ (UvPoly.id R U0.Tm).functor :=
  UvPoly.verticalNatTrans (UvPoly.id R U0.Tm) (iUvPoly ii)
    (comparison ii) (by simp)

/-- The substitution `a0.a1 : Γ ⟶ U0.ext U0.tp`. -/
abbrev endpts (a0 a1 : Γ ⟶ U0.Tm) (h : a0 ≫ U0.tp = a1 ≫ U0.tp) : Γ ⟶ U0.ext U0.tp :=
  (U0.disp_pullback U0.tp).lift a1 a0 h.symm

/-- Convert a structured `IdIntro` into an unstructured `PolymorphicIdIntro`. -/
def toUnstructured :
    U0.toUnstructuredUniverse.PolymorphicIdIntro U1.toUnstructuredUniverse where
  Id a0 a1 a0_tp a1_tp :=
    endpts a0 a1 (by simp [a0_tp, a1_tp]) ≫ ii.Id
  Id_comp σ A a0 a1 a0_tp a1_tp := by
    simp only [← Category.assoc]
    congr 1
    apply (U0.disp_pullback U0.tp).hom_ext <;> simp
  refl a _ := a ≫ ii.refl
  refl_comp σ A a h := by simp
  refl_tp a a_tp := by
    simp only [Category.assoc, ii.refl_tp]
    simp only [← Category.assoc]
    congr 1
    apply (U0.disp_pullback U0.tp).hom_ext <;> simp

end IdIntro

open IdIntro

/-- Identity-type elimination in the Garner–Awodey formulation:
a weak pullback for the naturality square generated by `ii.verticalNatTrans`.
```
  verticalNatTrans.app Tm
iFunctor Tm --------> P_𝟙Tm Tm
  |                    |
iFunctor tp           P_𝟙Tm tp
  |                    |
  V                    V
iFunctor Ty --------> P_𝟙Tm Ty
  verticalNatTrans.app Ty
``` -/
structure Id (ii : IdIntro U0 U1) (U2 : StructuredUniverse R) where
  weakPullback : WeakPullback
    ((verticalNatTrans ii).app U2.Tm)
    (ii.iUvPoly.functor.map U2.tp)
    ((UvPoly.id R U0.Tm).functor.map U2.tp)
    ((verticalNatTrans ii).app U2.Ty)

/-- The condition that the weak pullback structure provided by `Id` is coherent under
precomposition. -/
class Id.IsCoherent {ii : IdIntro U0 U1} {U2 : StructuredUniverse R}
    (id : Id ii U2) : Prop where
  isCoherent : WeakPullback.IsCoherent id.weakPullback

instance {ii : IdIntro U0 U1} {U2 : StructuredUniverse R} (id : Id ii U2)
    [h : id.IsCoherent] : WeakPullback.IsCoherent id.weakPullback :=
  h.isCoherent

instance {ii : IdIntro U0 U1} {U2 : StructuredUniverse R} :
    HasPullback ((UvPoly.id R U0.Tm).functor.map U2.tp) (ii.verticalNatTrans.app U2.Ty) :=
  MorphismProperty.HasPullbacks.hasPullback (ii.verticalNatTrans.app U2.Ty)
    (UvPoly.id_map_mem U0.Tm U2.tp U2.morphismProperty)

/-- `coherentId` replaces an identity type structure with possibly non-coherent elimination
by one whose weak pullback lifts are coherent under precomposition. -/
def coherentId {ii : IdIntro U0 U1} (id : Id ii U2) : Id ii U2 where
  weakPullback := id.weakPullback.coherent

instance {ii : IdIntro U0 U1} {U2 : StructuredUniverse R} (id : Id ii U2) :
    (coherentId id).IsCoherent :=
  ⟨by dsimp [coherentId]; infer_instance⟩

/-! ## From structured identity types to unstructured identity types -/

namespace Id

variable (ii : IdIntro U0 U1) (id : Id ii U2)

namespace toUnstructured

variable {Γ : Ctx} {A : Γ ⟶ U0.Ty} {a : Γ ⟶ U0.Tm} (a_tp : a ≫ U0.tp = A)

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
/-- The pullback square
```
   Γ  --------> Tm
   ‖            ‖
   ‖   (pb)     ‖ 𝟙_Tm
   ‖            ‖
   Γ  --------> Tm
          a
``` -/
lemma idPb (U0 : StructuredUniverse R) (a : Γ ⟶ U0.Tm) :
    IsPullback (𝟙 Γ) a a (UvPoly.id R U0.Tm).p :=
  have : IsIso (UvPoly.id R U0.Tm).p := by simp; infer_instance
  IsPullback.of_horiz_isIso (by simp)

/--
Pullback pasting along `a : Γ ⟶ U0.Tm`:
```
Γ.(x:A).(p:Id(a,x)) --- toExtId ----> U1.ext ii.Id
      |                               |
      |           (toExtIdPb)         |disp
      V                               V
Γ.(x:A) ------------- toExtTp ------> U0.ext U0.tp
      |                               |
      |           (toExtTpPb)         |disp
      V                               V
      Γ ---------- a --------------> Tm
```
`toExtIdPb'` is the vertical pasting of `toExtIdPb` and `toExtTpPb`. -/
abbrev toExtTp : U0.ext A ⟶ U0.ext U0.tp :=
  endpts (U0.disp A ≫ a) (U0.var A) (by simp [a_tp])

@[inherit_doc toExtTp]
abbrev toExtId : ii.toUnstructured.motiveCtx a a_tp ⟶ U1.ext ii.Id :=
  (U1.disp_pullback ii.Id).lift (U1.var _) (U1.disp _ ≫ toExtTp a_tp)
    (by simp [IdIntro.toUnstructured, toExtTp])

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
@[inherit_doc toExtTp]
lemma toExtTpPb : IsPullback (toExtTp a_tp) (U0.disp _) (U0.disp _) a :=
  CategoryTheory.IsPullback.of_right (by simpa [a_tp] using U0.disp_pullback _) (by simp)
    (U0.disp_pullback _)

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
@[inherit_doc toExtTp]
lemma toExtIdPb :
    IsPullback (toExtId ii a_tp) (U1.disp _) (U1.disp _) (toExtTp a_tp) := by
  refine CategoryTheory.IsPullback.of_right ?_ (by simp) (U1.disp_pullback ii.Id)
  rw [(U1.disp_pullback ii.Id).lift_fst]
  simpa [IdIntro.toUnstructured, toExtTp] using
    U1.disp_pullback (ii.toUnstructured.weakenId a a_tp)

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma toExtIdPb' :
    IsPullback (toExtId ii a_tp) (U1.disp _ ≫ U0.disp A) (U1.disp _ ≫ U0.disp U0.tp) a :=
  IsPullback.paste_vert (toExtIdPb ii a_tp) (toExtTpPb a_tp)

omit [R.HasPullbacks] [ChosenTerminal Ctx] [R.HasObjects]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma toExtIdPb'_flip :
    IsPullback (U1.disp _ ≫ U0.disp A) (toExtId ii a_tp) a ii.iUvPoly.p := by
  rw [iUvPoly_p]
  exact (toExtIdPb' ii a_tp).flip

omit [R.HasPullbacks] [ChosenTerminal Ctx] [R.HasObjects]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma lift_comparison_eq_reflInst :
    (toExtIdPb'_flip ii a_tp).lift (𝟙 Γ) (a ≫ ii.comparison) (by simp) =
    ii.toUnstructured.reflInst a a_tp := by
  apply (toExtIdPb'_flip ii a_tp).hom_ext
  · rw [IsPullback.lift_fst]
    simp [IdIntro.toUnstructured, UnstructuredUniverse.PolymorphicIdIntro.reflInst]
  · rw [IsPullback.lift_snd]
    apply (U1.disp_pullback ii.Id).hom_ext
    · simp only [Category.assoc]
      rw [(U1.disp_pullback ii.Id).lift_fst]
      simp [IdIntro.toUnstructured, UnstructuredUniverse.PolymorphicIdIntro.reflInst]
    · apply (U0.disp_pullback U0.tp).hom_ext
      · simp [UnstructuredUniverse.PolymorphicIdIntro.reflInst]
      · simp [UnstructuredUniverse.PolymorphicIdIntro.reflInst]

variable (C : ii.toUnstructured.motiveCtx a a_tp ⟶ U2.Ty) (c : Γ ⟶ U2.Tm)

variable (a) in
/-- `toUvPolyIdTm = (a, c)` and `toIUvPolyTy = (a, C)` are the cone legs into `id.weakPullback`.
-/
abbrev toUvPolyIdTm : Γ ⟶ (UvPoly.id R U0.Tm).functor.obj U2.Tm :=
  UvPoly.Equiv.mk' a (idPb U0 a) c

@[inherit_doc toUvPolyIdTm]
abbrev toIUvPolyTy : Γ ⟶ ii.iUvPoly.functor.obj U2.Ty :=
  UvPoly.Equiv.mk' a (toExtIdPb'_flip ii a_tp) C

variable {c} (c_tp : c ≫ U2.tp = ii.toUnstructured.reflInst a a_tp ≫ C)

include c_tp in
lemma toIUvPolyTm_aux :
    toUvPolyIdTm a c ≫ (UvPoly.id R U0.Tm).functor.map U2.tp =
    toIUvPolyTy ii a_tp C ≫ ii.verticalNatTrans.app U2.Ty := by
  dsimp only [toUvPolyIdTm, toIUvPolyTy, IdIntro.verticalNatTrans]
  rw [UvPoly.Equiv.mk'_comp_right]
  rw [UvPoly.mk'_comp_verticalNatTrans_app (UvPoly.id R U0.Tm) ii.iUvPoly ii.comparison
    (by simp) U2.Ty a (toExtIdPb'_flip ii a_tp) C (idPb U0 a)]
  rw [c_tp, lift_comparison_eq_reflInst]

@[inherit_doc toUvPolyIdTm]
abbrev toIUvPolyTm : Γ ⟶ ii.iUvPoly.functor.obj U2.Tm :=
  id.weakPullback.lift (toUvPolyIdTm a c) (toIUvPolyTy ii a_tp C)
    (toIUvPolyTm_aux ii a_tp C c_tp)

lemma fst_toIUvPolyTm : UvPoly.Equiv.fst (toIUvPolyTm ii id a_tp C c_tp) = a :=
  calc UvPoly.Equiv.fst (toIUvPolyTm ii id a_tp C c_tp)
    _ = UvPoly.Equiv.fst (toIUvPolyTm ii id a_tp C c_tp ≫ ii.iUvPoly.functor.map U2.tp) := by
      rw [UvPoly.Equiv.fst_comp_right]
    _ = a := by simp

def j : ii.toUnstructured.motiveCtx a a_tp ⟶ U2.Tm :=
  UvPoly.Equiv.snd' (toIUvPolyTm ii id a_tp C c_tp)
    (by rw [fst_toIUvPolyTm]; exact toExtIdPb'_flip ii a_tp)

lemma j_tp : j ii id a_tp C c_tp ≫ U2.tp = C := by
  dsimp only [j]
  rw [← UvPoly.Equiv.snd'_comp_right]
  have hsnd : toIUvPolyTm ii id a_tp C c_tp ≫ ii.iUvPoly.functor.map U2.tp =
      toIUvPolyTy ii a_tp C :=
    id.weakPullback.lift_snd _ _ _
  rw! (castMode := .all) [hsnd]
  exact UvPoly.Equiv.snd'_mk' a (toExtIdPb'_flip ii a_tp) C

lemma reflSubst_j : ii.toUnstructured.reflInst a a_tp ≫ j ii id a_tp C c_tp = c := by
  calc ii.toUnstructured.reflInst a a_tp ≫ j ii id a_tp C c_tp
    _ = (toExtIdPb'_flip ii a_tp).lift (𝟙 Γ) (a ≫ ii.comparison) (by simp) ≫
          j ii id a_tp C c_tp := by
      rw [lift_comparison_eq_reflInst ii a_tp]
    _ = UvPoly.Equiv.snd' (toIUvPolyTm ii id a_tp C c_tp ≫ ii.verticalNatTrans.app U2.Tm)
          (by
            dsimp only [IdIntro.verticalNatTrans]
            rw [UvPoly.fst_verticalNatTrans_app, fst_toIUvPolyTm]
            exact idPb U0 a) := by
      dsimp only [j, IdIntro.verticalNatTrans]
      convert (UvPoly.snd'_verticalNatTrans_app (UvPoly.id R U0.Tm) ii.iUvPoly ii.comparison
        (by simp) U2.Tm (toIUvPolyTm ii id a_tp C c_tp)
        (by rw [fst_toIUvPolyTm]; exact toExtIdPb'_flip ii a_tp)
        (by rw [fst_toIUvPolyTm]; exact idPb U0 a)).symm
      exact (fst_toIUvPolyTm ii id a_tp C c_tp).symm
    _ = c := by
      have hfst : toIUvPolyTm ii id a_tp C c_tp ≫ ii.verticalNatTrans.app U2.Tm =
          toUvPolyIdTm a c :=
        id.weakPullback.lift_fst _ _ _
      rw! (castMode := .all) [hfst]
      exact UvPoly.Equiv.snd'_mk' a (idPb U0 a) c

omit [R.HasPullbacks] [ChosenTerminal Ctx] [R.HasObjects]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma motiveSubst_eq_lift {Δ : Ctx} (σ : Δ ⟶ Γ) :
    ii.toUnstructured.motiveSubst σ a a_tp rfl =
      (toExtIdPb'_flip ii a_tp).lift (U1.disp _ ≫ U0.disp _ ≫ σ)
        (toExtId ii (A := σ ≫ A) (by simp [a_tp]))
        (by simp) := by
  apply (toExtIdPb'_flip ii a_tp).hom_ext
  · simp [PolymorphicIdIntro.motiveSubst, substWk_disp_assoc]
  · rw [IsPullback.lift_snd]
    apply (U1.disp_pullback ii.Id).hom_ext
    · simp [PolymorphicIdIntro.motiveSubst]
    · apply (U0.disp_pullback U0.tp).hom_ext
      · simp [PolymorphicIdIntro.motiveSubst]
      · simp [PolymorphicIdIntro.motiveSubst, substWk_disp_assoc]

lemma toIUvPolyTm_comp_left [id.IsCoherent] {Δ : Ctx} (σ : Δ ⟶ Γ) :
    toIUvPolyTm ii id (A := σ ≫ A) (by simp [a_tp])
      (ii.toUnstructured.motiveSubst σ a a_tp rfl ≫ C) (c := σ ≫ c)
      (by simp [c_tp, PolymorphicIdIntro.reflInst_comp_motiveSubst_assoc]) =
    σ ≫ toIUvPolyTm ii id a_tp C c_tp := by
  have σ_a : σ ≫ toUvPolyIdTm a c = toUvPolyIdTm (σ ≫ a) (σ ≫ c) := by
    dsimp only [toUvPolyIdTm]
    rw [UvPoly.Equiv.mk'_comp_left a (idPb U0 a) c σ (σ ≫ a) rfl (idPb U0 (σ ≫ a))]
    congr 2
    apply (idPb U0 a).hom_ext
    · rw [IsPullback.lift_fst]; simp
    · simp
  have σ_b : σ ≫ toIUvPolyTy ii a_tp C =
      toIUvPolyTy ii (A := σ ≫ A) (by simp [a_tp])
        (ii.toUnstructured.motiveSubst σ a a_tp rfl ≫ C) := by
    dsimp only [toIUvPolyTy]
    rw [UvPoly.Equiv.mk'_comp_left a (toExtIdPb'_flip ii a_tp) C σ (σ ≫ a) rfl
      (toExtIdPb'_flip ii (A := σ ≫ A) (by simp [a_tp]))]
    congr 2
    simpa only [Category.assoc] using (motiveSubst_eq_lift ii a_tp σ).symm
  exact (WeakPullback.IsCoherent.comp_left (wp := id.weakPullback)
    (toIUvPolyTm_aux ii a_tp C c_tp) σ_a σ_b).symm

lemma comp_j [id.IsCoherent] {Δ : Ctx} (σ : Δ ⟶ Γ) :
    j ii id (A := σ ≫ A) (by simp [a_tp]) (ii.toUnstructured.motiveSubst σ a a_tp rfl ≫ C)
      (c := σ ≫ c) (by simp [c_tp, PolymorphicIdIntro.reflInst_comp_motiveSubst_assoc]) =
    ii.toUnstructured.motiveSubst σ a a_tp rfl ≫ j ii id a_tp C c_tp := by
  dsimp only [j]
  rw! (castMode := .all) [toIUvPolyTm_comp_left ii id a_tp C c_tp σ]
  rw [UvPoly.Equiv.snd'_comp_left (toIUvPolyTm ii id a_tp C c_tp)
    (by rw [fst_toIUvPolyTm]; exact toExtIdPb'_flip ii a_tp) σ
    (by rw [fst_toIUvPolyTm]; exact toExtIdPb'_flip ii (A := σ ≫ A) (by simp [a_tp]))]
  simp only [Category.assoc]
  congr 1
  convert (motiveSubst_eq_lift ii a_tp σ).symm
  exact fst_toIUvPolyTm ii id a_tp C c_tp

end toUnstructured

open toUnstructured

/-- Convert a coherent structured `Id` into an unstructured `PolymorphicIdElim`. -/
def toUnstructured [id.IsCoherent] :
    UnstructuredUniverse.PolymorphicIdElim ii.toUnstructured
      U2.toUnstructuredUniverse where
  jElim _ a_tp C _ c_tp := j ii id a_tp C c_tp
  jElim_comp σ _ _ a_tp C _ c_tp := comp_j ii id a_tp C c_tp σ
  jElim_tp _ a_tp C _ c_tp := j_tp ii id a_tp C c_tp
  reflSubst_jElim _ a_tp C _ c_tp := reflSubst_j ii id a_tp C c_tp

end Id

/-! ## From unstructured identity types to structured identity types -/

namespace IdIntro

variable (ii : PolymorphicIdIntro U0.toUnstructuredUniverse U1.toUnstructuredUniverse)

namespace ofUnstructured

def IdApp {Γ} : (Γ ⟶ U0.ext U0.tp) ⟶ (Γ ⟶ U1.Ty) :=
  TypeCat.ofHom fun α => ii.Id (α ≫ U0.disp _) (α ≫ U0.var _) rfl (by simp)

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
private lemma Id_congr {Γ} {a0 a0' a1 a1' : Γ ⟶ U0.Tm} {A A' : Γ ⟶ U0.Ty}
    (ha0 : a0 = a0') (ha1 : a1 = a1') (hA : A = A')
    (ha0_tp : a0 ≫ U0.tp = A) (ha1_tp : a1 ≫ U0.tp = A)
    (ha0'_tp : a0' ≫ U0.tp = A') (ha1'_tp : a1' ≫ U0.tp = A') :
    ii.Id a0 a1 ha0_tp ha1_tp = ii.Id a0' a1' ha0'_tp ha1'_tp := by
  subst ha0 ha1 hA
  rfl

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma IdApp_comp {Δ Γ} (σ : Δ ⟶ Γ) (α : Γ ⟶ U0.ext U0.tp) :
    IdApp ii (σ ≫ α) = σ ≫ IdApp ii α := by
  dsimp only [IdApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  rw [← ii.Id_comp σ (α ≫ U0.disp _) (α ≫ U0.var _) rfl (by simp)]
  exact Id_congr ii (Category.assoc _ _ _) (Category.assoc _ _ _)
    (by simp [Category.assoc]) _ _ _ _

def reflApp {Γ} : (Γ ⟶ U0.Tm) ⟶ (Γ ⟶ U1.Tm) :=
  TypeCat.ofHom fun a => ii.refl a rfl

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma reflApp_comp {Δ Γ} (σ : Δ ⟶ Γ) (a : Γ ⟶ U0.Tm) :
    reflApp ii (σ ≫ a) = σ ≫ reflApp ii a := by
  simp only [reflApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, ← ii.refl_comp]

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
lemma reflApp_tp {Γ} (ab : Γ ⟶ U0.Tm) : reflApp ii ab ≫ U1.tp = IdApp ii (ab ≫ U0.diag) := by
  simp [reflApp, IdApp, ii.refl_tp]

end ofUnstructured

open ofUnstructured

/-- Construct a structured `IdIntro` from an unstructured `PolymorphicIdIntro`. -/
def ofUnstructured : IdIntro U0 U1 where
  Id := ofYoneda (IdApp ii) (IdApp_comp _)
  refl := ofYoneda (reflApp ii) (reflApp_comp _)
  refl_tp := by apply ofYoneda_comm_sq; simp [reflApp_tp]

end IdIntro

namespace Id

variable {ii : PolymorphicIdIntro U0.toUnstructuredUniverse U1.toUnstructuredUniverse}
  (ie : PolymorphicIdElim ii U2.toUnstructuredUniverse)

namespace ofUnstructured

variable {Γ : Ctx} (toUvPolyIdTm : Γ ⟶ (UvPoly.id R U0.Tm).functor.obj U2.Tm)
  (toIUvPolyTy : Γ ⟶ (IdIntro.ofUnstructured ii).iUvPoly.functor.obj U2.Ty)
  (toUvPolyIdTm_uvPolyIdTp : toUvPolyIdTm ≫ (UvPoly.id R U0.Tm).functor.map U2.tp =
    toIUvPolyTy ≫ (IdIntro.ofUnstructured ii).verticalNatTrans.app U2.Ty)

/-- `endpoint = a : Γ ⟶ U0.Tm` extracted from `toIUvPolyTy = (a, C)`. -/
abbrev endpoint : Γ ⟶ U0.Tm := UvPoly.Equiv.fst toIUvPolyTy

/-- Pullback of `U0.tp` along `U0.disp _ ≫ endpoint toIUvPolyTy`. -/
abbrev toExtTp : U0.ext (endpoint toIUvPolyTy ≫ U0.tp) ⟶ U0.ext U0.tp :=
  endpts (U0.disp _ ≫ endpoint toIUvPolyTy) (U0.var _) (by simp)

@[simp, reassoc]
lemma toExtTp_Id : toExtTp toIUvPolyTy ≫ (IdIntro.ofUnstructured ii).Id =
    ii.weakenId (endpoint toIUvPolyTy) rfl := by
  dsimp only [IdIntro.ofUnstructured, PolymorphicIdIntro.weakenId]
  rw [ofYoneda_comp_left]
  simp only [IdIntro.ofUnstructured.IdApp, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  exact IdIntro.ofUnstructured.Id_congr ii (by simp) (by simp) (by simp [Category.assoc]) _ _ _ _

@[inherit_doc toExtTp]
abbrev toExtId :
    ii.motiveCtx (endpoint toIUvPolyTy) rfl ⟶ U1.ext (IdIntro.ofUnstructured ii).Id :=
  (U1.disp_pullback _).lift (U1.var _) (U1.disp _ ≫ toExtTp toIUvPolyTy) (by simp)

@[inherit_doc toExtTp]
lemma toExtTpPb :
    IsPullback (toExtTp toIUvPolyTy) (U0.disp _) (U0.disp _) (endpoint toIUvPolyTy) :=
  CategoryTheory.IsPullback.of_right (by simpa using U0.disp_pullback _) (by simp)
    (U0.disp_pullback _)

@[inherit_doc toExtTp]
lemma toExtIdPb :
    IsPullback (toExtId toIUvPolyTy) (U1.disp _) (U1.disp _) (toExtTp toIUvPolyTy) :=
  CategoryTheory.IsPullback.of_right (by simpa using U1.disp_pullback _)
    (by simp) (U1.disp_pullback (IdIntro.ofUnstructured ii).Id)

lemma toExtIdPb' : IsPullback (toExtId toIUvPolyTy) (U1.disp _ ≫ U0.disp _)
    (U1.disp _ ≫ U0.disp U0.tp) (endpoint toIUvPolyTy) :=
  IsPullback.paste_vert (toExtIdPb toIUvPolyTy) (toExtTpPb toIUvPolyTy)

lemma toExtIdPb'_flip :
    IsPullback (U1.disp _ ≫ U0.disp _) (toExtId toIUvPolyTy) (endpoint toIUvPolyTy)
      (IdIntro.ofUnstructured ii).iUvPoly.p := by
  rw [iUvPoly_p]
  exact (toExtIdPb' toIUvPolyTy).flip

def motive : ii.motiveCtx (endpoint toIUvPolyTy) rfl ⟶ U2.Ty :=
  UvPoly.Equiv.snd' toIUvPolyTy (toExtIdPb'_flip toIUvPolyTy)

def reflCase : Γ ⟶ U2.Tm :=
  UvPoly.Equiv.snd' toUvPolyIdTm (toUnstructured.idPb U0 (UvPoly.Equiv.fst toUvPolyIdTm))

lemma lift_comparison_eq_reflInst :
    (toExtIdPb'_flip toIUvPolyTy).lift (𝟙 Γ)
      (endpoint toIUvPolyTy ≫ (IdIntro.ofUnstructured ii).comparison)
      (by simp) =
    ii.reflInst (endpoint toIUvPolyTy) rfl := by
  apply (toExtIdPb'_flip toIUvPolyTy).hom_ext
  · rw [IsPullback.lift_fst]
    simp [UnstructuredUniverse.PolymorphicIdIntro.reflInst]
  · rw [IsPullback.lift_snd]
    apply (U1.disp_pullback _).hom_ext
    · simp only [Category.assoc]
      rw [(U1.disp_pullback _).lift_fst, IdIntro.comparison_comp_var]
      dsimp only [IdIntro.ofUnstructured]
      rw [ofYoneda_comp_left]
      simp [IdIntro.ofUnstructured.reflApp, UnstructuredUniverse.PolymorphicIdIntro.reflInst]
    · apply (U0.disp_pullback _).hom_ext
      · simp [UnstructuredUniverse.PolymorphicIdIntro.reflInst]
      · simp [UnstructuredUniverse.PolymorphicIdIntro.reflInst]

variable {toIUvPolyTy} {toUvPolyIdTm}

include toUvPolyIdTm_uvPolyIdTp in
lemma fst_eq_fst :
    UvPoly.Equiv.fst toUvPolyIdTm = endpoint toIUvPolyTy := by
  calc UvPoly.Equiv.fst toUvPolyIdTm
    _ = UvPoly.Equiv.fst (toUvPolyIdTm ≫ (UvPoly.id R U0.Tm).functor.map U2.tp) := by
      rw [UvPoly.Equiv.fst_comp_right]
    _ = UvPoly.Equiv.fst
          (toIUvPolyTy ≫ (IdIntro.ofUnstructured ii).verticalNatTrans.app U2.Ty) := by
      rw [toUvPolyIdTm_uvPolyIdTp]
    _ = endpoint toIUvPolyTy := by
      dsimp only [IdIntro.verticalNatTrans]
      rw [UvPoly.fst_verticalNatTrans_app]

include toUvPolyIdTm_uvPolyIdTp in
lemma reflCase_tp : reflCase toUvPolyIdTm ≫ U2.tp =
    ii.reflInst (endpoint toIUvPolyTy) rfl ≫ motive toIUvPolyTy := by
  dsimp [reflCase, motive]
  rw! [← UvPoly.Equiv.snd'_comp_right, toUvPolyIdTm_uvPolyIdTp]
  dsimp only [IdIntro.verticalNatTrans]
  rw [UvPoly.snd'_verticalNatTrans_app
    (UvPoly.id R U0.Tm) (IdIntro.ofUnstructured ii).iUvPoly
    (IdIntro.ofUnstructured ii).comparison (by simp) U2.Ty toIUvPolyTy
    (toExtIdPb'_flip toIUvPolyTy)
    (by rw! [fst_eq_fst toUvPolyIdTm_uvPolyIdTp]; exact toUnstructured.idPb U0 _)]
  rw! [fst_eq_fst toUvPolyIdTm_uvPolyIdTp]
  rw [lift_comparison_eq_reflInst toIUvPolyTy]

def j : ii.motiveCtx (endpoint toIUvPolyTy) rfl ⟶ U2.Tm :=
  ie.jElim (endpoint toIUvPolyTy) rfl (motive toIUvPolyTy) (reflCase toUvPolyIdTm)
    (reflCase_tp toUvPolyIdTm_uvPolyIdTp)

@[inherit_doc endpoint]
def lift : Γ ⟶ (IdIntro.ofUnstructured ii).iUvPoly.functor.obj U2.Tm :=
  UvPoly.Equiv.mk' (endpoint toIUvPolyTy)
    (toExtIdPb'_flip toIUvPolyTy) (j ie toUvPolyIdTm_uvPolyIdTp)

lemma lift_fst' :
    lift ie toUvPolyIdTm_uvPolyIdTp ≫
      (IdIntro.ofUnstructured ii).verticalNatTrans.app U2.Tm = toUvPolyIdTm := by
  dsimp only [lift, IdIntro.verticalNatTrans]
  rw [UvPoly.mk'_comp_verticalNatTrans_app (UvPoly.id R U0.Tm)
    (IdIntro.ofUnstructured ii).iUvPoly (IdIntro.ofUnstructured ii).comparison
    (by simp) U2.Tm (endpoint toIUvPolyTy) (toExtIdPb'_flip toIUvPolyTy)
    (j ie toUvPolyIdTm_uvPolyIdTp) (toUnstructured.idPb U0 (endpoint toIUvPolyTy))]
  refine UvPoly.Equiv.ext'
    (by rw [UvPoly.Equiv.fst_mk']; exact toUnstructured.idPb U0 _) ?_ ?_
  · rw [UvPoly.Equiv.fst_mk', fst_eq_fst toUvPolyIdTm_uvPolyIdTp]
  · rw! [UvPoly.Equiv.snd'_mk']
    rw [lift_comparison_eq_reflInst]
    dsimp [j]
    rw [ie.reflSubst_jElim]
    dsimp [reflCase]
    have hfst := fst_eq_fst toUvPolyIdTm_uvPolyIdTp
    rw! (castMode := .all) [hfst]
    rfl

lemma lift_snd' :
    lift ie toUvPolyIdTm_uvPolyIdTp ≫
      (IdIntro.ofUnstructured ii).iUvPoly.functor.map U2.tp = toIUvPolyTy := by
  dsimp only [lift]
  rw [UvPoly.Equiv.mk'_comp_right]
  refine UvPoly.Equiv.ext'
    (by rw [UvPoly.Equiv.fst_mk']; exact toExtIdPb'_flip toIUvPolyTy) ?_ ?_
  · simp [endpoint]
  · rw [UvPoly.Equiv.snd'_mk']
    dsimp [j]
    rw [ie.jElim_tp]
    rfl

variable (toIUvPolyTy) (toUvPolyIdTm)

lemma endpoint_comp_left {Δ : Ctx} (σ : Δ ⟶ Γ) :
    endpoint (σ ≫ toIUvPolyTy) = σ ≫ endpoint toIUvPolyTy :=
  UvPoly.Equiv.fst_comp_left _ _

lemma comp_reflCase {Δ : Ctx} (σ : Δ ⟶ Γ) :
    reflCase (σ ≫ toUvPolyIdTm) = σ ≫ reflCase toUvPolyIdTm := by
  dsimp only [reflCase]
  rw! [UvPoly.Equiv.snd'_comp_left toUvPolyIdTm
    (toUnstructured.idPb U0 (UvPoly.Equiv.fst toUvPolyIdTm)) σ
    (by
      rw [← UvPoly.Equiv.fst_comp_left]
      exact toUnstructured.idPb U0 _)]
  congr 1
  apply (toUnstructured.idPb U0 (UvPoly.Equiv.fst toUvPolyIdTm)).hom_ext
  · rw [IsPullback.lift_fst]; simp
  · rw [IsPullback.lift_snd]; simp [UvPoly.Equiv.fst_comp_left]

private lemma motiveSubst_eq_lift_aux {Δ : Ctx} (σ : Δ ⟶ Γ) (a' : Δ ⟶ U0.Tm)
    (ha' : a' = σ ≫ endpoint toIUvPolyTy)
    (toExtId' : ii.motiveCtx a' rfl ⟶ U1.ext (IdIntro.ofUnstructured ii).Id)
    (h1 : toExtId' ≫ U1.var _ = U1.var _)
    (h2 : toExtId' ≫ U1.disp _ ≫ U0.var U0.tp = U1.disp _ ≫ U0.var (a' ≫ U0.tp))
    (h3 : toExtId' ≫ U1.disp _ ≫ U0.disp U0.tp = U1.disp _ ≫ U0.disp _ ≫ a') :
    (toExtIdPb'_flip toIUvPolyTy).lift (U1.disp _ ≫ U0.disp _ ≫ σ) toExtId'
      (by simp [Category.assoc, h3, ha']) =
    eqToHom (by rw [ha']) ≫
      ii.motiveSubst σ (endpoint toIUvPolyTy) rfl (Category.assoc _ _ _) := by
  subst ha'
  simp only [eqToHom_refl, Category.id_comp]
  apply (toExtIdPb'_flip toIUvPolyTy).hom_ext
  · rw [IsPullback.lift_fst]
    simp [PolymorphicIdIntro.motiveSubst, substWk_disp_assoc]
  · rw [IsPullback.lift_snd]
    apply (U1.disp_pullback _).hom_ext
    · simp [h1, PolymorphicIdIntro.motiveSubst]
    · apply (U0.disp_pullback _).hom_ext
      · simp [h2, PolymorphicIdIntro.motiveSubst]
      · simp [h3, PolymorphicIdIntro.motiveSubst, substWk_disp_assoc]

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
private lemma motiveSubst_congr {Δ : Ctx} (σ : Δ ⟶ Γ) {a : Γ ⟶ U0.Tm}
    {σA1 σA2 : Δ ⟶ U0.Ty} (hσA : σA1 = σA2)
    (eq1 : σA1 = σ ≫ (a ≫ U0.tp)) (eq2 : σA2 = σ ≫ (a ≫ U0.tp)) :
    ii.motiveSubst σ a rfl eq1 =
      eqToHom (by subst hσA; rfl) ≫ ii.motiveSubst σ a rfl eq2 := by
  subst hσA
  simp

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
private lemma motiveCtx_eq {Δ : Ctx} {a1 a2 : Δ ⟶ U0.Tm} (ha : a1 = a2)
    {A1 A2 : Δ ⟶ U0.Ty} (hA : A1 = A2)
    (h1 : a1 ≫ U0.tp = A1) (h2 : a2 ≫ U0.tp = A2) :
    ii.motiveCtx a1 h1 = ii.motiveCtx a2 h2 := by
  subst ha hA
  rfl

lemma motiveSubst_eq_lift {Δ : Ctx} (σ : Δ ⟶ Γ) :
    (toExtIdPb'_flip toIUvPolyTy).lift (U1.disp _ ≫ U0.disp _ ≫ σ)
      (toExtId (σ ≫ toIUvPolyTy)) (by simp [endpoint_comp_left]) =
    eqToHom (motiveCtx_eq (endpoint_comp_left toIUvPolyTy σ)
        (by rw [endpoint_comp_left, Category.assoc]) rfl (by simp)) ≫
      ii.motiveSubst σ (endpoint toIUvPolyTy) rfl rfl := by
  rw [motiveSubst_eq_lift_aux toIUvPolyTy σ (endpoint (σ ≫ toIUvPolyTy))
    (endpoint_comp_left toIUvPolyTy σ) (toExtId (σ ≫ toIUvPolyTy))
    (by simp) (by simp) (by simp)]
  rw [motiveSubst_congr σ (Category.assoc σ (endpoint toIUvPolyTy) U0.tp)
    (Category.assoc _ _ _) rfl]
  simp [← Category.assoc]

lemma comp_motive {Δ : Ctx} (σ : Δ ⟶ Γ) :
    motive (σ ≫ toIUvPolyTy) =
      eqToHom (motiveCtx_eq (endpoint_comp_left toIUvPolyTy σ)
          (by rw [endpoint_comp_left, Category.assoc]) rfl (by simp)) ≫
        ii.motiveSubst σ (endpoint toIUvPolyTy) rfl rfl ≫ motive toIUvPolyTy := by
  dsimp only [motive]
  rw [UvPoly.Equiv.snd'_comp_left toIUvPolyTy (toExtIdPb'_flip toIUvPolyTy) σ
    (by rw [← UvPoly.Equiv.fst_comp_left]; exact toExtIdPb'_flip (σ ≫ toIUvPolyTy))]
  simp only [Category.assoc]
  rw [motiveSubst_eq_lift, Category.assoc]

omit [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R] in
private lemma jElim_congr {Δ : Ctx} (a1 a2 : Δ ⟶ U0.Tm) (ha : a1 = a2)
    {A1 A2 : Δ ⟶ U0.Ty} (hA : A1 = A2)
    (a1_tp : a1 ≫ U0.tp = A1) (a2_tp : a2 ≫ U0.tp = A2)
    (C1 : ii.motiveCtx a1 a1_tp ⟶ U2.Ty) (C2 : ii.motiveCtx a2 a2_tp ⟶ U2.Ty)
    (hC : C1 = eqToHom (motiveCtx_eq ha hA a1_tp a2_tp) ≫ C2)
    (c1 c2 : Δ ⟶ U2.Tm) (hc : c1 = c2)
    (hc1 : c1 ≫ U2.tp = ii.reflInst a1 a1_tp ≫ C1)
    (hc2 : c2 ≫ U2.tp = ii.reflInst a2 a2_tp ≫ C2) :
    ie.jElim a1 a1_tp C1 c1 hc1 =
      eqToHom (motiveCtx_eq ha hA a1_tp a2_tp) ≫ ie.jElim a2 a2_tp C2 c2 hc2 := by
  subst ha hA hc hC
  simp

lemma comp_lift {Δ : Ctx} (σ : Δ ⟶ Γ) :
    σ ≫ lift ie toUvPolyIdTm_uvPolyIdTp =
      lift ie (toUvPolyIdTm := σ ≫ toUvPolyIdTm) (toIUvPolyTy := σ ≫ toIUvPolyTy)
        (by simp [toUvPolyIdTm_uvPolyIdTp]) := by
  dsimp only [lift]
  rw [UvPoly.Equiv.mk'_comp_left (endpoint toIUvPolyTy) (toExtIdPb'_flip toIUvPolyTy)
    (j ie toUvPolyIdTm_uvPolyIdTp) σ (endpoint (σ ≫ toIUvPolyTy))
    (endpoint_comp_left toIUvPolyTy σ).symm (toExtIdPb'_flip (σ ≫ toIUvPolyTy))]
  congr 1
  dsimp only [j]
  simp only [Category.assoc]
  rw [motiveSubst_eq_lift, Category.assoc]
  have h := ie.jElim_comp σ (endpoint toIUvPolyTy) rfl (motive toIUvPolyTy)
    (reflCase toUvPolyIdTm) (reflCase_tp toUvPolyIdTm_uvPolyIdTp)
  rw [← h]
  have htp :
      (σ ≫ toUvPolyIdTm) ≫ (UvPoly.id R U0.Tm).functor.map U2.tp =
      (σ ≫ toIUvPolyTy) ≫ (IdIntro.ofUnstructured ii).verticalNatTrans.app U2.Ty := by
    simp [toUvPolyIdTm_uvPolyIdTp]
  exact (jElim_congr ie (endpoint (σ ≫ toIUvPolyTy)) (σ ≫ endpoint toIUvPolyTy)
    (endpoint_comp_left toIUvPolyTy σ)
    (by rw [endpoint_comp_left, Category.assoc])
    rfl (by simp)
    (motive (σ ≫ toIUvPolyTy))
    (ii.motiveSubst σ (endpoint toIUvPolyTy) rfl rfl ≫ motive toIUvPolyTy)
    (comp_motive toIUvPolyTy σ)
    (reflCase (σ ≫ toUvPolyIdTm)) (σ ≫ reflCase toUvPolyIdTm)
    (comp_reflCase toUvPolyIdTm σ)
    (reflCase_tp htp)
    (by
      rw [Category.assoc, reflCase_tp toUvPolyIdTm_uvPolyIdTp]
      exact (PolymorphicIdIntro.reflInst_comp_motiveSubst_assoc
        (i := ii) σ (endpoint toIUvPolyTy) rfl rfl (motive toIUvPolyTy)).symm)).symm

end ofUnstructured

open ofUnstructured

/-- Construct a structured `Id` from an unstructured `PolymorphicIdElim`. -/
def ofUnstructured : Id (IdIntro.ofUnstructured ii) U2 where
  weakPullback :=
  { w := by simp only [NatTrans.naturality]
    lift _ _ toUvPolyIdTm_uvPolyIdTp := lift ie toUvPolyIdTm_uvPolyIdTp
    lift_fst' _ _ toUvPolyIdTm_uvPolyIdTp := lift_fst' ie toUvPolyIdTm_uvPolyIdTp
    lift_snd' _ _ toUvPolyIdTm_uvPolyIdTp := lift_snd' ie toUvPolyIdTm_uvPolyIdTp }

private lemma ofUnstructured_lift {Γ : Ctx}
    (toUvPolyIdTm : Γ ⟶ (UvPoly.id R U0.Tm).functor.obj U2.Tm)
    (toIUvPolyTy : Γ ⟶ (IdIntro.ofUnstructured ii).iUvPoly.functor.obj U2.Ty)
    (h : toUvPolyIdTm ≫ (UvPoly.id R U0.Tm).functor.map U2.tp =
      toIUvPolyTy ≫ (IdIntro.ofUnstructured ii).verticalNatTrans.app U2.Ty) :
    (Id.ofUnstructured ie).weakPullback.lift toUvPolyIdTm toIUvPolyTy h =
      lift ie h :=
  rfl

instance : (Id.ofUnstructured ie).IsCoherent where
  isCoherent :=
  { comp_left := by
      intro Γ Δ σ toUvPolyIdTm toIUvPolyTy hrC toUvPolyIdTm' toIUvPolyTy' σ_a σ_b
      subst σ_a σ_b
      simp only [ofUnstructured_lift]
      exact comp_lift ie (toUvPolyIdTm := toUvPolyIdTm) (toIUvPolyTy := toIUvPolyTy) hrC σ }

end Id

end

end StructuredUniverse

end Model

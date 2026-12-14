import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import HoTTLean.Model.Structured.StructuredUniverse
import HoTTLean.Model.Unstructured.UHom

/-!
# Morphisms of structured universes and Russell-universe embeddings

This file defines homomorphisms `Model.StructuredUniverse.Hom`, Russell universe
embeddings `Model.StructuredUniverse.UHom`, sequences of structured universes
`Model.StructuredUniverse.UHomSeq`, and their `PiSeq`, `SigSeq`, and `IdSeq`
interfaces in a π-clan, together with projections to and from `Model.UnstructuredUniverse`.
-/

universe v u

noncomputable section

open CategoryTheory Limits Opposite ChosenTerminal

namespace Model

namespace StructuredUniverse

variable {Ctx : Type u} [Category.{v} Ctx] {R : MorphismProperty Ctx}

/-- A morphism of structured universes `M` and `N` in `(Ctx, R)`
is a cartesian square between their display maps `M.tp` and `N.tp`. -/
structure Hom (M N : StructuredUniverse R) where
  mapTm : M.Tm ⟶ N.Tm
  mapTy : M.Ty ⟶ N.Ty
  pb : IsPullback mapTm M.tp N.tp mapTy

/-- Forget the `MorphismProperty R` witness of a structured `Hom`. -/
def Hom.toUnstructured {M N : StructuredUniverse R} (h : Hom M N) :
    UnstructuredUniverse.Hom M.toUnstructuredUniverse N.toUnstructuredUniverse where
  mapTm := h.mapTm
  mapTy := h.mapTy
  pb := h.pb

/-- Lift an unstructured `Hom` between structured universes to a structured `Hom`. -/
def Hom.ofUnstructured {M N : StructuredUniverse R}
    (h : UnstructuredUniverse.Hom M.toUnstructuredUniverse N.toUnstructuredUniverse) :
    Hom M N where
  mapTm := h.mapTm
  mapTy := h.mapTy
  pb := h.pb

def Hom.id (M : StructuredUniverse R) : Hom M M where
  mapTm := 𝟙 _
  mapTy := 𝟙 _
  pb := IsPullback.of_id_fst

def Hom.comp {M N O : StructuredUniverse R} (α : Hom M N) (β : Hom N O) : Hom M O where
  mapTm := α.mapTm ≫ β.mapTm
  mapTy := α.mapTy ≫ β.mapTy
  pb := α.pb.paste_horiz β.pb

@[simp]
theorem Hom.comp_assoc {M N O P : StructuredUniverse R}
    (α : Hom M N) (β : Hom N O) (γ : Hom O P) :
    comp (comp α β) γ = comp α (comp β γ) := by
  simp [comp]

@[simp]
def Hom.extIsoExt {M N : StructuredUniverse R} (h : Hom M N) {Γ : Ctx} (A : Γ ⟶ M.Ty) :
    N.ext (A ≫ h.mapTy) ≅ M.ext A :=
  IsPullback.isoIsPullback N.Tm Γ (N.disp_pullback (A ≫ h.mapTy))
    (IsPullback.paste_horiz (M.disp_pullback A) h.pb)

section

variable {M N : StructuredUniverse R} (α : Hom M N) {Γ Δ : Ctx} {σ : Δ ⟶ Γ}
  (A : Γ ⟶ M.Ty) {σA : Δ ⟶ M.Ty} (eq : σ ≫ A = σA)

def Hom.extCompMapTyIsoExt : N.ext (A ≫ α.mapTy) ≅ M.ext A :=
  (N.disp_pullback (A ≫ α.mapTy)).isoIsPullback _ _
    (IsPullback.paste_horiz (M.disp_pullback A) α.pb)

lemma Hom.extCompMapTyIsoExt_hom_comp_substWk :
    (α.extCompMapTyIsoExt σA).hom ≫ M.substWk σ A σA eq =
      N.substWk σ (A ≫ α.mapTy) (σA ≫ α.mapTy) (by simp [← eq]) ≫
        (α.extCompMapTyIsoExt A).hom := by
  apply (M.disp_pullback ..).hom_ext
  · apply α.pb.hom_ext
    · simp [extCompMapTyIsoExt]
    · simp [eq, extCompMapTyIsoExt]
  · simp [extCompMapTyIsoExt]

end

section

variable [R.IsStableUnderBaseChange] [R.HasPullbacks]

/-- Morphism into the structured universe `M` from the pullback of `M` along a type. -/
protected def pullbackHom (M : StructuredUniverse R) {Γ : Ctx} (A : Γ ⟶ M.Ty) :
    Hom (M.pullback A) M where
  mapTm := M.var A
  mapTy := A
  pb := M.disp_pullback A

/-- Given `M : StructuredUniverse R`, a semantic type `A : Γ ⟶ M.Ty`,
and a substitution `σ : Δ ⟶ Γ`, construct a `Hom` for the substitution `A[σ]`. -/
def Hom.subst (M : StructuredUniverse R) {Γ Δ : Ctx} (A : Γ ⟶ M.Ty) (σ : Δ ⟶ Γ) :
    Hom (M.pullback (σ ≫ A)) (M.pullback A) :=
  let Aσ := σ ≫ A
  { mapTm :=
      (M.disp_pullback A).lift (M.var Aσ) (M.disp Aσ ≫ σ)
        (by exact (M.disp_pullback Aσ).w.trans (Category.assoc _ _ _).symm)
    mapTy := σ
    pb := by
      change IsPullback _ (M.disp Aσ) (M.disp A) σ
      exact IsPullback.of_right' (M.disp_pullback Aσ) (M.disp_pullback A) }

end

section

variable [R.HasPullbacks] [R.IsStableUnderBaseChange] [ChosenTerminal Ctx] [R.HasObjects]
  [R.IsMultiplicative] [R.HasPushforwards R] [R.IsStableUnderPushforwards R]

/-- The cartesian natural transformation `M.Ptp ⟶ N.Ptp` induced by a universe morphism
`h : Hom M N`. -/
def Hom.cartesianNatTrans {M N : StructuredUniverse R} (h : Hom M N) : M.Ptp ⟶ N.Ptp :=
  M.uvPolyTp.cartesianNatTrans N.uvPolyTp h.mapTy h.mapTm h.pb

@[reassoc]
theorem Hom.mk_comp_cartesianNatTrans {M N : StructuredUniverse R} (h : Hom M N)
    {Γ X : Ctx} (A : Γ ⟶ M.Ty) (B : M.ext A ⟶ X) :
    PtpEquiv.mk M A B ≫ h.cartesianNatTrans.app X =
      PtpEquiv.mk N (A ≫ h.mapTy) ((h.extIsoExt A).hom ≫ B) := by
  dsimp only [PtpEquiv.mk, Hom.cartesianNatTrans]
  have hp : IsPullback M.uvPolyTp.p h.mapTm h.mapTy N.uvPolyTp.p := h.pb.flip
  have h1 := UvPoly.Equiv.mk'_comp_cartesianNatTrans_app (P := M.uvPolyTp) (P' := N.uvPolyTp)
    A (M.ext A) (M.disp A) (M.var A) (M.disp_pullback_uvPolyTp A) B h.mapTm h.mapTy hp
  refine h1.trans ?_
  have hpb : IsPullback (M.disp A) (M.var A ≫ h.mapTm) (A ≫ h.mapTy) N.uvPolyTp.p :=
    (M.disp_pullback_uvPolyTp A).paste_vert hp
  rw [UvPoly.Equiv.mk'_eq_mk' (P := N.uvPolyTp) (A ≫ h.mapTy) hpb B
    (N.disp_pullback_uvPolyTp (A ≫ h.mapTy))]
  congr 2
  apply hpb.hom_ext <;> simp

/-- Construct polymorphic Π-type structure from monomorphic Π-type structure on `U2`
along homomorphisms `l0 : Hom U0 U2` and `l1 : Hom U1 U2`. -/
@[instance_reducible]
def PolymorphicPi.ofMonomorphic {U0 U1 U2 : StructuredUniverse R}
    (P : StructuredUniverse.Pi U2) (l0 : Hom U0 U2) (l1 : Hom U1 U2) :
    PolymorphicPi U0 U1 U2 where
  Pi := l0.cartesianNatTrans.app U1.Ty ≫ U2.Ptp.map l1.mapTy ≫ P.Pi
  lam := l0.cartesianNatTrans.app U1.Tm ≫ U2.Ptp.map l1.mapTm ≫ P.lam
  Pi_pullback := by
    have p1 : NatTrans.IsCartesian l0.cartesianNatTrans := by
      dsimp only [Hom.cartesianNatTrans]
      apply UvPoly.isCartesian_cartesianNatTrans
    have hp1 := (p1 U1.tp).flip
    have pbB := UvPoly.preservesPullbacks U2.uvPolyTp _ _ _ _ l1.pb
    exact hp1.paste_horiz (pbB.paste_horiz P.Pi_pullback)

/-- Construct polymorphic Σ-type structure from monomorphic Σ-type structure on `U2`
along homomorphisms `l0 : Hom U0 U2` and `l1 : Hom U1 U2`. -/
@[instance_reducible]
def PolymorphicSigma.ofMonomorphic {U0 U1 U2 : StructuredUniverse R}
    (S : StructuredUniverse.Sigma U2) (l0 : Hom U0 U2) (l1 : Hom U1 U2) :
    PolymorphicSigma U0 U1 U2 where
  Sig := (l0.cartesianNatTrans.app U1.Ty ≫ U2.Ptp.map l1.mapTy) ≫ S.Sig
  pair :=
    UvPoly.compDomMap (P := U0.uvPolyTp) (Q := U1.uvPolyTp)
      (P' := U2.uvPolyTp) (Q' := U2.uvPolyTp)
      l0.mapTm l1.mapTm l0.mapTy l1.mapTy l0.pb.flip l1.pb.flip ≫ S.pair
  Sig_pullback :=
    (UvPoly.compDomMap_isPullback (P := U0.uvPolyTp) (Q := U1.uvPolyTp)
      (P' := U2.uvPolyTp) (Q' := U2.uvPolyTp)
      l0.mapTm l1.mapTm l0.mapTy l1.mapTy l0.pb.flip l1.pb.flip).paste_horiz S.Sig_pullback

end

section

variable [ChosenTerminal Ctx]

/-- A Russell universe embedding is a hom of structured universes `M ⟶ N`
such that types in `M` correspond to terms of a universe `U` in `N`. -/
structure UHom (M N : StructuredUniverse R) extends Hom M N where
  U : (𝟭_ Ctx) ⟶ N.Ty
  asTm : M.Ty ⟶ N.Tm
  U_pb : IsPullback asTm (isTerminal.from M.Ty) N.tp U

/-- Forget the `MorphismProperty R` witness of a structured `UHom`. -/
def UHom.toUnstructured {M N : StructuredUniverse R} (α : UHom M N) :
    UnstructuredUniverse.UHom M.toUnstructuredUniverse N.toUnstructuredUniverse where
  __ := α.toHom.toUnstructured
  U := α.U
  asTm := α.asTm
  U_pb := α.U_pb

/-- Lift an unstructured `UHom` between structured universes to a structured `UHom`. -/
def UHom.ofUnstructured {M N : StructuredUniverse R}
    (α : UnstructuredUniverse.UHom M.toUnstructuredUniverse N.toUnstructuredUniverse) :
    UHom M N where
  __ := Hom.ofUnstructured α.toHom
  U := α.U
  asTm := α.asTm
  U_pb := α.U_pb

def UHom.ofTyIsoExt {M N : StructuredUniverse R}
    (H : Hom M N) {U : (𝟭_ Ctx) ⟶ N.Ty} (i : M.Ty ≅ N.ext U) :
    UHom M N where
  __ := H
  U := U
  asTm := i.hom ≫ N.var U
  U_pb := by
    convert IsPullback.of_iso_isPullback (N.disp_pullback _) i
    apply isTerminal.hom_ext

def UHom.comp {M N O : StructuredUniverse R} (α : UHom M N) (β : UHom N O) : UHom M O where
  __ := Hom.comp α.toHom β.toHom
  U := α.U ≫ β.mapTy
  asTm := α.asTm ≫ β.mapTm
  U_pb := α.U_pb.paste_horiz β.pb

@[simp]
theorem UHom.comp_assoc {M N O P : StructuredUniverse R}
    (α : UHom M N) (β : UHom N O) (γ : UHom O P) :
    comp (comp α β) γ = comp α (comp β γ) := by
  simp [comp, Hom.comp]

def UHom.wkU {M N : StructuredUniverse R} (Γ : Ctx) (α : UHom M N) : Γ ⟶ N.Ty :=
  isTerminal.from Γ ≫ α.U

@[reassoc (attr := simp)]
theorem UHom.comp_wkU {M N : StructuredUniverse R} {Δ Γ : Ctx}
    (α : UHom M N) (f : Δ ⟶ Γ) :
    f ≫ α.wkU Γ = α.wkU Δ := by
  simp [wkU]

/-- Construct a `UHom` into a structured universe with a Tarski universe. -/
def UHom.ofTarskiU [R.IsStableUnderBaseChange] [R.HasPullbacks]
    (M : StructuredUniverse R) (U : (𝟭_ Ctx) ⟶ M.Ty) (El : M.ext U ⟶ M.Ty) :
    UHom (M.pullback El) M where
  __ := M.pullbackHom El
  U
  asTm := M.var U
  U_pb := by
    change IsPullback (M.var U) (isTerminal.from (M.ext U)) M.tp U
    convert M.disp_pullback U using 1
    exact isTerminal.hom_ext _ _

/-! ## Universe embeddings -/

variable (R) in
/-- A sequence of Russell universe embeddings in `(Ctx, R)`. -/
structure UHomSeq where
  /-- Number of embeddings in the sequence,
  or one less than the number of universes in the sequence. -/
  length : Nat
  objs (i : Nat) (h : i < length + 1) : StructuredUniverse R
  homSucc' (i : Nat) (h : i < length) : UHom (objs i <| by omega) (objs (i + 1) <| by omega)

namespace UHomSeq

variable (s : UHomSeq R)

instance : GetElem (UHomSeq R) Nat (StructuredUniverse R) (fun s i => i < s.length + 1) where
  getElem s i h := s.objs i h

/-- Forget the `MorphismProperty R` witnesses along a `UHomSeq R`. -/
def toUnstructured : UnstructuredUniverse.UHomSeq Ctx where
  length := s.length
  objs i h := (s.objs i h).toUnstructuredUniverse
  homSucc' i h := (s.homSucc' i h).toUnstructured

@[simp]
theorem toUnstructured_length : s.toUnstructured.length = s.length := rfl

def homSucc (i : Nat) (h : i < s.length := by get_elem_tactic) : UHom s[i] s[i + 1] :=
  s.homSucc' i h

/-- Composition of embeddings between `i` and `j` in the chain. -/
def hom (s : UHomSeq R) (i j : Nat) (ij : i < j := by omega)
    (jlen : j < s.length + 1 := by get_elem_tactic) : UHom s[i] s[j] :=
  if h : i + 1 = j then
    h ▸ s.homSucc i
  else
    (s.homSucc i).comp <| s.hom (i + 1) j
termination_by s.length - i

theorem hom_comp_trans (s : UHomSeq R) (i j k : Nat) (ij : i < j) (jk : j < k)
    (klen : k < s.length + 1) :
    (s.hom i j ij).comp (s.hom j k jk) = s.hom i k (ij.trans jk) := by
  conv_rhs => unfold hom
  conv in s.hom i j _ => unfold hom
  split_ifs
  all_goals try omega
  · rename_i h _
    cases h
    simp
  · rw [UHom.comp_assoc, hom_comp_trans]
termination_by s.length - i

def homOfLe (i j : Nat) (ij : i ≤ j := by omega)
    (jlen : j < s.length + 1 := by get_elem_tactic) : Hom s[i] s[j] :=
  if h : i = j then h ▸ Hom.id s[i]
  else
    (s.hom i j (by omega) _).toHom

theorem toUnstructured_homSucc (i : Nat) (h : i < s.length := by get_elem_tactic) :
    s.toUnstructured.homSucc i h = (s.homSucc i h).toUnstructured := rfl

theorem toUnstructured_hom (i j : Nat) (ij : i < j := by omega)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    s.toUnstructured.hom i j ij jlen = (s.hom i j ij jlen).toUnstructured := by
  rw [UnstructuredUniverse.UHomSeq.hom.eq_1 s.toUnstructured i j ij jlen]
  rw [hom.eq_1 s i j ij jlen]
  split_ifs with h
  · subst h
    rfl
  · rw [toUnstructured_hom (i + 1) j (by omega) jlen]
    rfl
termination_by s.length - i

theorem toUnstructured_homOfLe (i j : Nat) (ij : i ≤ j := by omega)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    s.toUnstructured.homOfLe i j ij jlen = (s.homOfLe i j ij jlen).toUnstructured := by
  dsimp only [UnstructuredUniverse.UHomSeq.homOfLe, homOfLe]
  split_ifs with h
  · subst h
    rfl
  · rw [toUnstructured_hom s i j (by omega) jlen]
    rfl

/-- For `i ≤ j` and a term `t` at level `j`,
if the type of `t` is lifted from level `i`,
then `t` is a lift of a term at level `i`. -/
def unlift (i j) (ij : i ≤ j := by omega) (jlen : j < s.length + 1 := by get_elem_tactic)
    {Γ : Ctx} (A : Γ ⟶ (s[i]'(ij.trans_lt jlen)).Ty) (t : Γ ⟶ s[j].Tm)
    (eq : t ≫ s[j].tp = A ≫ (s.homOfLe i j).mapTy) :
    Γ ⟶ (s[i]'(ij.trans_lt jlen)).Tm :=
  (s.homOfLe i j).pb.lift t A eq

@[simp]
theorem unlift_tp {i j ij jlen Γ A}
    {t : Γ ⟶ _} (eq : t ≫ s[j].tp = A ≫ (s.homOfLe i j).mapTy) :
    s.unlift i j ij jlen A t eq ≫ (s[i]'(ij.trans_lt jlen)).tp = A := by
  simp [unlift]

@[simp]
theorem unlift_lift {i j ij jlen Γ A}
    {t : Γ ⟶ _} (eq : t ≫ s[j].tp = A ≫ (s.homOfLe i j).mapTy) :
    s.unlift i j ij jlen A t eq ≫ (s.homOfLe i j).mapTm = t := by
  simp [unlift]

def unliftVar (i j) (ij : i ≤ j := by omega) (jlen : j < s.length + 1 := by get_elem_tactic)
    {Γ : Ctx} (A : Γ ⟶ (s[i]'(ij.trans_lt jlen)).Ty)
    {A' : Γ ⟶ s[j].Ty} (eq : A ≫ (s.homOfLe i j).mapTy = A') :
    s[j].ext A' ⟶ (s[i]'(ij.trans_lt jlen)).Tm :=
  s.unlift i j ij jlen (s[j].disp _ ≫ A) (s[j].var _) (by simp [eq])

@[simp]
theorem unliftVar_tp {i j ij jlen Γ A} {A' : Γ ⟶ s[j].Ty}
    (eq : A ≫ (s.homOfLe i j).mapTy = A') :
    s.unliftVar i j ij jlen A eq ≫ (s[i]'(ij.trans_lt jlen)).tp = s[j].disp _ ≫ A := by
  simp [unliftVar]

theorem substCons_unliftVar {i j ij jlen Γ A} {A' : Γ ⟶ s[j].Ty}
    {eq : A ≫ (s.homOfLe i j).mapTy = A'}
    {Δ : Ctx} {σ : Δ ⟶ Γ} {t : Δ ⟶ _}
    (t_tp : t ≫ (s[i]'(ij.trans_lt jlen)).tp = σ ≫ A) :
    s[j].substCons σ A' (t ≫ (s.homOfLe i j ij jlen).mapTm) (by
      simp [*]
      conv_lhs => rhs; apply (s.homOfLe i j).pb.w
      subst A'; rw [← Category.assoc, ← Category.assoc, ← t_tp])
      ≫ s.unliftVar i j ij jlen A eq = t := by
  simp [unlift, unliftVar]; apply (s.homOfLe i j).pb.hom_ext <;> simp [*]

/-- Convert a map into the `i`th type classifier into a term of the
`i+1`th term classifier, that is, a term of the `i`th universe. -/
def code {Γ : Ctx} {i : Nat} (s : UHomSeq R) (ilen : i < s.length) (A : Γ ⟶ s[i].Ty) :
    Γ ⟶ s[i + 1].Tm :=
  A ≫ (s.homSucc i).asTm

@[simp]
theorem code_tp {Γ : Ctx} {i : Nat} (s : UHomSeq R) (ilen : i < s.length) (A : Γ ⟶ s[i].Ty) :
    s.code ilen A ≫ s[i + 1].tp = (s.homSucc i).wkU Γ := by
  simp [code, (s.homSucc i).U_pb.w, UHom.wkU]

@[reassoc]
theorem comp_code {Δ Γ : Ctx} {i : Nat} (s : UHomSeq R) (ilen : i < s.length)
    (σ : Δ ⟶ Γ) (A : Γ ⟶ s[i].Ty) :
    σ ≫ s.code ilen A = s.code ilen (σ ≫ A) := by
  simp [code]

/-- Convert a term of the `i`th universe (a level `i+1` term) into
a map into the `i`th type classifier. -/
def el (s : UHomSeq R) {Γ : Ctx} {i : Nat} (ilen : i < s.length)
    (a : Γ ⟶ s[i + 1].Tm) (a_tp : a ≫ s[i + 1].tp = (s.homSucc i).wkU Γ) :
    Γ ⟶ s[i].Ty :=
  (s.homSucc i).U_pb.lift a (isTerminal.from Γ) (by rw [a_tp, UHom.wkU])

@[reassoc]
theorem comp_el (s : UHomSeq R) {Δ Γ : Ctx} {i : Nat} (ilen : i < s.length)
    (σ : Δ ⟶ Γ) (a : Γ ⟶ s[i + 1].Tm) (a_tp : a ≫ s[i + 1].tp = (s.homSucc i).wkU Γ) :
    σ ≫ s.el ilen a a_tp = s.el ilen (σ ≫ a) (by simp [a_tp]) :=
  (s.homSucc i).U_pb.hom_ext (by simp [el]) (by simp)

@[simp]
lemma el_code {Γ : Ctx} {i : Nat} (s : UHomSeq R) (ilen : i < s.length) (A : Γ ⟶ s[i].Ty) :
    el s ilen (code s ilen A) (code_tp _ _ _) = A :=
  (s.homSucc i).U_pb.hom_ext (by simp [el, code]) (by simp)

@[simp]
lemma code_el (s : UHomSeq R) {Γ : Ctx} {i : Nat} (ilen : i < s.length)
    (a : Γ ⟶ s[i + 1].Tm) (a_tp : a ≫ s[i + 1].tp = (s.homSucc i).wkU Γ) :
    code s ilen (el s ilen a a_tp) = a := by
  simp [code, el]

section Polynomial

variable [R.HasPullbacks] [R.IsStableUnderBaseChange] [R.HasObjects] [R.IsMultiplicative]
  [R.HasPushforwards R] [R.IsStableUnderPushforwards R]

/-- If `s` is a sequence of universe homomorphisms then for `i ≤ j` we get a polynomial endofunctor
natural transformation `s[i].Ptp ⟶ s[j].Ptp`. -/
def cartesianNatTrans (i j : Nat)
    (ij : i ≤ j := by get_elem_tactic) (jlen : j < s.length + 1 := by get_elem_tactic) :
    s[i].Ptp ⟶ s[j].Ptp :=
  (s.homOfLe i j).cartesianNatTrans

@[reassoc]
theorem mk_comp_cartesianNatTrans {i j ij jlen} {Γ X : Ctx} (A : Γ ⟶ s[i].Ty)
    (B : s[i].ext A ⟶ X) :
    PtpEquiv.mk s[i] A B ≫ (s.cartesianNatTrans i j).app X =
      PtpEquiv.mk s[j] (A ≫ (s.homOfLe i j).mapTy)
        (s[i].substCons (s[j].disp _) A (s.unliftVar i j ij jlen A rfl) (by simp) ≫ B) := by
  unfold cartesianNatTrans
  convert Hom.mk_comp_cartesianNatTrans _ _ _
  apply (IsPullback.paste_horiz (s[i].disp_pullback _) (s.homOfLe i j).pb).hom_ext
  · simp [unliftVar]
  · simp

theorem cartesianNatTrans_fstProj {i j ij jlen} {X : Ctx} :
    (s.cartesianNatTrans i j ij jlen).app X ≫ s[j].uvPolyTp.fstProj X =
      s[i].uvPolyTp.fstProj X ≫ (s.homOfLe i j ij jlen).mapTy := by
  unfold cartesianNatTrans
  apply UvPoly.cartesianNatTrans_fstProj

def cartesianNatTransTm (i0 i1 j0 j1 : Nat)
    (ii : i0 ≤ i1 := by get_elem_tactic) (ilen : i1 < s.length + 1 := by get_elem_tactic)
    (jj : j0 ≤ j1 := by get_elem_tactic) (jlen : j1 < s.length + 1 := by get_elem_tactic) :
    s[i0].Ptp.obj s[j0].Tm ⟶ s[i1].Ptp.obj s[j1].Tm :=
  (s.cartesianNatTrans i0 i1).app s[j0].Tm ≫ s[i1].Ptp.map (s.homOfLe j0 j1).mapTm

theorem mk_comp_cartesianNatTransTm {i0 i1 j0 j1 ii ilen jj jlen}
    {Γ : Ctx} (A : Γ ⟶ s[i0].Ty) (B : s[i0].ext A ⟶ s[j0].Tm) :
    PtpEquiv.mk s[i0] A B ≫ s.cartesianNatTransTm i0 i1 j0 j1 ii ilen jj jlen =
      PtpEquiv.mk s[i1] (A ≫ (s.homOfLe i0 i1).mapTy)
        (s[i0].substCons (s[i1].disp _) A (s.unliftVar i0 i1 ii ilen A rfl) (by simp) ≫
          B ≫ (s.homOfLe j0 j1).mapTm) := by
  simp [cartesianNatTransTm, mk_comp_cartesianNatTrans_assoc, PtpEquiv.mk_map]

theorem cartesianNatTransTm_fstProj {i0 i1 j0 j1 ii ilen jj jlen} :
    s.cartesianNatTransTm i0 i1 j0 j1 ii ilen jj jlen ≫ s[i1].uvPolyTp.fstProj s[j1].Tm =
      s[i0].uvPolyTp.fstProj s[j0].Tm ≫ (s.homOfLe i0 i1).mapTy := by
  let α := (s.cartesianNatTrans i0 i1 ii ilen).app s[j0].Tm
  let f := (s.homOfLe j0 j1 jj jlen).mapTm
  exact (Category.assoc α (s[i1].Ptp.map f) (s[i1].uvPolyTp.fstProj s[j1].Tm)).trans
    ((congrArg (fun k => α ≫ k) (UvPoly.map_fstProj s[i1].uvPolyTp f)).trans
      (s.cartesianNatTrans_fstProj (i := i0) (j := i1) (ij := ii) (jlen := ilen)
        (X := s[j0].Tm)))

def cartesianNatTransTy (i0 i1 j0 j1 : Nat)
    (i0len : i0 ≤ i1 := by get_elem_tactic) (i1len : i1 < s.length + 1 := by get_elem_tactic)
    (j0len : j0 ≤ j1 := by get_elem_tactic) (j1len : j1 < s.length + 1 := by get_elem_tactic) :
    s[i0].Ptp.obj s[j0].Ty ⟶ s[i1].Ptp.obj s[j1].Ty :=
  (s.cartesianNatTrans i0 i1).app s[j0].Ty ≫ s[i1].Ptp.map (s.homOfLe j0 j1).mapTy

theorem mk_comp_cartesianNatTransTy {i0 i1 j0 j1 ii ilen jj jlen}
    {Γ : Ctx} (A : Γ ⟶ s[i0].Ty) (B : s[i0].ext A ⟶ s[j0].Ty) :
    PtpEquiv.mk s[i0] A B ≫ s.cartesianNatTransTy i0 i1 j0 j1 ii ilen jj jlen =
      PtpEquiv.mk s[i1] (A ≫ (s.homOfLe i0 i1).mapTy)
        (s[i0].substCons (s[i1].disp _) A (s.unliftVar i0 i1 ii ilen A rfl) (by simp) ≫
          B ≫ (s.homOfLe j0 j1).mapTy) := by
  simp [cartesianNatTransTy, mk_comp_cartesianNatTrans_assoc, PtpEquiv.mk_map]

theorem cartesianNatTransTy_fstProj {i0 i1 j0 j1 ii ilen jj jlen} :
    s.cartesianNatTransTy i0 i1 j0 j1 ii ilen jj jlen ≫ s[i1].uvPolyTp.fstProj s[j1].Ty =
      s[i0].uvPolyTp.fstProj s[j0].Ty ≫ (s.homOfLe i0 i1).mapTy := by
  let α := (s.cartesianNatTrans i0 i1 ii ilen).app s[j0].Ty
  let f := (s.homOfLe j0 j1 jj jlen).mapTy
  exact (Category.assoc α (s[i1].Ptp.map f) (s[i1].uvPolyTp.fstProj s[j1].Ty)).trans
    ((congrArg (fun k => α ≫ k) (UvPoly.map_fstProj s[i1].uvPolyTp f)).trans
      (s.cartesianNatTrans_fstProj (i := i0) (j := i1) (ij := ii) (jlen := ilen)
        (X := s[j0].Ty)))

/-! ## Pi -/

/-- `Pi` and `lam` formers at the `max` of any two universes.
This interprets
```
Γ ⊢ᵢ A type  Γ.A ⊢ⱼ B type
--------------------------
Γ ⊢ₘₐₓ₍ᵢ,ⱼ₎ ΠA. B type
``` -/
class PiSeq (s : UHomSeq R) where
  polyPi (s) (i j : Nat)
    (ilen : i < s.length + 1 := by get_elem_tactic)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    PolymorphicPi s[i] s[j] s[max i j]

abbrev polyPi := @PiSeq.polyPi

@[instance_reducible]
def PiSeq.ofMonomorphic
    (nmPi : (i : Nat) → (ilen : i < s.length + 1 := by get_elem_tactic) →
      StructuredUniverse.Pi s[i]) :
    PiSeq s where
  polyPi i j _ _ :=
    PolymorphicPi.ofMonomorphic (nmPi (max i j)) (s.homOfLe _ _) (s.homOfLe _ _)

@[instance_reducible]
def PiSeq.ofUnstructured (P : UnstructuredUniverse.UHomSeq.PiSeq s.toUnstructured) :
    PiSeq s where
  polyPi i j ilen jlen := PolymorphicPi.ofUnstructured (P.polyPi i j ilen jlen)

@[instance_reducible]
instance PiSeq.toUnstructured [P : PiSeq s] :
    UnstructuredUniverse.UHomSeq.PiSeq s.toUnstructured where
  polyPi i j ilen jlen := (P.polyPi i j ilen jlen).toUnstructured

/-! ## Sigma -/

/-- `Sig` and `pair` formers at the `max` of any two universes. -/
class SigSeq (s : UHomSeq R) where
  polySig (s) (i j : Nat)
    (ilen : i < s.length + 1 := by get_elem_tactic)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    PolymorphicSigma s[i] s[j] s[max i j]

abbrev polySig := @SigSeq.polySig

@[instance_reducible]
def SigSeq.ofMonomorphic
    (nmSig : (i : Nat) → (ilen : i < s.length + 1 := by get_elem_tactic) →
      StructuredUniverse.Sigma s[i]) :
    SigSeq s where
  polySig i j _ _ :=
    PolymorphicSigma.ofMonomorphic (nmSig (max i j)) (s.homOfLe _ _) (s.homOfLe _ _)

@[instance_reducible]
def SigSeq.ofUnstructured (S : UnstructuredUniverse.UHomSeq.SigSeq s.toUnstructured) :
    SigSeq s where
  polySig i j ilen jlen := PolymorphicSigma.ofUnstructured (S.polySig i j ilen jlen)

@[instance_reducible]
instance SigSeq.toUnstructured [S : SigSeq s] :
    UnstructuredUniverse.UHomSeq.SigSeq s.toUnstructured where
  polySig i j ilen jlen := (S.polySig i j ilen jlen).toUnstructured

/-! ## Identity types -/

/-- `Id` and `refl` formers at any universe,
together with coherent identity elimination into any other universe. -/
class IdSeq (s : UHomSeq R) where
  idIntro (s) (i : Nat) (ilen : i < s.length + 1 := by get_elem_tactic) :
    IdIntro s[i] s[i]
  idElim (s) (i j : Nat)
    (ilen : i < s.length + 1 := by get_elem_tactic)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    Id (idIntro i) s[j]
  coherent (s) (i j : Nat)
    (ilen : i < s.length + 1 := by get_elem_tactic)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    (idElim i j ilen jlen).IsCoherent := by infer_instance

abbrev idIntro := @IdSeq.idIntro
abbrev idElim := @IdSeq.idElim

instance IdSeq.instIsCoherent [I : IdSeq s] (i j : Nat)
    (ilen : i < s.length + 1 := by get_elem_tactic)
    (jlen : j < s.length + 1 := by get_elem_tactic) :
    (idElim s i j ilen jlen).IsCoherent :=
  I.coherent i j ilen jlen

@[instance_reducible]
def IdSeq.ofCoherent
    (idIntro : (i : Nat) → (ilen : i < s.length + 1) → IdIntro s[i] s[i])
    (idElim : (i j : Nat) → (ilen : i < s.length + 1) → (jlen : j < s.length + 1) →
      Id (idIntro i ilen) s[j])
    (coh : ∀ i j ilen jlen, (idElim i j ilen jlen).IsCoherent := by infer_instance) :
    IdSeq s where
  idIntro := idIntro
  idElim := idElim
  coherent := coh

@[instance_reducible]
def IdSeq.mkCoherent
    (idIntro : (i : Nat) → (ilen : i < s.length + 1) → IdIntro s[i] s[i])
    (idElim : (i j : Nat) → (ilen : i < s.length + 1) → (jlen : j < s.length + 1) →
      Id (idIntro i ilen) s[j]) :
    IdSeq s where
  idIntro := idIntro
  idElim i j ilen jlen := coherentId (idElim i j ilen jlen)
  coherent _ _ _ _ := inferInstance

@[instance_reducible]
def IdSeq.ofUnstructured (I : UnstructuredUniverse.UHomSeq.IdSeq s.toUnstructured) :
    IdSeq s where
  idIntro i ilen := IdIntro.ofUnstructured (I.idIntro i ilen)
  idElim i j ilen jlen := Id.ofUnstructured (I.idElim i j ilen jlen)
  coherent i j ilen jlen := Id.instIsCoherentOfUnstructured (I.idElim i j ilen jlen)

@[instance_reducible]
instance IdSeq.toUnstructured [I : IdSeq s] :
    UnstructuredUniverse.UHomSeq.IdSeq s.toUnstructured where
  idIntro i ilen := (I.idIntro i ilen).toUnstructured
  idElim i j ilen jlen :=
    letI := I.coherent i j ilen jlen
    (I.idElim i j ilen jlen).toUnstructured

end Polynomial

end UHomSeq

end

end StructuredUniverse

end Model

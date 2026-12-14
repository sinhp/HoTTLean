import HoTTLean.Model.Structured.UHom
import HoTTLean.Groupoids.SplitIsofibration
import HoTTLean.Groupoids.Pi
import HoTTLean.Groupoids.Sigma
import HoTTLean.Groupoids.Id

/-!
# Structured groupoid model in the π-clan of split isofibrations

This file packages the groupoid universe hierarchy `GroupoidModel.U` inside
the π-clan `(Grpd, Grpd.SplitIsofibration)` as `GroupoidModel.StructuredU`
and constructs the four-level Russell universe hierarchy `GroupoidModel.liftSeq`
equipped with `PiSeq`, `SigSeq`, and `IdSeq` instances.
-/

universe v u

noncomputable section

namespace GroupoidModel

open CategoryTheory Limits Model StructuredUniverse

set_option linter.checkUnivs false in
/-- The structured groupoid universe classifying `v`-small groupoids inside
`(Grpd, Grpd.SplitIsofibration)`. -/
@[simps! toUnstructuredUniverse]
def StructuredU :
    StructuredUniverse Grpd.SplitIsofibration.{max u (v + 1), max u (v + 1)} where
  __ := U.{v, u}
  morphismProperty := ⟨tpClovenIsofibration.{v, u}, inferInstance⟩

/-- The universe embedding lifting `v`-small groupoid types into `v + 1`-small ones. -/
def U.lift :
    UHom StructuredU.{v, max u (v + 2)} StructuredU.{v + 1, max u (v + 2)} :=
  UHom.ofTyIsoExt
    { mapTy := U.liftTy.{v, max u (v + 2)}
      mapTm := U.liftTm
      pb := IsPullback.liftTm_isPullback }
    (U := U.asSmallClosedType)
    U.isoExtAsSmallClosedType.{v, u}

def liftSeqObjs (i : Nat) (h : i < 4) :
    StructuredUniverse Grpd.SplitIsofibration.{4, 4} :=
  match i with
  | 0 => StructuredU.{0, 4}
  | 1 => StructuredU.{1, 4}
  | 2 => StructuredU.{2, 4}
  | 3 => StructuredU.{3, 4}
  | (n + 4) => by omega

def liftSeqHomSucc' (i : Nat) (h : i < 3) :
    UHom (liftSeqObjs i (by omega)) (liftSeqObjs (i + 1) (by omega)) :=
  match i with
  | 0 => U.lift.{0, 4}
  | 1 => U.lift.{1, 4}
  | 2 => U.lift.{2, 4}
  | (n + 3) => by omega

/-- The structured groupoid π-clan model with three nested Russell universes
within the ambient structured universe at level `4`. -/
def liftSeq : UHomSeq Grpd.SplitIsofibration.{4, 4} where
  length := 3
  objs := liftSeqObjs
  homSucc' := liftSeqHomSucc'

def liftSeqMonomorphicPi (i : Nat) (ilen : i < 4) :
    StructuredUniverse.Pi liftSeq[i] :=
  match i with
  | 0 => PolymorphicPi.ofUnstructured UMonomorphicPi.{0, 4}
  | 1 => PolymorphicPi.ofUnstructured UMonomorphicPi.{1, 4}
  | 2 => PolymorphicPi.ofUnstructured UMonomorphicPi.{2, 4}
  | 3 => PolymorphicPi.ofUnstructured UMonomorphicPi.{3, 4}
  | (n + 4) => by omega

instance instPiSeqLiftSeq : liftSeq.PiSeq :=
  UHomSeq.PiSeq.ofMonomorphic liftSeq liftSeqMonomorphicPi

instance instSigSeqLiftSeq : liftSeq.SigSeq where
  polySig
  | 0, 0, _, _ => PolymorphicSigma.ofUnstructured USig.{0, 0, 4}
  | 0, 1, _, _ => PolymorphicSigma.ofUnstructured USig.{0, 1, 4}
  | 0, 2, _, _ => PolymorphicSigma.ofUnstructured USig.{0, 2, 4}
  | 0, 3, _, _ => PolymorphicSigma.ofUnstructured USig.{0, 3, 4}
  | 1, 0, _, _ => PolymorphicSigma.ofUnstructured USig.{1, 0, 4}
  | 1, 1, _, _ => PolymorphicSigma.ofUnstructured USig.{1, 1, 4}
  | 1, 2, _, _ => PolymorphicSigma.ofUnstructured USig.{1, 2, 4}
  | 1, 3, _, _ => PolymorphicSigma.ofUnstructured USig.{1, 3, 4}
  | 2, 0, _, _ => PolymorphicSigma.ofUnstructured USig.{2, 0, 4}
  | 2, 1, _, _ => PolymorphicSigma.ofUnstructured USig.{2, 1, 4}
  | 2, 2, _, _ => PolymorphicSigma.ofUnstructured USig.{2, 2, 4}
  | 2, 3, _, _ => PolymorphicSigma.ofUnstructured USig.{2, 3, 4}
  | 3, 0, _, _ => PolymorphicSigma.ofUnstructured USig.{3, 0, 4}
  | 3, 1, _, _ => PolymorphicSigma.ofUnstructured USig.{3, 1, 4}
  | 3, 2, _, _ => PolymorphicSigma.ofUnstructured USig.{3, 2, 4}
  | 3, 3, _, _ => PolymorphicSigma.ofUnstructured USig.{3, 3, 4}
  | _, _ + 4, _, jlen => by simp [liftSeq] at jlen; omega
  | _ + 4, _, ilen, _ => by simp [liftSeq] at ilen; omega

instance instIdSeqLiftSeq : liftSeq.IdSeq where
  idIntro
  | 0, _ => IdIntro.ofUnstructured UPath.polymorphicIdIntro
  | 1, _ => IdIntro.ofUnstructured UPath.polymorphicIdIntro
  | 2, _ => IdIntro.ofUnstructured UPath.polymorphicIdIntro
  | 3, _ => IdIntro.ofUnstructured UPath.polymorphicIdIntro
  | _ + 4, ilen => by simp [liftSeq] at ilen; omega
  idElim
  | 0, 0, _, _ => Id.ofUnstructured UId.{_, 4}
  | 0, 1, _, _ => Id.ofUnstructured UId.{_, 4}
  | 0, 2, _, _ => Id.ofUnstructured UId.{_, 4}
  | 0, 3, _, _ => Id.ofUnstructured UId.{_, 4}
  | 1, 0, _, _ => Id.ofUnstructured UId.{_, 4}
  | 1, 1, _, _ => Id.ofUnstructured UId.{_, 4}
  | 1, 2, _, _ => Id.ofUnstructured UId.{_, 4}
  | 1, 3, _, _ => Id.ofUnstructured UId.{_, 4}
  | 2, 0, _, _ => Id.ofUnstructured UId.{_, 4}
  | 2, 1, _, _ => Id.ofUnstructured UId.{_, 4}
  | 2, 2, _, _ => Id.ofUnstructured UId.{_, 4}
  | 2, 3, _, _ => Id.ofUnstructured UId.{_, 4}
  | 3, 0, _, _ => Id.ofUnstructured UId.{_, 4}
  | 3, 1, _, _ => Id.ofUnstructured UId.{_, 4}
  | 3, 2, _, _ => Id.ofUnstructured UId.{_, 4}
  | 3, 3, _, _ => Id.ofUnstructured UId.{_, 4}
  | _, _ + 4, _, jlen => by simp [liftSeq] at jlen; omega
  | _ + 4, _, ilen, _ => by simp [liftSeq] at ilen; omega
  coherent
  | 0, 0, _, _ => Id.instIsCoherentOfUnstructured _
  | 0, 1, _, _ => Id.instIsCoherentOfUnstructured _
  | 0, 2, _, _ => Id.instIsCoherentOfUnstructured _
  | 0, 3, _, _ => Id.instIsCoherentOfUnstructured _
  | 1, 0, _, _ => Id.instIsCoherentOfUnstructured _
  | 1, 1, _, _ => Id.instIsCoherentOfUnstructured _
  | 1, 2, _, _ => Id.instIsCoherentOfUnstructured _
  | 1, 3, _, _ => Id.instIsCoherentOfUnstructured _
  | 2, 0, _, _ => Id.instIsCoherentOfUnstructured _
  | 2, 1, _, _ => Id.instIsCoherentOfUnstructured _
  | 2, 2, _, _ => Id.instIsCoherentOfUnstructured _
  | 2, 3, _, _ => Id.instIsCoherentOfUnstructured _
  | 3, 0, _, _ => Id.instIsCoherentOfUnstructured _
  | 3, 1, _, _ => Id.instIsCoherentOfUnstructured _
  | 3, 2, _, _ => Id.instIsCoherentOfUnstructured _
  | 3, 3, _, _ => Id.instIsCoherentOfUnstructured _
  | _, _ + 4, _, jlen => by simp [liftSeq] at jlen; omega
  | _ + 4, _, ilen, _ => by simp [liftSeq] at ilen; omega

end GroupoidModel

import QG.Scalar.BlackHoles.Records.Memory.JoinPromptGibbs
import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedOldLattice

/-! Exact centered pull of a bounded join price to the physical old memory. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1500000

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private theorem joinSubsetOld (Q : Plan M A i h d ε C δ) :
    joinOnlyPart Q ⊆ Q.radiation.old := Finset.sdiff_subset

private theorem joinSubsetAdmission (Q : Plan M A i h d ε C δ) (hR : 0 < R) :
    joinOnlyPart Q ⊆ Q.tape.through 120 := by
  rw [admission_cut_eq_old Q hR]
  exact joinSubsetOld Q

private def oldAdmissionEmbed (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    (π : Path Q.timing) : OldString Q.radiation ↪ CutString (Q.tape.through 120) :=
  ⟨fun a => cut (Q.tape.through 120) (guideString Q.radiation π a), by
    intro a b he
    funext j
    have hj : j.val ∈ Q.tape.through 120 := (admission_cut_eq_old Q hR).symm ▸ j.property
    have hh := congrFun he ⟨j.val, hj⟩
    have ha := congrFun (oldPart_guideString Q.radiation π a) j
    have hb := congrFun (oldPart_guideString Q.radiation π b) j
    exact ha.symm.trans (hh.trans hb)⟩

private theorem oldAdmissionEmbed_column (V : Run Q r) (hR : 0 < R)
    (π : Path Q.timing) (l : Fin Q.load.old) :
    centralPrefixGuide V 120 π l = labelIso (oldAdmissionEmbed Q hR π) (V.inverse.oldInput (ket l)) := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).sum_repr'
    (V.inverse.oldInput (ket l))]
  simp only [centralPrefixGuide, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ • ket (cut (Q.tape.through 120) (guideString Q.radiation π a)) =
    _ • labelIso (oldAdmissionEmbed Q hR π) (ket a)
  rw [labelIso_ket]
  rfl

private theorem joinOldMemory_admission_pull (V : Run Q r) (hR : 0 < R)
    {q : ℝ} (hq : loadTime R + 2 ≤ q) (π : Path Q.timing)
    (T : Op (Register (CutString (joinOnlyPart Q)))) :
    isometry (labelIso (oldAdmissionEmbed Q hR π)) ((restriction (joinSubsetAdmission Q hR)).pull T) =
      isometry (V.oldReceipt.memory q) ((V.line.detector q).pull
        (V.read.d.read (joinOnlyPart Q)
          (isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).symm.toLinearIsometry T))) := by
  let S := joinOnlyPart Q
  let L := Q.tape.through 120
  let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
  let B : Op (Register (CutString L)) := (restriction (joinSubsetAdmission Q hR)).pull T
  have hcoord : X = (canonicalMarginals Q.tape).read S T := by
    apply op_ext_ket
    intro u v
    rw [V.occupiedRead.coords.action, read_entry]
    rfl
  have hXold : X ∈ Q.tape.algebra Q.radiation.old := by
    rw [hcoord, ← (canonicalMarginals Q.tape).left Q.radiation.old]
    exact ⟨(restriction (joinSubsetOld Q)).pull T, (read_restriction (joinSubsetOld Q) T).symm⟩
  change isometry (labelIso (oldAdmissionEmbed Q hR π)) B =
    isometry (V.oldReceipt.memory q) ((V.line.detector q).pull X)
  have hread : X = (canonicalMarginals Q.tape).read L B :=
    hcoord.trans (read_restriction (joinSubsetAdmission Q hR) T)
  rw [memory_old_pull V hq π hXold, hread]
  apply op_ext_ket (ι := OldString Q.radiation)
  intro a b
  change ⟪ket a, sandwich (labelIso (oldAdmissionEmbed Q hR π)).toContinuousLinearMap B (ket b)⟫_ℂ =
    ⟪ket a, sandwich (guideEmbed Q.radiation π).toContinuousLinearMap
      ((canonicalMarginals Q.tape).read L B) (ket b)⟫_ℂ
  rw [sandwichEntry, sandwichEntry]
  change ⟪labelIso (oldAdmissionEmbed Q hR π) (ket a), B (labelIso (oldAdmissionEmbed Q hR π) (ket b))⟫_ℂ =
    ⟪guideEmbed Q.radiation π (ket a), (canonicalMarginals Q.tape).read L B (guideEmbed Q.radiation π (ket b))⟫_ℂ
  rw [labelIso_ket, labelIso_ket, guideEmbed_ket, guideEmbed_ket, read_entry]
  have hrest : identical Q.tape Lᶜ (guideString Q.radiation π a) (guideString Q.radiation π b) := by
    intro j hj
    have hn : j ∉ Q.radiation.old := by
      change j ∈ (Q.tape.through 120)ᶜ at hj
      rw [admission_cut_eq_old Q hR] at hj
      exact Finset.mem_compl.mp hj
    simp only [guideString, dite_eq_right hn]
  rw [ite_eq_left hrest]
  rfl

/-- The admitted-body Gram reads the same bounded join observable through
the physical old memory. The equality preserves off-diagonal terms and
every cut label. -/
theorem centeredJoin_oldMemory_pairing (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (v w : Letters.E) (T : Op (Register (CutString (joinOnlyPart Q)))) (π : Path Q.timing) :
    let S := joinOnlyPart Q
    let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    ⟪v, V.inverse.read 0 X w⟫_ℂ =
      ∑ l : Fin Q.load.old, ∑ k : Fin Q.load.old,
        (∑ j : Fin (D d R Q.start), Q.load.coeff w k j 0 * conj (Q.load.coeff v l j 0)) *
          ⟪V.oldReceipt.memory q (V.inverse.oldInput (ket l)), (V.line.detector q).pull X
            (V.oldReceipt.memory q (V.inverse.oldInput (ket k)))⟫_ℂ := by
  intro S X
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  rw [centeredOldSubcut_pairing V (joinSubsetAdmission Q hR) v w T π]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [oldAdmissionEmbed_column V hR π, oldAdmissionEmbed_column V hR π]
  let U := labelIso (oldAdmissionEmbed Q hR π)
  let W := V.oldReceipt.memory q
  let Z : Op (Register (CutString (Q.tape.through 120))) := (restriction (joinSubsetAdmission Q hR)).pull T
  let ξ := V.inverse.oldInput (ket l)
  let ζ := V.inverse.oldInput (ket k)
  let Y := (V.line.detector q).pull X
  change ⟪U ξ, Z (U ζ)⟫_ℂ = ⟪W ξ, Y (W ζ)⟫_ℂ
  exact (sandwichEntry U.toContinuousLinearMap Z ξ ζ).symm.trans
    ((congrArg (fun P : Op (OldRegister Q.radiation) => ⟪ξ, P ζ⟫_ℂ)
      (joinOldMemory_admission_pull V hR hq π T)).trans
      (sandwichEntry W.toContinuousLinearMap Y ξ ζ))

/-- The energy form of the admitted Gram in the physical old-memory chart. -/
def joinOldMemoryForm (V : Run Q r) (q : ℝ)
    (T : Op (Register (CutString (joinOnlyPart Q)))) (v : Letters.E) : ℝ :=
  let S := joinOnlyPart Q
  let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
  (∑ l : Fin Q.load.old, ∑ k : Fin Q.load.old,
    (∑ j : Fin (D d R Q.start), Q.load.coeff v k j 0 * conj (Q.load.coeff v l j 0)) *
      ⟪V.oldReceipt.memory q (V.inverse.oldInput (ket l)), (V.line.detector q).pull X
        (V.oldReceipt.memory q (V.inverse.oldInput (ket k)))⟫_ℂ).re

/-- The whole old memory, including superpositions, has the exact
occupation expansion in the named physical frame. One spectator vector
works for every old-register input and every logical density. -/
theorem oldMemory_frame_expansion (V : Run Q r) (q : ℝ) :
    ∃ e, (V.oldReceipt.memoryFrame.columns q).V 0 e = V.oldReceipt.guides.oldFock.vacuum ∧
      ∀ u : (OldRegister Q.radiation).E, V.oldReceipt.memory q u =
        ∑ a : OldString Q.radiation, ⟪ket a, u⟫_ℂ •
          V.oldReceipt.guides.split.pair
            ((V.oldReceipt.memoryFrame.columns q).V
              (fun j => ∑ l : OldIndex Q.radiation,
                if V.oldReceipt.recorded l = j then (a l).val else 0) e)
            V.oldReceipt.guides.freshFock.vacuum := by
  obtain ⟨e, he, hcode⟩ := V.oldReceipt.memoryCode q
  refine ⟨e, he, fun u => ?_⟩
  conv_lhs => rw [← (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).sum_repr' u]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun z => ⟪ket a, u⟫_ℂ • z) (hcode a)

/-- A quadratic-form bound in the physical old-memory chart controls the
centered reading for every logical density. -/
theorem centeredJoin_mean_le_of_oldMemory (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (T : Op (Register (CutString (joinOnlyPart Q)))) (ρ : State Letters)
    {m : ℝ} (hm : ∀ v, joinOldMemoryForm V q T v ≤ m * ‖v‖ ^ 2) :
    let S := joinOnlyPart Q
    let Y := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    (ρ.read (V.inverse.read 0 Y)).re ≤ m := by
  intro S Y
  have hb (v : Letters.E) : (⟪v, V.inverse.read 0 Y v⟫_ℂ).re ≤ m * ‖v‖ ^ 2 := by
    exact (congrArg Complex.re (centeredJoin_oldMemory_pairing V hq v v T π)).le.trans (hm v)
  exact hasSum_le (fun n => hb (ρ.vec n)) (Complex.hasSum_re (readSum ρ (V.inverse.read 0 Y)))
    (by simpa only [mul_one] using ρ.trace_one.mul_left m)

/-- The installed mean pays the centered physical form, the ordinary
comparison error, and the old-tail flag budget separately. -/
theorem installedJoin_paid_mean_of_oldMemory (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {q : ℝ} (hq : loadTime R + 2 ≤ q) (π : Path Q.timing)
    (T : Op (Register (CutString (joinOnlyPart Q)))) {m K tail : ℝ} (hK : 0 < K)
    (hBound : ‖isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).symm.toLinearIsometry T‖ ≤ K)
    (hm : ∀ v, joinOldMemoryForm V q T v ≤ m * ‖v‖ ^ 2)
    (hTail : (ρ.read (V.inverse.read 0
      (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
        (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ tail)
    (n : ℕ) :
    let S := joinOnlyPart Q
    let Y := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    (ν.read (Y + (joinCountOverflowQuote n : ℂ) •
      (1 - occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)))).re ≤
      m + K * R ^ (-15/8 + ε) + joinCountOverflowQuote n * (tail + R ^ (-15/8 + ε)) := by
  intro S Y
  rw [readAdd, Complex.add_re]
  exact add_le_add
    (mountedJoinWeightedMean_le V hc hν _ hK hBound (centeredJoin_mean_le_of_oldMemory V hq π T ρ hm))
    (installed_join_countOverflow_quote_le_of_old_tail V hc hν hTail n)

private theorem isometry_layout_cancel {H K : Hilbert} (U : Unitary H K) (T : Op K) :
    isometry U.symm.toLinearIsometry (isometry U.toLinearIsometry T) = T := by
  apply operatorDiag
  intro v
  change ⟪v, sandwich U.symm.toLinearIsometry.toContinuousLinearMap
    (sandwich U.toLinearIsometry.toContinuousLinearMap T) v⟫_ℂ = _
  rw [sandwichEntry, sandwichEntry]
  change ⟪U (U.symm v), T (U (U.symm v))⟫_ℂ = _
  rw [U.apply_symm_apply]

/-- The same non-diagonal test used in the spectral Gibbs inequality,
expressed in literal digits for the old-memory chart identity. -/
def joinRotatedGibbsDigits (V : Run Q r)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (price : ι → ℝ) (flag : ↥(joinCountOverflowLabels V) → ℝ) :
    Op (Register (CutString (joinOnlyPart Q))) :=
  isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).toLinearIsometry
    (joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price flag))

/-- In the centered experiment the measured rotated Gibbs price is the
physical old-memory energy form, with every flag price included. -/
theorem centeredJoin_rotatedGibbs_eq_oldMemory (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (price : ι → ℝ) (flag : ↥(joinCountOverflowLabels V) → ℝ)
    (π : Path Q.timing) (v : Letters.E) :
    let X := joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price flag)
    (⟪v, V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) X) v⟫_ℂ).re =
      joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes price flag) v := by
  intro X
  have eq := congrArg Complex.re
    (centeredJoin_oldMemory_pairing V hq v v (joinRotatedGibbsDigits V U axes price flag) π)
  change _ = joinOldMemoryForm V q (joinRotatedGibbsDigits V U axes price flag) v at eq
  change (⟪v, V.inverse.read 0 (V.read.d.read (joinOnlyPart Q)
      (isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).symm.toLinearIsometry
        (isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).toLinearIsometry X))) v⟫_ℂ).re = _ at eq
  rwa [isometry_layout_cancel] at eq

end QG.Scalar.Records

import QG.Scalar.BlackHoles.Records.Outgoing.InstalledLeakageTransfer
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCutRank

/-! A typical subspace test on the actual charged pre-admission cut. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- It suffices to bound one bad projection per cut on the installed
channel. The basis of the charged space may differ from the digit basis. -/
theorem centralEarlyEntropyUpper_of_finalCut_typical_effect (V : Run Q r) (ρ : State Letters)
    {tol : ℝ} (hR : 0 < R)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120, y ≤ V.read.last →
      let S := Q.tape.through y
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (b : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
        good.Nonempty ∧
        (ρ.read (V.read.record.pull (V.read.d.read S
          (oneKraus I.toContinuousLinearMap.adjoint bad)))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) + e * Real.log (L.card : ℝ)) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i y + tol) :
    CentralEarlyEntropyUpper V ρ tol := by
  intro ν hν y hy hlast
  let S := Q.tape.through y
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  let : DecidableEq ↥L := Classical.decEq _
  obtain ⟨b, good, e, hg, hbad, hbudget⟩ := htests y hy hlast
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left ν
  have hσ' : Reduced (V.read.d.read S) ν σ := fun T => (hσ T).symm
  obtain ⟨a, ha⟩ := occupied_compress V.occupiedRead.coords L (centralFinalCutLabels_actual V S hν) hσ'
  let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
  let lifted := oneKraus I.toContinuousLinearMap.adjoint bad
  have hpull : isometry I lifted = bad := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [lifted, isometry, oneKraus, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [adjointIso (H := Register ↥L) (K := V.read.d.H S) I,
      adjointIso (H := Register ↥L) (K := V.read.d.H S) I]
  have htail : ∑ j ∈ goodᶜ, basisProb a b j ≤ e := by
    have heq : (∑ j ∈ goodᶜ, basisProb a b j) =
        (a.read bad).re := by
      change (∑ j ∈ goodᶜ, (readFunctional a (outer (b j) (b j))).re) = _
      rw [← Complex.re_sum, ← map_sum]
      rfl
    rw [heq, ← hpull, ← ha lifted, hσ', hν]
    exact hbad
  have hu := entropy_le_typical_rank a b good hg htail
  change entropy a ≤ Real.log 2 + Real.log (good.card : ℝ) +
    e * Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥L) : ℝ) at hu
  rw [finrank_euclideanSpace, Fintype.card_coe] at hu
  exact ⟨entropy a, ⟨σ, hσ', (EntropyRead_isometry I ha _).mpr (finiteEntropy a)⟩,
    ((div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr hu).trans hbudget⟩

/-- Only the Born effect at the guarded reached date is needed. The
charged run comparison pays its error on the same final record. -/
theorem centralEarlyEntropyUpper_of_finalCut_reached_typical_effect (V : Run Q r) (ρ : State Letters)
    {tol : ℝ} (hR : 0 < R) (hcharge : V.charge ε)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120, y ≤ V.read.last →
      let S := Q.tape.through y
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      let q := loadTime R + 2 + 2 * width R
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (b : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
        let E := oneKraus I.toContinuousLinearMap.adjoint bad
        good.Nonempty ∧ ‖E‖ ≤ 1 ∧
        (ρ.read (V.line.reached Q.incoming q (V.read.d.past y E))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) +
          (e + R ^ (-17/8 + ε)) * Real.log (L.card : ℝ)) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i y + tol) :
    CentralEarlyEntropyUpper V ρ tol := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreach⟩ := hcharge
  apply centralEarlyEntropyUpper_of_finalCut_typical_effect V ρ hR
  intro y hy hlast
  obtain ⟨b, good, e, hg, hnorm, htail, hbudget⟩ := htests y hy hlast
  refine ⟨b, good, e + R ^ (-17/8 + ε), hg, ?_, hbudget⟩
  have hc := (hreach y ⟨hy.1, hlast⟩).2
  rw [preAdmission_ageAt_eq Q hR hy.2.le] at hc
  exact read_test_le_of_complete_error hc ρ _ hnorm htail

/-- Uniform pricing of the reached effect using only the charged final
output labels, old-receipt cap, starting mass and tape bound. -/
theorem centralEarlyEntropyUpper_of_finalCut_reached_rank_budget (V : Run Q r) (ρ : State Letters)
    {tol M₀ : ℝ} (hR : 1 ≤ R) (hcharge : V.charge ε)
    (U : Refinement) (hU : Q.uniform U) (hε : ε ≤ 1 / 8) (hM : 0 ≤ M₀)
    (hstart : massLevel d R Q.start / R ≤ M₀)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120, y ≤ V.read.last →
      let S := Q.tape.through y
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      let q := loadTime R + 2 + 2 * width R
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (b : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (b j) (b j)
        let E := oneKraus I.toContinuousLinearMap.adjoint bad
        good.Nonempty ∧ ‖E‖ ≤ 1 ∧ 0 ≤ e ∧
        (ρ.read (V.line.reached Q.incoming q (V.read.d.past y E))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) +
          (e + R ^ (-17/8 + ε)) *
            (((U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) +
              2 * Real.log 2) * R ^ (9 / 4 : ℝ))) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i y + tol) :
    CentralEarlyEntropyUpper V ρ tol := by
  have hR₀ := zero_lt_one.trans_le hR
  apply centralEarlyEntropyUpper_of_finalCut_reached_typical_effect V ρ hR₀ hcharge
  intro y hy hlast
  obtain ⟨b, good, e, hg, hn, he, hborn, hbudget⟩ := htests y hy hlast
  refine ⟨b, good, e, hg, hn, hborn, ?_⟩
  have hrank := centralFinalCutLabels_log_rank V (Q.tape.through y) U hU hcharge hR hε hM hstart
  have he' : 0 ≤ e + R ^ (-17/8 + ε) := add_nonneg he (by positivity)
  exact (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hrank he')) (sq_nonneg R)).trans hbudget

end QG.Scalar.Records

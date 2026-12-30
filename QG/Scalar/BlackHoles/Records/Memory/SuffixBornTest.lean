import QG.Scalar.BlackHoles.Records.Memory.MeasuredSuffixEntropy
import QG.Scalar.BlackHoles.Records.Memory.Coordinates

/-! A single guarded Born test for the old suffix entropy. -/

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

/-- The typical-state entropy upper bound holds on any literal part of the
charged final tape. -/
theorem installedCut_entropy_upper_of_typical_effect (V : Run Q r) (ρ : State Letters)
    (ν : State Q.tape.H) (hν : Reduced V.read.record.pull ρ ν)
    (S : Q.tape.Part) {bound : ℝ} (hR : 0 < R)
    (htest :
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (basis : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (basis j) (basis j)
        good.Nonempty ∧
        (ρ.read (V.read.record.pull (V.read.d.read S
          (oneKraus I.toContinuousLinearMap.adjoint bad)))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) + e * Real.log (L.card : ℝ)) / R ^ 2 ≤ bound) :
    ∃ H, V.read.d.size ν S H ∧ H / R ^ 2 ≤ bound := by
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  let : DecidableEq ↥L := Classical.decEq _
  obtain ⟨b, good, e, hg, hbad, hbudget⟩ := htest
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

/-- The one charged admission comparison also compares every literal
suffix of that cut, on the same guarded receiver. -/
theorem centralOldSuffix_reached_error (V : Run Q r) (hR : 0 < R) (hc : V.charge ε)
    {y : ℝ} (hy : y ≤ 120) (hstop : 120 ≤ V.read.last) :
    let S := Q.tape.through 120 \ Q.tape.through y
    ErrorLE (V.read.record.pull ∘ V.read.d.read S)
      (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ V.read.d.read S)
      (R ^ (-17/8 + ε)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreach⟩ := hc
  have hguard := (hreach 120 ⟨by norm_num, hstop⟩).2
  rw [preAdmission_ageAt_eq Q hR le_rfl] at hguard
  let S := Q.tape.through 120 \ Q.tape.through y
  let K := V.occupiedRead.coords
  let cut := (registerSplit (subCut (nested Q.tape hy))).right
  let D := postChannel (inclusionChannel (K.layout (Q.tape.through 120)).symm.toLinearIsometry)
    (postChannel cut (inclusionChannel (K.layout S).toLinearIsometry))
  have hp (T : Op (V.read.d.H S)) :
      V.read.d.past 120 (D.pull T) = V.read.d.read S T := by
    simp only [D, postChannel_pull, inclusion_pull, Marginals.past, cut]
    rw [← installed_read_suffix K (nested Q.tape hy), unitary_cancel]
  have hpull : V.read.d.past 120 ∘ D.pull = V.read.d.read S := funext hp
  have hpost := ErrorLE_post D hguard
  change ErrorLE (V.read.record.pull ∘ (V.read.d.past 120 ∘ D.pull))
    (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R) ∘ (V.read.d.past 120 ∘ D.pull))
    _ at hpost
  rwa [hpull] at hpost

/-- A typical-rank Born test on each chronological suffix of the guarded
reached record supplies exactly the upper comparison used in subadditivity. -/
theorem centralOldSuffix_entropy_upper_of_reached_effect (V : Run Q r) (ρ : State Letters)
    {suffixError : ℝ} (hR : 0 < R) (hc : V.charge ε) (hstop : 120 ≤ V.read.last)
    (htests : ∀ y ∈ Ico (0 : ℝ) 120,
      let S := Q.tape.through 120 \ Q.tape.through y
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (basis : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (basis j) (basis j)
        let E := oneKraus I.toContinuousLinearMap.adjoint bad
        good.Nonempty ∧ ‖E‖ ≤ 1 ∧
        (ρ.read (V.line.reached Q.incoming (loadTime R + 2 + 2 * width R)
          (V.read.d.read S E))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) +
          (e + R ^ (-17/8 + ε)) * Real.log (L.card : ℝ)) / R ^ 2 ≤
          Canonical.BH.Page.curve B.pair F i 120 - Canonical.BH.Page.curve B.pair F i y + suffixError) :
    ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
      ∀ y ∈ Ico 0 120, y ≤ V.read.last →
        ∃ T, V.read.d.size ν (Q.tape.through 120 \ Q.tape.through y) T ∧
          T / R ^ 2 ≤ Canonical.BH.Page.curve B.pair F i 120 -
            Canonical.BH.Page.curve B.pair F i y + suffixError := by
  intro ν hν y hy _
  apply installedCut_entropy_upper_of_typical_effect V ρ ν hν _ hR
  obtain ⟨basis, good, e, hgood, hnorm, hbad, hbudget⟩ := htests y hy
  refine ⟨basis, good, e + R ^ (-17/8 + ε), hgood, ?_, hbudget⟩
  exact read_test_le_of_complete_error (centralOldSuffix_reached_error V hR hc hy.2.le hstop)
    ρ _ hnorm hbad

end QG.Scalar.Records

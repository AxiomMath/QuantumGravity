import QG.Scalar.Geometry.Normalization.CalibrationCostLemmas
import QG.Scalar.Geometry.Normalization.Difference
import QG.Scalar.Geometry.Normalization.RealBlocks
import QG.Scalar.Geometry.Normalization.RecenterShear
import QG.Scalar.Geometry.MassVariation.MassCalibration
import QG.Scalar.Geometry.Normalization.CalibrationReadings

/-! Fixed-stage costs of the actual complete prior and analytic mass branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical Canonical.BH.Calibration Canonical.BH.RegularFlow
open Dirichlet DifferenceProof

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- The actual canonical motion bounds inverse prior modes in L² on a
compact set of entrance dates, with the prior date included once. -/
theorem continuation_prior_inverse_norm
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ L > 0, ∀ a ∈ K, ∀ i : ℕ,
      normAmp ((A.tangent a prior.date).inverse (prior.e i)) ≤ L ∧
      normAmp ((A.tangent a prior.date).inverse (Complex.I • prior.e i)) ≤ L := by
  obtain ⟨_, _, _, _, L, hL, _, _, _, _, _, _, _, _, _, hmove⟩ :=
    A.moves (insert prior.date K) (hK.insert _)
  refine ⟨L, hL, fun a ha i => ?_⟩
  have ht := ((hmove a (mem_insert_of_mem _ ha)).2.1 prior.date (mem_insert _ _)).1
  have hn : normAmp (prior.e i) = 1 := by
    simp [normAmp, prior.modes.1.2.1 i i]
  have hvalid := (prior.modes.2 i).1
  have hvalidI := Boson.amplitude_smul Complex.I hvalid
  have hnI : normAmp (Complex.I • prior.e i) = 1 := by
    rw [← Boson.ampLp_norm hvalidI, Boson.ampLp_smul _ hvalid, norm_smul,
      Complex.norm_I, one_mul, Boson.ampLp_norm hvalid, hn]
  constructor
  · simpa only [hn, mul_one] using
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (ht _ hvalid)
  · simpa only [hnI, mul_one] using
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (ht _ hvalidI)


/-- On compact entrance dates the actual cut recentering is uniform over
all positive physical dilations at each fixed prior stage. -/
theorem fixedStage_recenter {P : ScalarModel.BH.Shape} {width J : ℝ}
    {g : ScalarModel.BH.Geometry P width} (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ)
    (reg : ∀ a ∈ K, ∀ i : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
    {c : Constants} (x : Realized c) :
    ∃ C > 0, ∃ L > 0, ∀ a (ha : a ∈ K), ∀ R, 0 < length c R →
      let D := covarianceDifference prior n (A.tangent a prior.date) (reg a ha)
      ∃ s, recentered D x R s ∧ normAmp s ≤
        C * (prior.count n : ℝ) * (((2 + (prior.count n : ℝ) * L ^ 2) * L) ^ 2) := by
  obtain ⟨L, hL, hnorm⟩ := continuation_prior_inverse_norm A hK
  obtain ⟨C, hC, hrec⟩ := recentered_exists_with_norm x
  refine ⟨C, hC, L, hL, fun a ha R hR => ?_⟩
  let D := covarianceDifference prior n (A.tangent a prior.date) (reg a ha)
  let N := (2 + (prior.count n : ℝ) * L ^ 2) * L
  obtain ⟨s, hs, hbound⟩ := hrec D R hR
  have hdir : ∀ i : Fin D.size, normAmp (D.dir i) ≤ N :=
    covarianceDifference_amplitudeBound prior n (A.tangent a prior.date) (reg a ha)
      (fun i => hnorm a ha i)
  have hsum : (∑ i, |D.weight i| * normAmp (D.dir i) ^ 2) ≤ (prior.count n : ℝ) * N ^ 2 := by
    calc
      _ ≤ ∑ i, |D.weight i| * N ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hdir i) 2) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, covarianceDifference_totalWeight]
  exact ⟨s, hs, hbound.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))⟩

/-- A positive actual mass and a uniform ray norm bound give the normalizing
multiplier of every member of the covariance family. -/
theorem mass_multiplier_bound {p : Prior} {n : ℕ} {S : Tangent} (D : Difference p n S)
    {y : Amp} {z : Aux} (M : Branch y z) {C E e₀ : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (he₀ : 0 < e₀) (hmass : e₀ ≤ M.energy y)
    (hessian : ∀ i, |M.hessian (D.dir i)| ≤ C * xNorm 6 (toEnergy units (D.dir i)) ^ 2)
    (hray : ∀ i, xNorm 6 (toEnergy units (D.dir i)) ≤ E) :
    |multiplier D M| ≤ ((∑ i, |D.weight i|) * (C * E ^ 2)) / (2 * e₀) := by
  have hden : 0 < 2 * M.energy y := mul_pos zero_lt_two (he₀.trans_le hmass)
  have hcontract := covariance_contract_bound D M.hessian (F := C * E ^ 2) (fun i =>
    (hessian i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (xNorm_nonneg _ _) (hray i) 2) hC))
  rw [multiplier, abs_div, abs_neg, abs_of_pos hden]
  exact (div_le_div_of_nonneg_right hcontract hden.le).trans (div_le_div_of_nonneg_left
    (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hC (pow_nonneg hE _)))
    (mul_pos zero_lt_two he₀) (mul_le_mul_of_nonneg_left hmass zero_le_two))

/-- A fixed prior stage on a compact set of small entrances has a single
subpower eventual bound for the analytic mass shift. The canonical motion
supplies the L² bound. Only the order-six inverse images and the positive
mass floor enter as additional stage data. -/
theorem fixedStage_mass_multiplier (B : StationaryEnergy units) :
    ∃ δ > 0, ∃ hδ : δ < B.radius, ∃ C > 0,
      ∀ {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
        (A : Canonical.BH.Continuation g J) {K : Set ℝ} (_hK : IsCompact K) (n : ℕ)
        (hsize : ∀ a ∈ K, xNorm 6 (A.y a) ≤ δ)
        (reg : ∀ a ∈ K, ∀ i : Fin (prior.count n),
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
        {E e₀ : ℝ} (_hE : 0 ≤ E) (_he₀ : 0 < e₀)
        (_orderSix : ∀ a ∈ K, ∀ i : Fin (prior.count n),
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ E ∧
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ E)
        (_mass : ∀ a ∈ K, e₀ ≤ B.E (A.y a)),
        ∃ L > 0,
        let M := fun a (ha : a ∈ K) => B.calibrationBranch (A.lift a).2.1 (hsize a ha) hδ
        let D := fun a (ha : a ∈ K) => covarianceDifference prior n (A.tangent a prior.date) (reg a ha)
        let Bₙ := (prior.count n : ℝ) *
          (C * (((2 + (prior.count n : ℝ) * L ^ 2) * E) ^ 2)) / (2 * e₀)
        (∀ a (ha : a ∈ K), |multiplier (D a ha) (M a ha)| ≤ Bₙ) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a (ha : a ∈ K), |multiplier (D a ha) (M a ha)| ≤ R ^ ε := by
  obtain ⟨δ, hδ₀, hδ, C, hC, hH⟩ := B.calibration_hessian_uniform
  refine ⟨δ, hδ₀, hδ, C, hC, fun {P width J g} A {K} hK n hsize reg {E e₀} hE he₀ orderSix mass => ?_⟩
  obtain ⟨L, hL, hnorm⟩ := continuation_prior_inverse_norm A hK
  refine ⟨L, hL, ?_⟩
  dsimp only
  let Bₙ := (prior.count n : ℝ) *
    (C * (((2 + (prior.count n : ℝ) * L ^ 2) * E) ^ 2)) / (2 * e₀)
  have hb (a : ℝ) (ha : a ∈ K) :
      |multiplier (covarianceDifference prior n (A.tangent a prior.date) (reg a ha))
        (B.calibrationBranch (A.lift a).2.1 (hsize a ha) hδ)| ≤ Bₙ := by
    let D := covarianceDifference prior n (A.tangent a prior.date) (reg a ha)
    let M := B.calibrationBranch (A.lift a).2.1 (hsize a ha) hδ
    have hmass : e₀ ≤ M.energy (A.y a) := by
      have hu : inBall B.radius (A.y a) := ⟨(A.lift a).2.1 2,
        ((lower_X (by decide : 2 ≤ 6) ((A.lift a).2.1 6)).2.trans (hsize a ha)).trans_lt hδ⟩
      have he := (B.constrained _ hu (A.lift a).2.1).2.2.1
      exact (mass a ha).trans_eq he
    have hbound := mass_multiplier_bound D M hC.le (E := (2 + (prior.count n : ℝ) * L ^ 2) * E)
      (by positivity) he₀ hmass
      (fun i => hH (A.lift a).2.1 (hsize a ha) (D.regular i).2)
      (covarianceDifference_directionBound prior n 6 (A.tangent a prior.date) (reg a ha)
        (fun i => hnorm a ha i) (orderSix a ha))
    rw [covarianceDifference_totalWeight] at hbound
    exact hbound
  refine ⟨hb, fun ε hε => ?_⟩
  filter_upwards [(tendsto_rpow_atTop hε).eventually_ge_atTop Bₙ] with R hR a ha
  exact (hb a ha).trans hR


/-- The mass cost applies to the actual controls when their covariance
and stationary lift are the ones used in the analytic estimate. -/
theorem fixedStage_control_multiplier (B : StationaryEnergy units) :
    ∃ δ > 0, δ < B.radius ∧
      ∀ {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
        (A : Canonical.BH.Continuation g J) {K : Set ℝ}, IsCompact K → ∀ n : ℕ,
        (∀ a ∈ K, xNorm 6 (A.y a) ≤ δ) →
        ∀ (reg : ∀ a ∈ K, ∀ i : Fin (prior.count n),
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
          SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i)))),
        ∀ {E e₀ : ℝ}, 0 ≤ E → 0 < e₀ →
        (∀ a ∈ K, ∀ i : Fin (prior.count n),
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ E ∧
          xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ E) →
        (∀ a ∈ K, e₀ ≤ B.E (A.y a)) →
        ∀ {c : Constants} {x : Realized c} {w : Field x}
          (T : ∀ a ∈ K, Control prior w A a n),
        (∀ a (ha : a ∈ K), (T a ha).diff =
          covarianceDifference prior n (A.tangent a prior.date) (reg a ha)) →
        (∀ a (ha : a ∈ K), (T a ha).mass.lift = B.lift) →
        ∃ M > 0, ∀ a (ha : a ∈ K), |multiplier (T a ha).diff (T a ha).mass| ≤ M := by
  obtain ⟨δ, hδ₀, hδ, C, _, hcost⟩ := fixedStage_mass_multiplier B
  refine ⟨δ, hδ₀, hδ, ?_⟩
  intro P width J g A K hK n hsize reg E e₀ hE he₀ horder hmass c x w T hdiff hlift
  obtain ⟨L, _, hfixed, _⟩ := hcost A hK n hsize reg hE he₀ horder hmass
  let cost := (prior.count n : ℝ) *
    (C * (((2 + (prior.count n : ℝ) * L ^ 2) * E) ^ 2)) / (2 * e₀)
  refine ⟨max 1 cost, zero_lt_one.trans_le (le_max_left _ _), fun a ha => ?_⟩
  have henergy : (T a ha).mass.energy =
      (B.calibrationBranch (A.lift a).2.1 (hsize a ha) hδ).energy := by
    funext u
    simp only [Branch.energy, hlift a ha, StationaryEnergy.calibrationBranch]
  have hhessian : (T a ha).mass.hessian =
      (B.calibrationBranch (A.lift a).2.1 (hsize a ha) hδ).hessian := by
    funext v
    unfold Branch.hessian
    rw [henergy]
  rw [multiplier, hdiff a ha, henergy, hhessian]
  exact (hfixed a ha).trans (le_max_right 1 cost)


/-- With the chosen covariance difference, a bounded control multiplier and
scaling velocity give a radius-independent compact-date reading budget. -/
theorem fixedStage_relative_reading {P : ScalarModel.BH.Shape} {width J : ℝ}
    {g : ScalarModel.BH.Geometry P width} (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ)
    (reg : ∀ a ∈ K, ∀ i : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))))
    {E : ℝ}
    (horder : ∀ a ∈ K, ∀ i : Fin (prior.count n),
      xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (prior.e i))) ≤ E ∧
      xNorm 6 (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e i))) ≤ E)
    {c : Constants} {x : Realized c} {w : Field x} (T : ∀ a ∈ K, Control prior w A a n)
    (hdiff : ∀ a (ha : a ∈ K), (T a ha).diff =
      covarianceDifference prior n (A.tangent a prior.date) (reg a ha))
    {M V : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ a (ha : a ∈ K), |multiplier (T a ha).diff (T a ha).mass| ≤ M)
    (hvel : ∀ a (ha : a ∈ K), Amplitude (T a ha).velocity ∧ normAmp (T a ha).velocity ≤ V) :
    ∃ C : Amp → ℝ, ∀ b, Annular b →
      (∀ a (ha : a ∈ K), ∀ t ∈ K, |relative (T a ha) t b| ≤ C b) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a (ha : a ∈ K), ∀ t ∈ K,
        |relative (T a ha) t b| ≤ R ^ ε := by
  obtain ⟨L, _, hnorm⟩ := continuation_prior_inverse_norm A hK
  let Eₙ := (2 + (prior.count n : ℝ) * L ^ 2) * E
  have hweight (a : ℝ) (ha : a ∈ K) : ∑ i, |(T a ha).diff.weight i| ≤ (prior.count n : ℝ) := by
    rw [hdiff, covarianceDifference_totalWeight]
  have hray (a : ℝ) (ha : a ∈ K) : ∀ i : Fin (T a ha).diff.size,
      xNorm 6 (toEnergy units ((T a ha).diff.dir i)) ≤ Eₙ := by
    rw [hdiff a ha]
    exact covarianceDifference_directionBound prior n 6 (A.tangent a prior.date)
      (reg a ha) (fun j => hnorm a ha j) (horder a ha)
  obtain ⟨L', _, C, _, hrel⟩ :=
    relative_reading_bound A prior hK n T hM hmass hvel hweight hray
  refine ⟨fun b => M * (2 * (L' * V) * normAmp b) + (prior.count n : ℝ) * (C b * Eₙ ^ 2) / 2,
    fun b hb => ⟨fun a ha t ht => hrel a ha t ht b hb, fun ε hε => ?_⟩⟩
  filter_upwards [(tendsto_rpow_atTop hε).eventually_ge_atTop _] with R hR a ha t ht
  exact (hrel a ha t ht b hb).trans hR

end QG.Scalar.Geometry

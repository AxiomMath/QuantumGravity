import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakScoreLaw

/-! Gaussian comparison for the original autonomous word walk in Volume V,
`sp:V:manyscore`. The autonomous projected law and its physical
comparison estimates are separate premises. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators Topology ENNReal NNReal
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Mesh Gates spacing dimension)
open QG.Canonical QG.Canonical.BH.IdleLaw

namespace QG.Scalar.Evaporation.TerminalWalkCalibration

open TerminalWalkScore
open QG.Scalar.Records (thermalPeakGaussianDensityBound nearPeak_probability_error)
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private score_uniform_cdf score_gaussianCdf_sub score_gaussianIio
  score_gaussianDensityBound_nonneg from QG.Scalar.BlackHoles.Records.Histories.ThermalPeakScoreLaw

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {F : Barrier}

local instance wordPathMeasurableSpace (n : ℕ) : MeasurableSpace (WordPath n) := ⊤

/-- Push forward the original discrete autonomous path law. -/
def observableLaw (g : Gates F d) (n m : ℕ) (X : WordPath n → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(walkLaw g n m).toMeasure.map X,
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).2 inferInstance⟩

theorem observableLaw_apply (g : Gates F d) (n m : ℕ) (X : WordPath n → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (observableLaw g n m X : Measure ℝ).real S =
      (walkLaw g n m).toMeasure.real (X ⁻¹' S) := by
  exact map_measureReal_apply measurable_from_top hS

/-- The score before adding the old surprisal, in fluctuation units. -/
def centeredScore (g : Gates F d) (n m : ℕ) (R center : ℝ) (w : WordPath n) : ℝ :=
  (pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))) / R - center

/-- The fluctuation of terminal mass around the deterministic reference. -/
def massFluctuation (n m : ℕ) (R x : ℝ) (w : WordPath n) : ℝ :=
  (terminalLevel n m w : ℝ) * spacing s - R * x

/-- The scalar projection of the two autonomous mass and surprisal fluctuations. -/
def projectedScore (g : Gates F d) (n m : ℕ) (R x reference : ℝ) (w : WordPath n) : ℝ :=
  -2 * d.rate * x * massFluctuation (s := s) n m R x w +
    (pathSurprisal g n m w - reference) / R

/-- Both endpoint conventions for one law, uniformly in the threshold. -/
def GaussianComparison (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) (error : ℝ) : Prop :=
  ∀ y : ℝ,
    |(μ : Measure ℝ).real (Iic y) - cdf (gaussianReal 0 v) y| ≤ error ∧
    |(μ : Measure ℝ).real (Iio y) - cdf (gaussianReal 0 v) y| ≤ error

/-- The continuous Gaussian limit gives uniform control of both CDFs. -/
theorem gaussianComparison_eventually {ι : Type*} {L : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hweak : Tendsto μ L (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, GaussianComparison (μ i) v ε := by
  let G := gaussianReal 0 v
  let := nullSingletonClass_gaussianReal (μ := 0) hv
  have hp (S : Set ℝ) (hs : G (frontier S) = 0) :
      Tendsto (fun i => (μ i : Measure ℝ).real S) L (𝓝 (G.real S)) := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak (E := S)
      (by change (G (frontier S)).toNNReal = 0; simp [hs])
    exact (NNReal.continuous_coe.tendsto _).comp h
  have hc (y : ℝ) : Tendsto (fun i => (μ i : Measure ℝ).real (Iic y)) L (𝓝 (cdf G y)) := by
    rw [cdf_eq_real]
    exact hp _ (by simp only [frontier_Iic, G, measure_singleton])
  have ho (y : ℝ) : Tendsto (fun i => (μ i : Measure ℝ).real (Iio y)) L (𝓝 (cdf G y)) := by
    rw [← score_gaussianIio hv]
    exact hp _ (by simp only [frontier_Iio, G, measure_singleton])
  have hclosed := score_uniform_cdf (Q := fun i y => (μ i : Measure ℝ).real (Iic y))
    (fun _ _ _ h => measureReal_mono (Iic_subset_Iic.mpr h))
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (monotone_cdf G) (cdf_nonneg G) (cdf_le_one G) (tendsto_cdf_atBot G) (tendsto_cdf_atTop G)
    hc (score_gaussianDensityBound_nonneg v) hε (fun _ _ h => score_gaussianCdf_sub hv h)
  have hopen := score_uniform_cdf (Q := fun i y => (μ i : Measure ℝ).real (Iio y))
    (fun _ _ _ h => measureReal_mono (Iio_subset_Iio h))
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (monotone_cdf G) (cdf_nonneg G) (cdf_le_one G) (tendsto_cdf_atBot G) (tendsto_cdf_atTop G)
    ho (score_gaussianDensityBound_nonneg v) hε (fun _ _ h => score_gaussianCdf_sub hv h)
  filter_upwards [hclosed, hopen] with i hc ho y
  exact ⟨hc y, ho y⟩

private theorem dimension_rounding (d : Mesh s) (m : ℕ) :
    |Real.log (dimension d m : ℝ) - d.rate * ((m : ℝ) * spacing s) ^ 2| ≤ Real.log 2 := by
  let z := d.rate * ((m : ℝ) * spacing s) ^ 2
  let n := (dimension d m : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (dimension_pos d m)
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr (dimension_pos d m)
  have hfloor : n = (⌊Real.exp z⌋₊ : ℝ) := rfl
  have hup : n ≤ Real.exp z := hfloor ▸ Nat.floor_le (Real.exp_nonneg _)
  have hlow : Real.exp z ≤ 2 * n := by
    have h := Nat.lt_floor_add_one (Real.exp z)
    rw [← hfloor] at h
    linarith
  change |Real.log n - z| ≤ _
  have hlogUp : Real.log n ≤ z := by
    simpa only [Real.log_exp] using Real.log_le_log hn hup
  have hlogLow : z ≤ Real.log 2 + Real.log n := by
    simpa only [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne'] using
      Real.log_le_log (Real.exp_pos z) hlow
  rw [abs_of_nonpos (sub_nonpos.mpr hlogUp)]
  linarith

/-- Exact capacity expansion for the terminal index on this same draw. -/
theorem centeredScore_eq_projected (g : Gates F d) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (x reference center : ℝ) (w : WordPath n) :
    centeredScore g n m R center w =
      projectedScore g n m R x reference w -
        d.rate * (massFluctuation (s := s) n m R x w) ^ 2 / R +
        (d.rate * ((terminalLevel n m w : ℝ) * spacing s) ^ 2 -
          Real.log (dimension d (terminalLevel n m w))) / R +
        ((reference - R ^ 2 * d.rate * x ^ 2) / R - center) := by
  unfold centeredScore projectedScore massFluctuation
  field_simp [hR.ne']
  ring

/-- On a terminal mass window, the nonlinear and moving-center errors
have a deterministic bound. -/
theorem centeredScore_error (g : Gates F d) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (x reference center : ℝ) (w : WordPath n) {M : ℝ}
    (hmass : |massFluctuation (s := s) n m R x w| ≤ M) :
    |centeredScore g n m R center w - projectedScore g n m R x reference w| ≤
      (d.rate * M ^ 2 + Real.log 2) / R + |(reference - R ^ 2 * d.rate * x ^ 2) / R - center| := by
  let X := massFluctuation (s := s) n m R x w
  let Q := d.rate * ((terminalLevel n m w : ℝ) * spacing s) ^ 2 -
    Real.log (dimension d (terminalLevel n m w))
  let c := (reference - R ^ 2 * d.rate * x ^ 2) / R - center
  rw [centeredScore_eq_projected g n m hR]
  change |projectedScore g n m R x reference w - d.rate * X ^ 2 / R + Q / R + c -
    projectedScore g n m R x reference w| ≤ _
  rw [show projectedScore g n m R x reference w - d.rate * X ^ 2 / R + Q / R + c -
    projectedScore g n m R x reference w = (-(d.rate * X ^ 2 / R) + Q / R) + c by ring]
  have hrate := d.allowed.2.2.2.2.1.1.le
  have hX : X ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs X]
    exact pow_le_pow_left₀ (abs_nonneg X) hmass _
  have hQ : |Q| ≤ Real.log 2 := by
    unfold Q
    rw [abs_sub_comm]
    exact dimension_rounding d _
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hrate (sq_nonneg _)) hR.le),
    abs_div, abs_of_pos hR, add_div]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hrate) hR.le)
    (div_le_div_of_nonneg_right hQ hR.le)


private theorem event_le_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S T bad : Set Ω}
    (h : ∀ w ∈ S, w ∉ bad → w ∈ T) :
    μ.real S ≤ μ.real T + μ.real bad := by
  refine (measureReal_mono (s₂ := T ∪ bad) ?_).trans (measureReal_union_le _ _)
  intro w hw
  by_cases hb : w ∈ bad
  · exact Or.inr hb
  · exact Or.inl (h w hw hb)

/-- A comparison on the same autonomous path space transfers both CDFs
with the tail mass and the Gaussian density times the displacement. -/
theorem gaussianComparison_of_transport (g : Gates F d) (n m : ℕ) (X Y : WordPath n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {error δ η : ℝ} (hδ : 0 ≤ δ)
    (hG : GaussianComparison (observableLaw g n m Y) v error)
    (hbad : (walkLaw g n m).toMeasure.real {w | δ < |X w - Y w|} ≤ η) :
    GaussianComparison (observableLaw g n m X) v
      (error + thermalPeakGaussianDensityBound v * δ + η) := by
  let μ := (walkLaw g n m).toMeasure
  let bad := {w | δ < |X w - Y w|}
  have hnear (w : WordPath n) (hw : w ∉ bad) :
      -δ ≤ X w - Y w ∧ X w - Y w ≤ δ :=
    abs_le.mp (le_of_not_gt hw)
  have hcompare {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
      (h : ∀ w, X w ∈ S → w ∉ bad → Y w ∈ T) :
      (observableLaw g n m X : Measure ℝ).real S ≤
        (observableLaw g n m Y : Measure ℝ).real T + η := by
    rw [observableLaw_apply _ _ _ _ hS, observableLaw_apply _ _ _ _ hT]
    exact (event_le_add μ (bad := bad) h).trans (add_le_add_right hbad _)
  have hreverse {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
      (h : ∀ w, Y w ∈ S → w ∉ bad → X w ∈ T) :
      (observableLaw g n m Y : Measure ℝ).real S ≤
        (observableLaw g n m X : Measure ℝ).real T + η := by
    rw [observableLaw_apply _ _ _ _ hS, observableLaw_apply _ _ _ _ hT]
    exact (event_le_add μ (bad := bad) h).trans (add_le_add_right hbad _)
  intro y
  have hlow := score_gaussianCdf_sub hv (show y - δ ≤ y by linarith)
  have hhigh := score_gaussianCdf_sub hv (show y ≤ y + δ by linarith)
  rw [show y - (y - δ) = δ by ring] at hlow
  rw [show y + δ - y = δ by ring] at hhigh
  have hcUpper := hcompare (S := Iic y) (T := Iic (y + δ)) measurableSet_Iic measurableSet_Iic
    (fun w hw hb => show Y w ≤ y + δ from by linarith only [show X w ≤ y from hw, (hnear w hb).1])
  have hcLower := hreverse (S := Iic (y - δ)) (T := Iic y) measurableSet_Iic measurableSet_Iic
    (fun w hw hb => show X w ≤ y from by linarith only [show Y w ≤ y - δ from hw, (hnear w hb).2])
  have hoUpper := hcompare (S := Iio y) (T := Iio (y + δ)) measurableSet_Iio measurableSet_Iio
    (fun w hw hb => show Y w < y + δ from by linarith only [show X w < y from hw, (hnear w hb).1])
  have hoLower := hreverse (S := Iio (y - δ)) (T := Iio y) measurableSet_Iio measurableSet_Iio
    (fun w hw hb => show X w < y from by linarith only [show Y w < y - δ from hw, (hnear w hb).2])
  exact ⟨abs_le.mpr ⟨by linarith only [hcLower, hlow, (abs_le.mp (hG (y - δ)).1).1],
      by linarith only [hcUpper, hhigh, (abs_le.mp (hG (y + δ)).1).2]⟩,
    abs_le.mpr ⟨by linarith only [hoLower, hlow, (abs_le.mp (hG (y - δ)).2).1],
      by linarith only [hoUpper, hhigh, (abs_le.mp (hG (y + δ)).2).2]⟩⟩

/-- An autonomous projected weak law and tight terminal mass fluctuations
suffice for uniform calibration with a moving center, setting and mesh. -/
theorem centeredScore_gaussianComparison_eventually {ι : Type*} {L : Filter ι}
    (setting : ι → QG.ScalarModel.BH.IdleLaw.Setting) (mesh : ∀ i, Mesh (setting i))
    (g : ∀ i, Gates F (mesh i)) (n m : ι → ℕ) (R x reference center : ι → ℝ)
    (hR : ∀ i, 0 < R i) (hscale : Tendsto R L atTop)
    {v : ℝ≥0} (hv : v ≠ 0)
    (hweak : Tendsto (fun i => observableLaw (g i) (n i) (m i)
      (projectedScore (g i) (n i) (m i) (R i) (x i) (reference i))) L
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)))
    (htail : ∀ η > 0, ∃ M > 0, ∀ᶠ i in L, (walkLaw (g i) (n i) (m i)).toMeasure.real
      {w | M < |massFluctuation (s := setting i) (n i) (m i) (R i) (x i) w|} ≤ η)
    (hcenter : Tendsto (fun i => (reference i - R i ^ 2 * (mesh i).rate * (x i) ^ 2) / R i - center i)
      L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, GaussianComparison (observableLaw (g i) (n i) (m i)
      (centeredScore (g i) (n i) (m i) (R i) (center i))) v ε := by
  let K := thermalPeakGaussianDensityBound v
  let δ := ε / (3 * (K + 1))
  have hK : 0 ≤ K := score_gaussianDensityBound_nonneg _
  have hδ : 0 < δ := by positivity
  have hcharge : K * δ ≤ ε / 3 := by
    calc
      K * δ ≤ (K + 1) * δ := by gcongr; linarith
      _ = ε / 3 := by unfold δ; field_simp
  obtain ⟨M, _, hmass⟩ := htail (ε / 3) (by positivity)
  have hr : Tendsto (fun i => (4 * Real.pi * M ^ 2 + Real.log 2) / R i) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hc := Metric.tendsto_nhds.mp hcenter (δ / 2) (half_pos hδ)
  simp only [Real.dist_eq, sub_zero] at hc
  filter_upwards [gaussianComparison_eventually hv hweak (show 0 < ε / 3 by positivity),
    hmass, hr.eventually_lt_const (half_pos hδ), hc] with i hG hmass hr hc
  let X := centeredScore (g i) (n i) (m i) (R i) (center i)
  let Y := projectedScore (g i) (n i) (m i) (R i) (x i) (reference i)
  have hbad : (walkLaw (g i) (n i) (m i)).toMeasure.real {w | δ < |X w - Y w|} ≤ ε / 3 := by
    refine (measureReal_mono ?_).trans hmass
    intro w hw
    change δ < |X w - Y w| at hw
    change M < |massFluctuation (s := setting i) (n i) (m i) (R i) (x i) w|
    by_contra! h
    have herror := centeredScore_error (g i) (n i) (m i) (hR i) (x i) (reference i) (center i) w h
    change |X w - Y w| ≤ ((mesh i).rate * M ^ 2 + Real.log 2) / R i +
      |(reference i - R i ^ 2 * (mesh i).rate * (x i) ^ 2) / R i - center i| at herror
    have hrate : (mesh i).rate ≤ 4 * Real.pi := (mesh i).allowed.2.2.2.2.1.2.le
    have hround : ((mesh i).rate * M ^ 2 + Real.log 2) / R i ≤
        (4 * Real.pi * M ^ 2 + Real.log 2) / R i :=
      div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_right hrate (sq_nonneg M)) _) (hR i).le
    linarith only [hw, herror, hr, hc, hround]
  have h := gaussianComparison_of_transport (g i) (n i) (m i) X Y hv hδ.le hG hbad
  intro y
  exact ⟨(h y).1.trans (by change ε / 3 + K * δ + ε / 3 ≤ ε; linarith),
    (h y).2.trans (by change ε / 3 + K * δ + ε / 3 ≤ ε; linarith)⟩


/-- The closed tie window uses one closed and one open CDF evaluation. -/
theorem gaussian_window_le {μ : ProbabilityMeasure ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) {error : ℝ} (hG : GaussianComparison μ v error) {l r : ℝ} (hlr : l ≤ r) :
    (μ : Measure ℝ).real (Icc l r) ≤ thermalPeakGaussianDensityBound v * (r - l) + 2 * error := by
  have he : Icc l r = Iic r \ Iio l := by ext z; simp
  rw [he, measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hlr)) measurableSet_Iio]
  linarith only [(abs_le.mp (hG r).1).2, (abs_le.mp (hG l).2).1, score_gaussianCdf_sub hv hlr]

/-- The open and closed CDFs bound the exact atom at the threshold. -/
theorem gaussian_atom_le {μ : ProbabilityMeasure ℝ} {v : ℝ≥0}
    {error : ℝ} (hG : GaussianComparison μ v error) (y : ℝ) :
    (μ : Measure ℝ).real {y} ≤ 2 * error := by
  rw [← Iic_sdiff_Iio_same (a := y),
    measureReal_sdiff (Iio_subset_Iic_self (a := y)) measurableSet_Iio]
  linarith only [(abs_le.mp (hG y).1).2, (abs_le.mp (hG y).2).1]

/-- Mean of the normalized clipped score after shifting it by the
local capacity decrease plus surprisal production. -/
def clippedMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (q : ℝ) : ℝ :=
  ∫ w, min (X w + q) 0 ∂μ

/-- Two neighboring entropy slope tests calibrate the strict survival
probability. Equality at zero has its own explicit error budget. -/
theorem strict_nearPeak_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (hXi : Integrable X μ)
    {a b u loss tie atom : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (htie : μ.real {w | |X w| ≤ (a + b) * u} ≤ tie)
    (hatom : μ.real {w | X w = 0} ≤ atom)
    (hplus : -a * u + clippedMean μ X ((a + b) * u) - clippedMean μ X 0 ≤ loss)
    (hminus : a * u + clippedMean μ X ((a + b) * (-u)) - clippedMean μ X 0 ≤ loss) :
    |μ.real {w | 0 < X w} - b / (a + b)| ≤ loss / (u * (a + b)) + tie + atom := by
  let z := (a + b) * u
  have hz : 0 < z := mul_pos hab hu
  have htie' : μ.real {w | |X w| ≤ (a + b) * u} ≤ (tie / z) * ((a + b) * u) := by
    change μ.real {w | |X w| ≤ z} ≤ (tie / z) * z
    rwa [div_mul_cancel₀ _ hz.ne']
  have h := nearPeak_probability_error μ X hX hXi hu hab htie'
    (by simpa only [clippedMean, add_zero] using hplus)
    (by simpa only [clippedMean, add_zero] using hminus)
  have hbudget : (loss / u + (tie / z) * (a + b) ^ 2 * u) / (a + b) =
      loss / (u * (a + b)) + tie := by
    unfold z
    field_simp
  rw [hbudget] at h
  have he : {w | 0 < X w} = {w | X w ≤ 0}ᶜ := by ext w; simp
  have ha : {w | X w = 0} = {w | X w ≤ 0} \ {w | X w < 0} := by
    ext w
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hc : MeasurableSet {w | X w ≤ 0} := measurableSet_le hX measurable_const
  have ho : MeasurableSet {w | X w < 0} := measurableSet_lt hX measurable_const
  have hdiff := measureReal_sdiff (μ := μ) (show {w | X w < 0} ⊆ {w | X w ≤ 0}
    from fun w hw => show X w ≤ 0 from le_of_lt (show X w < 0 from hw)) ho
  rw [← ha] at hdiff
  have hstrict : μ.real {w | 0 < X w} = 1 - μ.real {w | X w ≤ 0} := by
    rw [he, measureReal_compl hc]
    simp [measureReal_def]
  have hgap : |μ.real {w | 0 < X w} - (1 - μ.real {w | X w < 0})| ≤ atom := by
    rw [hstrict, sub_sub_sub_cancel_left, ← neg_sub, ← hdiff, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact hatom
  exact (abs_sub_le _ (1 - μ.real {w | X w < 0}) _).trans
    (by linarith only [hgap, h])

variable {c : Constants} {x : Realized c} {f : Factors x} {v : Field x} {J : ℝ}
variable {B : QG.Canonical.BH.System v f J F}

/-- The canonical strict score complements the closed CDF at its exact
old-surprisal threshold. -/
theorem score_eq_one_sub_closed (P : Opening B s) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (center b : ℝ) :
    score P n m b = 1 -
      (observableLaw P.gates n m (centeredScore P.gates n m R center) : Measure ℝ).real
        (Iic (-b / R - center)) := by
  rw [score_eq_probability, observableLaw_apply _ _ _ _ measurableSet_Iic]
  have he : thresholdEvent P.gates n m b =
      (centeredScore P.gates n m R center ⁻¹' Iic (-b / R - center))ᶜ := by
    ext w
    simp only [thresholdEvent, mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_Iic, not_le,
      centeredScore, sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hR]
    constructor <;> intro hh <;> linarith
  rw [thresholdProbability, ← measureReal_def, he, measureReal_compl (by trivial)]
  simp [measureReal_def]

/-- The strict score is uniformly calibrated with the Gaussian survival
probability, including when the old surprisal varies with the radius. -/
theorem score_gaussian_error (P : Opening B s) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (center : ℝ) {v : ℝ≥0} {error : ℝ}
    (hG : GaussianComparison (observableLaw P.gates n m (centeredScore P.gates n m R center)) v error)
    (b : ℝ) :
    |score P n m b - (1 - cdf (gaussianReal 0 v) (-b / R - center))| ≤ error := by
  rw [score_eq_one_sub_closed P n m hR, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (hG _).1


private theorem centeredGaussian_survival_eq_cdf {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    1 - cdf (gaussianReal 0 v) y = cdf (gaussianReal 0 v) (-y) := by
  let μ := gaussianReal 0 v
  have hcomp := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iio (a := y))
  rw [compl_Iio] at hcomp
  change 1 - cdf μ y = cdf μ (-y)
  rw [← score_gaussianIio hv, cdf_eq_real]
  have hmap : μ.map (fun x => -x) = μ := by
    unfold μ
    rw [gaussianReal_map_neg, neg_zero]
  have hr : μ.real (Iic (-y)) = μ.real (Ici y) := by
    calc
      _ = (μ.map (fun x => -x)).real (Iic (-y)) := by rw [hmap]
      _ = _ := by
        rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
  rw [hr]
  have htotal : μ.real univ = 1 := by simp [measureReal_def]
  rw [htotal] at hcomp
  linarith only [hcomp]

/-- The Gaussian prediction can be evaluated at the sum of the finite
center and the normalized old surprisal, as in the normal formula in Volume V. -/
theorem score_gaussian_cdf_error (P : Opening B s) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (center : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {error : ℝ}
    (hG : GaussianComparison (observableLaw P.gates n m (centeredScore P.gates n m R center)) v error)
    (b : ℝ) :
    |score P n m b - cdf (gaussianReal 0 v) (center + b / R)| ≤ error := by
  have h := score_gaussian_error P n m hR center hG b
  rw [centeredGaussian_survival_eq_cdf hv,
    show -(-b / R - center) = center + b / R by ring] at h
  exact h

section Aggregate

open TerminalOldScore QG.Scalar.Microscopic

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

private theorem bareEigenvalue_nonneg (a : Live B) (ha : 0 < Z.bareWeight a)
    (j : Fin (T.atKey a).orient) : 0 ≤ bareEigenvalue Z a j := by
  unfold bareEigenvalue gramEigenvalue
  exact div_nonneg ((Matrix.posSemidef_gram ℂ (Z.bareOld a)).eigenvalues_nonneg j) ha.le

/-- Average over the exact bare setting weights and full old Gram spectrum. -/
def oldAverage (φ : ∀ a : Live B, Fin (T.atKey a).orient → ℝ) : ℝ :=
  ∑ a ∈ Z.settings, if 0 < Z.bareWeight a then
    Z.bareWeight a * ∑ j, bareEigenvalue Z a j * φ a j
  else 0

theorem oldAverage_one :
    oldAverage Z (fun _ _ => 1) = ∑ a ∈ Z.settings, Z.bareWeight a := by
  unfold oldAverage
  apply Finset.sum_congr rfl
  intro a _
  by_cases hw : 0 < Z.bareWeight a
  · simp only [hw, ite_true, mul_one]
    unfold bareEigenvalue
    rw [← Finset.sum_div]
    calc
      _ = Z.bareWeight a * (Z.bareWeight a / Z.bareWeight a) :=
        congrArg (fun t : ℝ => Z.bareWeight a * (t / Z.bareWeight a))
          (gramEigenvalue_sum (H := OldSpectrum.carrier x.H) (Z.bareOld a))
      _ = _ := by rw [div_self hw.ne', mul_one]
  · have hw₀ : 0 ≤ Z.bareWeight a := by rw [Z.bareWeight_eq]; positivity
    rw [ite_eq_right hw, le_antisymm (le_of_not_gt hw) hw₀]

private theorem oldAverage_abs_sub_le
    (φ ψ E : ∀ a : Live B, Fin (T.atKey a).orient → ℝ)
    (hE : ∀ a ∈ Z.settings, 0 < Z.bareWeight a → ∀ j, |φ a j - ψ a j| ≤ E a j) :
    |oldAverage Z φ - oldAverage Z ψ| ≤ oldAverage Z E := by
  unfold oldAverage
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  by_cases hw : 0 < Z.bareWeight a
  · simp only [hw, ite_true, ← mul_sub, abs_mul, abs_of_pos hw, ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hw.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (bareEigenvalue_nonneg Z a hw j)]
    exact mul_le_mul_of_nonneg_left (hE a ha hw j) (bareEigenvalue_nonneg Z a hw j)
  · simp [hw]

/-- The Gaussian prediction at each exact bare old surprisal and date. -/
def walkGaussianProb (center : Live B → ℝ) (variance : Live B → ℝ≥0) : ℝ :=
  oldAverage Z (fun a j => 1 - cdf (gaussianReal 0 (variance a))
    (Real.log (bareEigenvalue Z a j) / R - center a))

/-- The exact canonical walk probability inherits the weighted CDF
budgets of the original walks at the common cut. -/
theorem walkProb_gaussian_error (y : ℝ) (hR : 0 < R)
    (center : Live B → ℝ) (variance : Live B → ℝ≥0) (error : Live B → ℝ)
    (hG : ∀ a ∈ Z.settings, 0 < Z.bareWeight a →
      let P := T.atKey a
      let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
      GaussianComparison (observableLaw P.gates n P.initial
        (centeredScore P.gates n P.initial R (center a))) (variance a) (error a)) :
    |walkProb Z y - walkGaussianProb Z center variance| ≤ oldAverage Z (fun a _ => error a) := by
  unfold walkGaussianProb
  change |oldAverage Z (fun a j =>
    thresholdProbability (T.atKey a).gates
      (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
      (T.atKey a).initial (-Real.log (bareEigenvalue Z a j))) - _| ≤ _
  apply oldAverage_abs_sub_le
  intro a ha hw j
  have he := score_gaussian_error (T.atKey a) _ _ hR (center a) (hG a ha hw)
    (-Real.log (bareEigenvalue Z a j))
  rw [score_eq_probability, neg_neg] at he
  exact he


private theorem oldAverage_mono
    {φ ψ : ∀ a : Live B, Fin (T.atKey a).orient → ℝ}
    (hE : ∀ a ∈ Z.settings, 0 < Z.bareWeight a → ∀ j, φ a j ≤ ψ a j) :
    oldAverage Z φ ≤ oldAverage Z ψ := by
  apply Finset.sum_le_sum
  intro a ha
  by_cases hw : 0 < Z.bareWeight a
  · simp only [hw, ite_true]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hE a ha hw j)
        (bareEigenvalue_nonneg Z a hw j)) hw.le
  · simp [hw]

private def oldColumnLaw (y : ℝ) (a : Live B) (j : Fin (T.atKey a).orient) :
    ProbabilityMeasure ℝ :=
  let P := T.atKey a
  let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
  observableLaw P.gates n P.initial
    (fun w => centeredScore P.gates n P.initial R 0 w - Real.log (bareEigenvalue Z a j) / R)

private theorem oldColumnLaw_apply (y : ℝ) (a : Live B) (j : Fin (T.atKey a).orient)
    (center : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    let P := T.atKey a
    let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
    (oldColumnLaw Z y a j : Measure ℝ).real S =
      (observableLaw P.gates n P.initial (centeredScore P.gates n P.initial R center) : Measure ℝ).real
        ((fun z : ℝ => z - (Real.log (bareEigenvalue Z a j) / R - center)) ⁻¹' S) := by
  dsimp only
  unfold oldColumnLaw
  rw [observableLaw_apply _ _ _ _ hS, observableLaw_apply _ _ _ _ ((by fun_prop : Measurable
    (fun z : ℝ => z - (Real.log (bareEigenvalue Z a j) / R - center))) hS)]
  congr 1
  ext w
  simp only [mem_preimage]
  let P := T.atKey a
  let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
  have he : centeredScore P.gates n P.initial R 0 w - Real.log (bareEigenvalue Z a j) / R =
      centeredScore P.gates n P.initial R center w -
        (Real.log (bareEigenvalue Z a j) / R - center) := by
    unfold centeredScore
    ring
  exact Iff.of_eq (congrArg (fun v : ℝ => v ∈ S) he)

/-- The bare mixture of the actual signed scores at this completed cut,
in fluctuation units and with the old surprisal included. -/
def walkScoreMeasure (y : ℝ) : Measure ℝ :=
  ∑ a ∈ Z.settings, if 0 < Z.bareWeight a then
    ∑ j : Fin (T.atKey a).orient,
      (Real.toNNReal (Z.bareWeight a * bareEigenvalue Z a j)) •
        (oldColumnLaw Z y a j : Measure ℝ)
  else 0

private theorem real_finsetSum {ι : Type*} (I : Finset ι) (μ : ι → Measure ℝ)
    (hμ : ∀ i ∈ I, IsFiniteMeasure (μ i)) (S : Set ℝ) :
    (∑ i ∈ I, μ i).real S = ∑ i ∈ I, (μ i).real S := by
  rw [measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i hi => @measure_ne_top _ _ (μ i) (hμ i hi) S)]
  rfl

private theorem walkScoreMeasure_apply (y : ℝ) (S : Set ℝ) :
    (walkScoreMeasure Z y).real S =
      oldAverage Z (fun a j => (oldColumnLaw Z y a j : Measure ℝ).real S) := by
  unfold walkScoreMeasure oldAverage
  rw [real_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases hw : 0 < Z.bareWeight a
    · simp only [hw, ite_true]
      rw [real_finsetSum, Finset.mul_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg hw.le
          (bareEigenvalue_nonneg Z a hw j)), mul_assoc]
      · intro j _
        infer_instance
    · simp [hw]
  · intro a _
    split <;> infer_instance

private theorem walkScoreMeasure_isProbabilityMeasure (y : ℝ)
    (hmass : oldAverage Z (fun _ _ => 1) = 1) : IsProbabilityMeasure (walkScoreMeasure Z y) := by
  have hreal := walkScoreMeasure_apply Z y univ
  have hfinite : IsFiniteMeasure (walkScoreMeasure Z y) := by
    let ν (a : Live B) : Measure ℝ := if 0 < Z.bareWeight a then
      ∑ j : Fin (T.atKey a).orient, Real.toNNReal (Z.bareWeight a * bareEigenvalue Z a j) •
        (oldColumnLaw Z y a j : Measure ℝ) else 0
    let (a : Live B) : IsFiniteMeasure (ν a) := by unfold ν; split <;> infer_instance
    change IsFiniteMeasure (∑ a ∈ Z.settings, ν a)
    infer_instance
  refine ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).1 ?_⟩
  rw [← measureReal_def, hreal, ENNReal.toReal_one, ← hmass]
  congr 1
  funext a j
  simp [measureReal_def]

/-- The exact aggregate walk probability is the strict positive mass of
the signed-score mixture even when the total bare mass is below one. -/
theorem walkProb_eq_walkScoreMeasure (y : ℝ) (hR : 0 < R) :
    walkProb Z y = (walkScoreMeasure Z y).real (Ioi 0) := by
  rw [walkScoreMeasure_apply]
  change oldAverage Z (fun a j =>
    thresholdProbability (T.atKey a).gates
      (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
      (T.atKey a).initial (-Real.log (bareEigenvalue Z a j))) = _
  congr 1
  funext a j
  rw [← score_eq_probability (T.atKey a), score_eq_one_sub_closed (T.atKey a) _ _ hR 0,
    oldColumnLaw_apply Z y a j 0 measurableSet_Ioi, neg_neg]
  rw [show (fun z : ℝ => z - (Real.log (bareEigenvalue Z a j) / R - 0)) ⁻¹' Ioi 0 =
    (Iic (Real.log (bareEigenvalue Z a j) / R - 0))ᶜ by ext z; simp]
  rw [measureReal_compl measurableSet_Iic]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Near-maximum comparison for the normalized bare mixture. The two supplied
slope tests include the physical entropy comparison and the local changes
of capacity and production. Both bounds charge the atom at the strict cut. -/
theorem walkProb_nearPeak_error (y : ℝ) (hR : 0 < R)
    (center : Live B → ℝ) (variance : Live B → ℝ≥0) (error : Live B → ℝ)
    (hv : ∀ a ∈ Z.settings, 0 < Z.bareWeight a → variance a ≠ 0)
    (hG : ∀ a ∈ Z.settings, 0 < Z.bareWeight a →
      let P := T.atKey a
      let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
      GaussianComparison (observableLaw P.gates n P.initial
        (centeredScore P.gates n P.initial R (center a))) (variance a) (error a))
    (hmass : oldAverage Z (fun _ _ => 1) = 1)
    (hXi : Integrable id (walkScoreMeasure Z y))
    {α β u loss : ℝ} (hu : 0 < u) (hab : 0 < α + β)
    (hplus : -α * u + clippedMean (walkScoreMeasure Z y) id ((α + β) * u) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss)
    (hminus : α * u + clippedMean (walkScoreMeasure Z y) id ((α + β) * (-u)) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) :
    let tie := oldAverage Z (fun a _ =>
      2 * thermalPeakGaussianDensityBound (variance a) * ((α + β) * u) + 2 * error a)
    let atom := oldAverage Z (fun a _ => 2 * error a)
    |walkProb Z y - β / (α + β)| ≤ loss / (u * (α + β)) + tie + atom ∧
    |walkGaussianProb Z center variance - β / (α + β)| ≤
      loss / (u * (α + β)) + tie + atom + oldAverage Z (fun a _ => error a) := by
  let μ := walkScoreMeasure Z y
  let : IsProbabilityMeasure μ := walkScoreMeasure_isProbabilityMeasure Z y hmass
  let r := (α + β) * u
  let tie := oldAverage Z (fun a _ => 2 * thermalPeakGaussianDensityBound (variance a) * r + 2 * error a)
  let atom := oldAverage Z (fun a _ => 2 * error a)
  have hr : 0 ≤ r := (mul_pos hab hu).le
  have hwindow : μ.real {z : ℝ | |id z| ≤ r} ≤ tie := by
    change (walkScoreMeasure Z y).real {z : ℝ | |z| ≤ r} ≤ tie
    rw [walkScoreMeasure_apply]
    apply oldAverage_mono
    intro a ha hw j
    let θ := Real.log (bareEigenvalue Z a j) / R - center a
    rw [oldColumnLaw_apply Z y a j (center a) (show MeasurableSet {z : ℝ | |z| ≤ r}
      from measurableSet_le measurable_id.abs measurable_const)]
    change (observableLaw _ _ _ _ : Measure ℝ).real
      ((fun z => z - θ) ⁻¹' {z : ℝ | |z| ≤ r}) ≤ _
    rw [show (fun z => z - θ) ⁻¹' {z : ℝ | |z| ≤ r} = Icc (θ - r) (θ + r) by
      ext z
      change |z - θ| ≤ r ↔ θ - r ≤ z ∧ z ≤ θ + r
      rw [abs_le]
      constructor <;> intro hh <;> exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩]
    have hwnd := gaussian_window_le (hv a ha hw) (hG a ha hw) (show θ - r ≤ θ + r by linarith)
    exact hwnd.trans_eq (by ring)
  have hzero : μ.real {z : ℝ | id z = 0} ≤ atom := by
    change (walkScoreMeasure Z y).real ({0} : Set ℝ) ≤ atom
    rw [walkScoreMeasure_apply]
    apply oldAverage_mono
    intro a ha hw j
    let θ := Real.log (bareEigenvalue Z a j) / R - center a
    rw [oldColumnLaw_apply Z y a j (center a) (measurableSet_singleton _)]
    change (observableLaw _ _ _ _ : Measure ℝ).real ((fun z => z - θ) ⁻¹' ({0} : Set ℝ)) ≤ _
    rw [show (fun z => z - θ) ⁻¹' ({0} : Set ℝ) = {θ} by ext z; simp [sub_eq_zero]]
    exact gaussian_atom_le (hG a ha hw) θ
  have hnear := strict_nearPeak_error μ id measurable_id hXi hu hab hwindow hzero hplus hminus
  change |μ.real (Ioi 0) - β / (α + β)| ≤ _ at hnear
  rw [← walkProb_eq_walkScoreMeasure Z y hR] at hnear
  refine ⟨hnear, (abs_sub_le _ (walkProb Z y) _).trans ?_⟩
  have hgauss := walkProb_gaussian_error Z y hR center variance error hG
  rw [abs_sub_comm] at hgauss
  linarith only [hnear, hgauss]

end Aggregate

end QG.Scalar.Evaporation.TerminalWalkCalibration

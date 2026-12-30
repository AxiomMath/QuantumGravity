import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Geometry.Dirichlet.SolvedCurve

/-! Bounded phase multipliers for the spatial frequency cut. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

private def mulAmp (w : Space3 → ℂ) (y : Amp) : Amp := fun k => w k • y k

private theorem xWeight_mulAmp (m : ℕ) (w : Space3 → ℂ) (y : Amp) :
    xWeight m (mulAmp w y) = mulAmp w (xWeight m y) := by
  funext k
  exact smul_comm _ _ _

private theorem mulAmp_X {m : ℕ} {y : Amp} (hy : X m y) {w : Space3 → ℂ}
    {R : ℝ} (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) : X m (mulAmp w y) := by
  rw [X, xWeight_mulAmp]
  refine ⟨fun i => ((hy.1 i).norm.const_mul R).mono'
    (hw.aestronglyMeasurable.mul (hy.1 i).aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards with k
    change ‖w k * xWeight m y k i‖ ≤ R * ‖xWeight m y k i‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hR k) (norm_nonneg _)
  · filter_upwards [hy.2] with k hk
    exact Boson.screen_smul _ hk

def mulPhase {w : Space3 → ℂ} {R : ℝ}
    (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) : Phase →L[ℝ] Phase :=
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable R (Eventually.of_forall hR)
  let M := (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) (h.toLp w)).restrictScalars ℝ
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

theorem mulPhase_ae {w : Space3 → ℂ} {R : ℝ}
    (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) (p : Phase) (i : Component) :
    ⇑(mulPhase hw hR p i) =ᵐ[volume] fun k => w k * p i k := by
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable R (Eventually.of_forall hR)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp w) (p i)).trans
    (h.coeFn_toLp.mono fun k hk => by
      change h.toLp w k * p i k = _
      rw [hk])

theorem mulPhase_opNorm {w : Space3 → ℂ} {R : ℝ}
    (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) : ‖mulPhase hw hR‖ ≤ R := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hR₀ fun p => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR₀ (norm_nonneg _))).mpr fun i => ?_
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (f := mulPhase hw hR p i) (g := p i) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hR₀)
  filter_upwards [mulPhase_ae hw hR p i] with k hk
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (hR k) (norm_nonneg _)

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem mulPhase_apply {w : Space3 → ℂ} {R : ℝ} {m : ℕ} {y : Amp}
    (hw : Measurable w) (hR : ∀ k, ‖w k‖ ≤ R) (hy : X m y) :
    mulPhase hw hR (coordinates m y) = coordinates m (mulAmp w y) := by
  funext i
  apply Lp.ext
  filter_upwards [mulPhase_ae hw hR (coordinates m y) i, coordinates_ae hy i,
    coordinates_ae (mulAmp_X hy hw hR) i] with k hk hp hq
  rw [hk, hp, hq, xWeight_mulAmp]
  rfl

private def cutSymbol (n : ℕ) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (fun _ => 1)

private theorem cutSymbol_measurable (n : ℕ) : Measurable (cutSymbol n) :=
  measurable_const.indicator measurableSet_ball

private theorem cutSymbol_bound (n : ℕ) (k : Space3) : ‖cutSymbol n k‖ ≤ 1 := by
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [cutSymbol, hk]

private theorem mulAmp_cutSymbol (n : ℕ) (y : Amp) :
    mulAmp (cutSymbol n) y = energyCutoff n y := by
  classical
  funext k
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [mulAmp, cutSymbol, energyCutoff, hk]

/-- The spectral cutoff on completed phase coordinates. -/
def cutP (n : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (cutSymbol_measurable n) (cutSymbol_bound n)

theorem cutP_apply (n : ℕ) {m : ℕ} {y : Amp} (hy : X m y) :
    cutP n (coordinates m y) = coordinates m (energyCutoff n y) := by
  unfold cutP
  rw [mulPhase_apply _ _ hy, mulAmp_cutSymbol]

theorem cutP_opNorm (n : ℕ) : ‖cutP n‖ ≤ 1 :=
  mulPhase_opNorm (cutSymbol_measurable n) (cutSymbol_bound n)

theorem energyCutoff_idem (n : ℕ) (y : Amp) :
    energyCutoff n (energyCutoff n y) = energyCutoff n y := by
  classical
  funext k
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;> simp [energyCutoff, hk]

private def cutGeneratorSymbol (n : ℕ) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator (fun k => -Complex.I * (‖k‖ : ℂ))

private theorem cutGeneratorSymbol_measurable (n : ℕ) : Measurable (cutGeneratorSymbol n) :=
  (show Measurable (fun k : Space3 => -Complex.I * (‖k‖ : ℂ)) by fun_prop).indicator measurableSet_ball

private theorem cutGeneratorSymbol_bound (n : ℕ) (k : Space3) :
    ‖cutGeneratorSymbol n k‖ ≤ n := by
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · simpa [cutGeneratorSymbol, hk, norm_mul] using (mem_ball_zero_iff.mp hk).le
  · simp [cutGeneratorSymbol, hk]

private theorem mulAmp_cutGeneratorSymbol (n : ℕ) (y : Amp) :
    mulAmp (cutGeneratorSymbol n) y = vectorField (energyCutoff n y) := by
  classical
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [mulAmp, cutGeneratorSymbol, vectorField, energyCutoff, hk, Pi.smul_apply]

/-- The bounded Hamiltonian generator with the spectral cutoff inserted. -/
def cutJ (n : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (cutGeneratorSymbol_measurable n) (cutGeneratorSymbol_bound n)

theorem cutJ_opNorm (n : ℕ) : ‖cutJ n‖ ≤ n :=
  mulPhase_opNorm (cutGeneratorSymbol_measurable n) (cutGeneratorSymbol_bound n)

theorem cutJ_apply (n : ℕ) {m : ℕ} {y : Amp} (hy : X m y) :
    cutJ n (coordinates m y) = coordinates m (vectorField (energyCutoff n y)) := by
  unfold cutJ
  rw [mulPhase_apply _ _ hy, mulAmp_cutGeneratorSymbol]

theorem cutJ_X (n : ℕ) {m : ℕ} {y : Amp} (hy : X m y) :
    X m (vectorField (energyCutoff n y)) := by
  rw [← mulAmp_cutGeneratorSymbol]
  exact mulAmp_X hy (cutGeneratorSymbol_measurable n) (cutGeneratorSymbol_bound n)

theorem cutJ_smooth (n : ℕ) {y : Amp} (hy : X 2 y) :
    SmoothEnergy (vectorField (energyCutoff n y)) := by
  intro m
  rw [← energyCutoff_idem n y]
  exact cutJ_X n (energyCutoff_smooth hy n m)

theorem energyCutoff_vectorField (n : ℕ) (y : Amp) :
    energyCutoff n (vectorField y) = vectorField (energyCutoff n y) := by
  classical
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
    simp [energyCutoff, hk, vectorField]

theorem pairAmp_cutJ_self (n : ℕ) (y : Amp) :
    (pairAmp y (vectorField (energyCutoff n y))).re = 0 := by
  have he : pairAmp y (vectorField (energyCutoff n y)) =
      pairAmp (energyCutoff n y) (vectorField (energyCutoff n y)) := by
    apply integral_congr_ae
    refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
    classical
    by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ) <;>
      simp [energyCutoff, vectorField, hk]
  rw [he]
  linarith [vectorField_pair_skew (energyCutoff n y) (energyCutoff n y)]

private def cutWeightSymbol (n m : ℕ) : Space3 → ℂ :=
  (Metric.ball (0 : Space3) (n : ℝ)).indicator
    (fun k => ((bracket k ^ m / bracket k ^ 2 : ℝ) : ℂ))

private theorem cutWeightSymbol_measurable (n m : ℕ) : Measurable (cutWeightSymbol n m) :=
  (show Measurable (fun k : Space3 => ((bracket k ^ m / bracket k ^ 2 : ℝ) : ℂ)) by
    unfold bracket
    fun_prop).indicator measurableSet_ball

private theorem cutWeightSymbol_bound (n m : ℕ) (k : Space3) :
    ‖cutWeightSymbol n m k‖ ≤ Real.sqrt (1 + (n : ℝ) ^ 2) ^ m := by
  classical
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have hbr : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖k‖])
    have hbr₀ : 0 ≤ bracket k := zero_le_one.trans hbr
    have hb : bracket k ≤ Real.sqrt (1 + (n : ℝ) ^ 2) := by
      have hn := (mem_ball_zero_iff.mp hk).le
      unfold bracket
      apply Real.sqrt_le_sqrt
      gcongr
    rw [cutWeightSymbol, Set.indicator_of_mem hk, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hbr₀ m) (sq_nonneg _))]
    exact (div_le_self (pow_nonneg hbr₀ m) (one_le_pow₀ hbr)).trans
      (pow_le_pow_left₀ hbr₀ hb m)
  · rw [cutWeightSymbol, Set.indicator_of_notMem hk, norm_zero]
    positivity

/-- The bounded transfer from order-two to order-m coordinates after
cutting off the physical frequency. -/
def cutWeightCoordinates (n m : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (cutWeightSymbol_measurable n m) (cutWeightSymbol_bound n m)

theorem cutWeightCoordinates_opNorm (n m : ℕ) :
    ‖cutWeightCoordinates n m‖ ≤ Real.sqrt (1 + (n : ℝ) ^ 2) ^ m :=
  mulPhase_opNorm (cutWeightSymbol_measurable n m) (cutWeightSymbol_bound n m)

theorem cutWeightCoordinates_apply (n m : ℕ) {y : Amp} (hy : X 2 y) :
    cutWeightCoordinates n m (coordinates 2 y) = coordinates m (energyCutoff n y) := by
  classical
  funext i
  apply Lp.ext
  filter_upwards [mulPhase_ae (cutWeightSymbol_measurable n m) (cutWeightSymbol_bound n m)
    (coordinates 2 y) i, coordinates_ae hy i, coordinates_ae (energyCutoff_smooth hy n m) i]
    with k hk hp hq
  unfold cutWeightCoordinates
  rw [hk, hp, hq]
  by_cases hb : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have hpos : 0 < bracket k := by unfold bracket; positivity
    simp only [cutWeightSymbol, energyCutoff, Set.indicator_of_mem hb, xWeight, weightedAmp, Pi.smul_apply]
    rw [← Complex.real_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]
  · simp [cutWeightSymbol, energyCutoff, xWeight, weightedAmp, hb]

/-- A cutoff-supported order-two amplitude has finite weighted norms of every order. -/
theorem smoothEnergy_of_cutoff (n : ℕ) {y : Amp} (hy : X 2 y)
    (hc : energyCutoff n y =ᵐ[volume] y) : SmoothEnergy y :=
  fun m => x_of_ae (energyCutoff_smooth hy n m) hc

theorem cutWeightCoordinates_supported (n m : ℕ) {y : Amp} (hy : X 2 y)
    (hc : energyCutoff n y =ᵐ[volume] y) :
    cutWeightCoordinates n m (coordinates 2 y) = coordinates m y :=
  (cutWeightCoordinates_apply n m hy).trans
    (SmallBranch.coordinates_congr (energyCutoff_smooth hy n m) (smoothEnergy_of_cutoff n hy hc m) hc)

end QG.Scalar.Geometry.Dirichlet

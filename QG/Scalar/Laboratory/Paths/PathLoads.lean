import QG.ScalarModel.Entanglement
import QG.Boson.Boost
import QG.Boson.LabelBounds
import QG.Geometry.Hamiltonian.MixedVertex
import QG.Geometry.Hamiltonian.NewtonVertex
import QG.Geometry.Constraints.Weights

/-! Uniform small loads on the four path slots. -/

noncomputable section

open Filter MeasureTheory
open scoped BoundedContinuousFunction Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths
open QG.Boson

private def loadProfile (l : Layout) (s : Paths.Slot → ℝ) : Test :=
  ∑ i, s i • l.f i

private theorem continuous_loadLabel (l : Layout) :
    Continuous (fun s => momentumPulse (loadProfile l s)) := by
  have hp : Continuous (loadProfile l) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact continuous_const.prodMk (continuous_const.prodMk hp)

private theorem norm_le_labelWeight (k : Space3) : ‖k‖ ≤ labelWeight 1 k := by
  unfold labelWeight
  rw [pow_one]
  calc
    ‖k‖ ≤ 1 + ‖k‖ := by linarith
    _ ≤ (1 + ‖k‖) * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

private theorem sq_weightAmp (k : Space3) (w : Space3 → ℝ) (f : Amp) :
    sq (weightAmp w f) k = (w k)^2 * sq f k := by
  simp only [ScalarModel.sq, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

private def momentBound (c : Constants) (z : Label) : ℝ :=
  (c.hbar / c.mass)^2 * ‖ampLp (weightAmp (labelWeight 1) (amplitude c.hbar z))‖^2

private theorem moment_le_bound (c : Constants) (z : Label) :
    (∫ k, (c.hbar * ‖k‖ / c.mass)^2 * sq (amplitude c.hbar z) k) ≤ momentBound c z := by
  let f := amplitude c.hbar z
  let g := weightAmp (labelWeight 1) f
  have hf := amplitude_valid c.quantum z
  have hg := weighted_amplitude_valid 1 c.quantum z
  let a (k : Space3) := (c.hbar * ‖k‖ / c.mass)^2 * sq f k
  let d (k : Space3) := (c.hbar / c.mass)^2 * sq g k
  have hnonneg (k : Space3) : 0 ≤ a k := by
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle (k : Space3) : a k ≤ d k := by
    have hw := pow_le_pow_left₀ (norm_nonneg k) (norm_le_labelWeight k) 2
    have hsq : 0 ≤ sq f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [a, d, g]
    rw [sq_weightAmp, mul_div_right_comm, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hsq) (sq_nonneg _)
  have hd : Integrable d := (integrable_fibreNormSq hg).const_mul _
  have ha_meas : AEStronglyMeasurable a volume :=
    ((continuous_const.mul continuous_norm).div_const _ |>.pow 2).aestronglyMeasurable.mul
      (integrable_fibreNormSq hf).aestronglyMeasurable
  have ha : Integrable a := hd.mono' ha_meas <| Eventually.of_forall fun k => by
    rw [Real.norm_of_nonneg (hnonneg k)]
    exact hle k
  have hg_norm : (∫ k, sq g k) = ‖ampLp g‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ampLp_inner hg hg, pairAmp,
      ← integral_re (amplitude_integrable hg hg)]
    exact integral_congr_ae (Eventually.of_forall fun k => (pairFibre_self_re (g k)).symm)
  calc
    _ = ∫ k, a k := rfl
    _ ≤ ∫ k, d k := integral_mono ha hd hle
    _ = momentBound c z := by simp only [d, integral_const_mul, hg_norm, momentBound, g, f]

private theorem momentBound_continuous (c : Constants) : Continuous (momentBound c) :=
  continuous_const.mul ((weighted_amplitude_continuous 1 c.quantum).norm.pow 2)

private theorem momentBound_zero (c : Constants) : momentBound c 0 = 0 := by
  have hw : weightAmp (labelWeight 1) 0 = 0 := by
    funext k
    simp [weightAmp]
  simp [momentBound, amplitude_zero_label, hw]

private theorem newton_profile_bound {c : Constants} (C : Chart c) (p : Test) :
    (∀ x : Space3, Integrable (fun y => p y ^ 2 / (4 * Real.pi * ‖x - y‖))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, 0 ≤ newton p x ∧ newton p x ≤ B := by
  let z := momentumPulse p
  have hQ : QG.Geometry.quadraticSource z = fun y => (1 / 8) * p y ^ 2 := by
    funext y
    simp [QG.Geometry.quadraticSource, z, momentumPulse, QG.Geometry.tensorSquare,
      QG.Geometry.gradientSquare, QG.Geometry.curvCoeff_zero, QG.Geometry.partialD_zero]
    ring
  have hscale (x : Space3) :
      (fun y => (8 : ℝ) * (QG.Geometry.quadraticSource z y / (4 * Real.pi * ‖x - y‖))) =
        fun y => p y ^ 2 / (4 * Real.pi * ‖x - y‖) := by
    rw [hQ]
    funext y
    ring
  have hN : newton p = fun x => 8 * QG.Geometry.vertexU C z x := by
    funext x
    rw [(QG.Geometry.newton_vertex C z x).2, QG.Geometry.newton, ← integral_const_mul, hscale]
    rfl
  have hfall : QG.Geometry.Falls 3 (newton p) := by
    rw [hN]
    exact (((QG.Geometry.rayPot_end C z 2).scalar.field.div_const (c.kappa ^ 2)).scale 8)
  obtain ⟨F, hF⟩ := hfall.rep
  refine ⟨fun x => ?_, ‖F‖, norm_nonneg _, fun x => ⟨?_, ?_⟩⟩
  · rw [← hscale]
    exact ((QG.Geometry.newton_vertex C z x).1).const_mul _
  · exact integral_nonneg fun _ => by positivity
  · have hw₀ : 0 ≤ QG.Geometry.weight 3 x := by
      unfold QG.Geometry.weight
      positivity
    have hw₁ : QG.Geometry.weight 3 x ≤ 1 := by
      unfold QG.Geometry.weight
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
    calc
      newton p x = QG.Geometry.weight 3 x * F x := hF x
      _ ≤ QG.Geometry.weight 3 x * ‖F‖ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x)) hw₀
      _ ≤ ‖F‖ := mul_le_of_le_one_left (norm_nonneg _) hw₁

private theorem loadProfile_sq (l : Layout) (s : Paths.Slot → ℝ) (y : Space3) :
    loadProfile l s y ^ 2 = ∑ i, (s i)^2 * (l.f i y)^2 := by
  classical
  simp only [loadProfile, sum_apply, smul_apply, smul_eq_mul]
  by_cases h : ∃ i, l.f i y ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : Paths.Slot) (hji : j ≠ i) : l.f j y = 0 := by
      by_contra hj
      exact Set.disjoint_left.mp (l.separate hji)
        (subset_closure (by exact hj)) (subset_closure (by exact hi))
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hz j hji]) (by simp),
      Finset.sum_eq_single i (fun j _ hji => by simp [hz j hji]) (by simp), mul_pow]
  · push Not at h
    simp [h]

private theorem newton_loadProfile {c : Constants} (C : Chart c)
    (l : Layout) (s : Paths.Slot → ℝ) (x : Space3) :
    newton (loadProfile l s) x = ∑ i, (s i)^2 * newton (l.f i) x := by
  simp only [newton, loadProfile_sq, Finset.sum_div, mul_div_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    exact ((newton_profile_bound C (l.f i)).1 x).const_mul _

/-- At sufficiently small positive loads, the chart, Newton, and amplitude bounds
hold with one neighborhood for all coefficients in the unit box. -/
theorem eventually_smallLoads {c : Constants} (x : Realized c) (l : Layout)
    {b : ℝ} (hb : 0 < b) : ∀ᶠ r in 𝓝[>] 0, SmallLoads x l r b := by
  let C := x.Q.cutoff.chart
  let Z (s : Paths.Slot → ℝ) := momentumPulse (loadProfile l s)
  have hZ : Continuous Z := continuous_loadLabel l
  have hZ₀ : Z 0 = 0 := by
    simp [Z, loadProfile, momentumPulse]
  have hchart : ∀ᶠ s in 𝓝 0, smallData C.radius (Z s) :=
    (hZ.tendsto' 0 0 hZ₀).eventually (QG.Geometry.smallData_nhds C.radii.1)
  have hmoment : ∀ᶠ s in 𝓝 0, momentBound c (Z s) < b :=
    ((momentBound_continuous c).comp hZ).continuousAt.eventually_lt
      continuousAt_const (by change momentBound c (Z 0) < b; rwa [hZ₀, momentBound_zero])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hchart.and hmoment)
  choose B hB₀ hB using fun i : Paths.Slot => (newton_profile_bound C (l.f i)).2
  let bulk (r : ℝ) := 7 * Real.pi * c.G * (r^2 * ∑ i, B i)
  have hbulk : Continuous bulk := by unfold bulk; fun_prop
  have hbulk₀ : bulk 0 < 1 := by simp [bulk]
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, r < ε ∧ bulk r < 1 :=
    (continuous_id.continuousAt.eventually_lt continuousAt_const hε).and
      (hbulk.continuousAt.eventually_lt continuousAt_const hbulk₀)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr₀
  have hpos : 0 < r := hr₀
  intro t ht
  let s (i : Paths.Slot) := t i * r
  have hs (i : Paths.Slot) : |s i| ≤ r := by
    change |t i * r| ≤ r
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_left hpos.le (ht i)
  have hs_norm : ‖s‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hpos.le]
    exact hs
  have hs_ball : s ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hs_norm.trans_lt hr.1
  obtain ⟨hchart_s, hmoment_s⟩ := hball s hs_ball
  refine ⟨hchart_s, fun y => ?_, (moment_le_bound c (Z s)).trans_lt hmoment_s⟩
  change 7 * Real.pi * c.G * newton (loadProfile l s) y < 1
  have hsum : newton (loadProfile l s) y ≤ r^2 * ∑ i, B i := by
    rw [newton_loadProfile C, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi : (s i)^2 ≤ r^2 := by
      rw [← sq_abs (s i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
    exact mul_le_mul hsi (hB i y).2 (hB i y).1 (sq_nonneg _)
  have hG : 0 ≤ 7 * Real.pi * c.G :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) c.gravity.le
  exact (mul_le_mul_of_nonneg_left hsum hG).trans_lt hr.2

end QG.Scalar.Laboratory

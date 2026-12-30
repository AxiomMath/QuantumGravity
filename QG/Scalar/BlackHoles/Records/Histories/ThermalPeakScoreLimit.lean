import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakScoreLaw
import QG.Scalar.BlackHoles.Records.Histories.ThermalNoiseActualLimit

/-! The centered finite peak score and its nondegenerate thermal Gaussian limit. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal NNReal Matrix Interval RealInnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The deterministic finite score at a completed round, in fluctuation units. -/
def thermalPeakReferenceCenter (n : ℕ) : ℝ :=
  (thermalEntropyReference t (t.slots * n) -
    R ^ 2 * d.rate * (t.flow (thermalPrefixDate t (t.slots * n))) ^ 2) / R

private theorem score_dimension_rounding (d : Mesh) (R : ℝ) (s : ℕ) :
    |Real.log (D d R s : ℝ) - d.rate * massLevel d R s ^ 2| ≤ Real.log 2 := by
  let z := d.rate * massLevel d R s ^ 2
  let n := (D d R s : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (dim_pos d R s)
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr (dim_pos d R s)
  have hfloor : n = (⌊Real.exp z⌋₊ : ℝ) := rfl
  have hup : n ≤ Real.exp z := hfloor ▸ Nat.floor_le (Real.exp_nonneg _)
  have hlow : Real.exp z ≤ 2 * n := by
    have h := Nat.lt_floor_add_one (Real.exp z)
    rw [← hfloor] at h
    linarith
  change |Real.log n - z| ≤ _
  have hlogUp : Real.log n ≤ z := by simpa only [Real.log_exp] using Real.log_le_log hn hup
  have hlogLow : z ≤ Real.log 2 + Real.log n := by
    simpa only [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne'] using
      Real.log_le_log (Real.exp_pos z) hlow
  rw [abs_of_nonpos (sub_nonpos.mpr hlogUp)]
  linarith

/-- The actual centered score differs from the chronological linear fluctuation
by the capacity quadratic, the finite dimension rounding and the center offset. -/
theorem thermalPeakScore_eq_fluctuation (hR : 0 < R) (n : ℕ) (center : ℝ) (π : Path t) :
    let m := t.slots * n
    let X := thermalNoiseActualFluctuation t n π
    let x := t.flow (thermalPrefixDate t m)
    thermalPeakScore t m 0 π / R - center =
      (-2 * d.rate * x * X 0 + X 1) -
        d.rate * (X 0) ^ 2 / R +
        (d.rate * massLevel d R (prior t π m) ^ 2 -
          Real.log (D d R (prior t π m) : ℝ)) / R +
        (thermalPeakReferenceCenter t n - center) := by
  dsimp only
  unfold thermalPeakScore thermalPeakReferenceCenter thermalNoiseActualFluctuation
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (0 - Real.log (pathLaw t π (t.slots * n)) -
      Real.log (D d R (prior t π (t.slots * n)) : ℝ)) / R - center =
    (-2 * d.rate * t.flow (thermalPrefixDate t (t.slots * n)) *
      (R * (massLevel d R (prior t π (t.slots * n)) / R -
        t.flow (thermalPrefixDate t (t.slots * n)))) + _) -
      d.rate * (R * (massLevel d R (prior t π (t.slots * n)) / R -
        t.flow (thermalPrefixDate t (t.slots * n)))) ^ 2 / R +
      _ + _
  field_simp [hR.ne']
  ring

private theorem score_covarianceRate_pos (d : Mesh) (F : Barrier) {x : ℝ}
    (hx : 0 < x) :
    0 < thermalProjectedCovarianceRate d F (-2 * d.rate * x) 1 x := by
  let A := -2 * d.rate * x
  let f := thermalProjectedCovarianceModal d F A 1 x
  have hn (i : ModeIndex) (j : ℕ) := nThermal_pos d F hx i j
  have hnonneg (i : ModeIndex) (j : ℕ) : 0 ≤ f i j := by
    unfold f thermalProjectedCovarianceModal
    positivity [hn i j]
  have hmodal : 0 < f monopole 0 := by
    have hlog := Real.log_nonneg (show 1 ≤ 1 + (nThermal d F x monopole 0)⁻¹ by
      exact le_add_of_nonneg_right (inv_nonneg.mpr (hn monopole 0).le))
    have hrate := d.positive.2.2.2.2.2.1
    have hδ := d.positive.2.1
    have hA : 0 < -A := by
      dsimp only [A]
      linarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hrate) hx]
    have hsum : 0 < -A * (d.δ * (((0 : ℕ) : ℝ) + 1)) +
        1 * Real.log (1 + (nThermal d F x monopole 0)⁻¹) := by
      exact add_pos_of_pos_of_nonneg (mul_pos hA (mul_pos hδ (by norm_num))) (by simpa using hlog)
    unfold f thermalProjectedCovarianceModal
    exact mul_pos (mul_pos (hn monopole 0) (by linarith [hn monopole 0]))
      (sq_pos_of_pos hsum)
  obtain ⟨C, hC, ρ, hρ, h⟩ := thermalProjectedCovarianceModal_decay d hx A 1
  have hs : Summable (f monopole) := by
    refine ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left (C * ρ)).of_nonneg_of_le
      (hnonneg monopole) fun j => ?_
    rw [mul_assoc, mul_comm ρ, ← pow_succ]
    exact (h F monopole j le_rfl).2
  have hmono : 0 < ∑' j, f monopole j :=
    hmodal.trans_le (hs.le_tsum 0 (fun j _ => hnonneg monopole j))
  have hmenu : monopole ∈ d.list := d.positive.1.1
  have hτ : 0 < τ₀ d := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  unfold thermalProjectedCovarianceRate
  exact div_pos (hmono.trans_le (Finset.single_le_sum
    (fun i _ => tsum_nonneg (hnonneg i)) hmenu)) hτ

/-- The monopole contributes a strictly positive score variance as soon as the
live initial and terminal masses are strictly separated. -/
theorem thermalPeakScoreCovariance_pos (d : Mesh) (F : Barrier) {terminal initial : ℝ}
    (hθ : d.θ ≤ terminal) (hmass : terminal < initial) :
    0 < thermalNoiseCovarianceMass d F ![-2 * d.rate * terminal, 1] terminal initial := by
  let row : Fin 2 → ℝ := ![-2 * d.rate * terminal, 1]
  let g := thermalNoiseCovarianceMassDensity d F row terminal
  have hg : Continuous g := by
    change Continuous (Function.uncurry (thermalNoiseCovarianceMassDensity d F row) ∘
      fun x : ℝ => (terminal, x))
    exact (thermalNoiseCovarianceMassDensity_continuous d F row).comp
      (continuous_const.prodMk continuous_id)
  have hpos := d.positive.2.2.2.1.1.trans_le hθ
  have hd := drift_pos d F hpos
  have hpoint : 0 < g terminal := by
    dsimp only [g, thermalNoiseCovarianceMassDensity, thermalNoiseCovarianceKernel]
    rw [max_eq_right hθ, sub_self, zero_div, div_self hd.ne', mul_zero, add_zero, mul_one]
    exact div_pos (score_covarianceRate_pos d F hpos) hd
  apply intervalIntegral.integral_pos hmass hg.continuousOn
  · exact fun x _ => thermalNoiseCovarianceMassDensity_nonneg d F row terminal x
  · exact ⟨terminal, ⟨le_rfl, hmass.le⟩, hpoint⟩

/-- The variance in the scalar peak law, in the radius-normalized score units. -/
def thermalPeakScoreVariance (d : Mesh) (F : Barrier) (terminal initial : ℝ) : ℝ≥0 :=
  (thermalNoiseCovarianceMass d F ![-2 * d.rate * terminal, 1] terminal initial).toNNReal

theorem thermalPeakScoreVariance_ne_zero (d : Mesh) (F : Barrier) {terminal initial : ℝ}
    (hθ : d.θ ≤ terminal) (hmass : terminal < initial) :
    thermalPeakScoreVariance d F terminal initial ≠ 0 :=
  (Real.toNNReal_pos.mpr (thermalPeakScoreCovariance_pos d F hθ hmass)).ne'

private theorem scoreObservable_tail (scale : ℕ → ℝ) (hpos : ∀ k, 0 < scale k)
    (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k)) (X : ∀ k, Path (t k) → ℝ)
    {ν : ProbabilityMeasure ℝ}
    (hweak : Tendsto (fun k => pathObservableLaw (t k) (hpos k) (X k)) atTop (𝓝 ν))
    {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ᶠ k in atTop, pathEventWeight (t k) (fun π => K < |X k π|) ≤ η := by
  let S (N : ℕ) := {x : ℝ | (N : ℝ) + 1 ≤ |x|}
  have hclosed (N : ℕ) : IsClosed (S N) := isClosed_le continuous_const continuous_abs
  have hanti : Antitone S := by
    intro N M hNM x hx
    change (M : ℝ) + 1 ≤ |x| at hx
    change (N : ℝ) + 1 ≤ |x|
    exact (add_le_add_left (Nat.cast_le.mpr hNM) 1).trans hx
  have hempty : (⋂ N, S N) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    have hxN : (N : ℝ) + 1 ≤ |x| := mem_iInter.mp hx N
    linarith only [hxN, hN]
  have ht : Tendsto ((ν : Measure ℝ) ∘ S) atTop (𝓝 0) := by
    simpa only [hempty, measure_empty] using
      (tendsto_measure_iInter_atTop (μ := (ν : Measure ℝ))
        (fun N => (hclosed N).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩)
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)).exists
  have hlim := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak
    (hclosed N)).trans_lt (show (ν : Measure ℝ) (S N) < ENNReal.ofReal η from hN)
  have hevent := eventually_lt_of_limsup_lt hlim (by isBoundedDefault)
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hevent] with k hk
  rw [pathObservableLaw_apply (t k) (hpos k) (X k) (hclosed N).measurableSet] at hk
  exact (pathEventWeight_mono (t k) (hpos k) (fun π _ hπ => hπ.le)).trans
    ((ENNReal.ofReal_lt_ofReal_iff hη).mp hk).le

private theorem scoreLinearization_close
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k)) (n : ℕ → ℕ)
    (htail : ∀ η > 0, ∃ K > 0, ∀ᶠ k in atTop,
      pathEventWeight (t k) (fun π => K < |thermalNoiseActualFluctuation (t k) (n k) π 0|) ≤ η)
    (center : ℕ → ℝ)
    (hcenter : Tendsto (fun k => thermalPeakReferenceCenter (t k) (n k) - center k)
      atTop (𝓝 0)) :
    ∀ δ > 0, ∀ η > 0, ∀ᶠ k in atTop, pathEventWeight (t k) (fun π =>
      δ < dist (thermalPeakScore (t k) ((t k).slots * n k) 0 π / scale k - center k)
        (-2 * d.rate * (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)) *
          thermalNoiseActualFluctuation (t k) (n k) π 0 +
          thermalNoiseActualFluctuation (t k) (n k) π 1)) ≤ η := by
  intro δ hδ η hη
  obtain ⟨K, hK, htail⟩ := htail η hη
  have hResidualLim : Tendsto (fun k => (d.rate * K ^ 2 + Real.log 2) / scale k)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hscale
  have hc : ∀ᶠ k in atTop, |thermalPeakReferenceCenter (t k) (n k) - center k| < δ / 2 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hcenter _ (half_pos hδ)
  filter_upwards [htail, hResidualLim.eventually_lt_const (half_pos hδ), hc] with k htail hr hc
  refine (pathEventWeight_mono (t k) (hpos k) ?_).trans htail
  intro π _ hπ
  by_contra! hπK
  let m := (t k).slots * n k
  let X := thermalNoiseActualFluctuation (t k) (n k) π 0
  let cap := d.rate * massLevel d (scale k) (prior (t k) π m) ^ 2
  let dim := Real.log (D d (scale k) (prior (t k) π m) : ℝ)
  let C := thermalPeakReferenceCenter (t k) (n k) - center k
  have hrate := d.positive.2.2.2.2.2.1
  have hX : X ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs X]
    exact pow_le_pow_left₀ (abs_nonneg X) hπK _
  have hrounding : |cap - dim| ≤ Real.log 2 := by
    rw [abs_sub_comm]
    exact score_dimension_rounding d (scale k) _
  rw [Real.dist_eq, thermalPeakScore_eq_fluctuation (t k) (hpos k)] at hπ
  have heq : (-2 * d.rate * (t k).flow (thermalPrefixDate (t k) m) * X +
        thermalNoiseActualFluctuation (t k) (n k) π 1) -
        d.rate * X ^ 2 / scale k + (cap - dim) / scale k + C -
        (-2 * d.rate * (t k).flow (thermalPrefixDate (t k) m) * X +
          thermalNoiseActualFluctuation (t k) (n k) π 1) =
      -(d.rate * X ^ 2 / scale k) + (cap - dim) / scale k + C := by ring
  change δ < |(-2 * d.rate * (t k).flow (thermalPrefixDate (t k) m) * X +
      thermalNoiseActualFluctuation (t k) (n k) π 1) -
      d.rate * X ^ 2 / scale k + (cap - dim) / scale k + C -
      (-2 * d.rate * (t k).flow (thermalPrefixDate (t k) m) * X +
        thermalNoiseActualFluctuation (t k) (n k) π 1)| at hπ
  rw [heq] at hπ
  have herror : |-(d.rate * X ^ 2 / scale k) + (cap - dim) / scale k + C| ≤
      (d.rate * K ^ 2 + Real.log 2) / scale k + |C| := by
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
    rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hrate.le (sq_nonneg X)) (hpos k).le),
      abs_div, abs_of_pos (hpos k), add_div]
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hrate.le)
      (hpos k).le) (div_le_div_of_nonneg_right hrounding (hpos k).le)
  change |C| < δ / 2 at hc
  linarith only [hπ, herror, hr, hc]

/-- The actual radius-normalized score on complete live rounds has a nondegenerate
Gaussian limit at fixed mesh and barrier. The supplied physical center must
agree with the finite deterministic thermal score up to a vanishing error in
fluctuation units. -/
theorem thermalPeakCenteredScoreLaw_tendsto (d : Mesh) (F : Barrier)
    {M H : ℝ} (hM : d.θ ≤ M) (hH : 0 < H)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop) (hpos : ∀ k, 0 < scale k)
    (s : ℕ → ℕ) (t : ∀ k, Schedule F d (scale k) (s k)) (n : ℕ → ℕ)
    (hn : ∀ k, n k ≤ (t k).rounds)
    (hcap : ∀ k, massLevel d (scale k) (s k) / scale k ≤ M)
    (hround : ∀ k, ((t k).rounds : ℝ) ≤ H * scale k ^ 2)
    (hdate : ∀ k, thermalPrefixDate (t k) ((t k).slots * n k) ≤ (t k).endDate)
    {terminal initial : ℝ}
    (hterm : Tendsto (fun k => (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k)))
      atTop (𝓝 terminal))
    (hinit : Tendsto (fun k => massLevel d (scale k) (s k) / scale k) atTop (𝓝 initial))
    (hmass : terminal < initial) (center : ℕ → ℝ)
    (hcenter : Tendsto (fun k => thermalPeakReferenceCenter (t k) (n k) - center k) atTop (𝓝 0)) :
    thermalPeakScoreVariance d F terminal initial ≠ 0 ∧
      Tendsto (fun k => thermalPeakCenteredScoreLaw (t k) (hpos k) ((t k).slots * n k) (center k))
        atTop (𝓝 (⟨gaussianReal 0 (thermalPeakScoreVariance d F terminal initial),
          inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let x (k : ℕ) := (t k).flow (thermalPrefixDate (t k) ((t k).slots * n k))
  have hx (k : ℕ) : d.θ ≤ x k :=
    ((t k).solution.2.2.2 _ (thermalPrefixDate_mem (t k) (hpos k) le_rfl (hdate k))).1
  have hθ := d.positive.2.2.2.1.1
  have hθterm : d.θ ≤ terminal := ge_of_tendsto hterm (Eventually.of_forall hx)
  refine ⟨thermalPeakScoreVariance_ne_zero d F hθterm hmass, ?_⟩
  have hweak := thermalNoiseActualLaw_tendsto d F
    (half_pos hθ) (half_lt_self hθ).le (half_lt_self hθ) hM hM hH
    scale hscale hpos s t n hn hcap hround hdate hx hterm hinit
  let Y (k : ℕ) (π : Path (t k)) := thermalNoiseActualFluctuation (t k) (n k) π
  let massRow : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmassRow (k : ℕ) (π : Path (t k)) : ⟪massRow, WithLp.toLp 2 (Y k π)⟫ = Y k π 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change Y k π 0 * 1 + Y k π 1 * 0 = _
    ring
  have hMassWeak := thermalNoiseActualLaw_project_tendsto d F scale hpos s t n hmass.le
    hweak (fun _ => massRow) massRow tendsto_const_nhds
  change Tendsto (fun k => pathObservableLaw (t k) (hpos k)
    (fun π => ⟪massRow, WithLp.toLp 2 (Y k π)⟫)) atTop _ at hMassWeak
  simp only [hmassRow] at hMassWeak
  have htail : ∀ η > 0, ∃ K > 0, ∀ᶠ k in atTop,
      pathEventWeight (t k) (fun π => K < |Y k π 0|) ≤ η :=
    fun _ hη => scoreObservable_tail scale hpos s t (fun k π => Y k π 0) hMassWeak hη
  let v (z : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2 * d.rate * z, 1]
  have hv : Continuous v := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : ℝ => -2 * d.rate * z)
      fun_prop
    · exact continuous_const
  let L (k : ℕ) (π : Path (t k)) := -2 * d.rate * x k * Y k π 0 + Y k π 1
  have hlinear (k : ℕ) (π : Path (t k)) : ⟪v (x k), WithLp.toLp 2 (Y k π)⟫ = L k π := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change Y k π 0 * (-2 * d.rate * x k) + Y k π 1 * 1 = L k π
    dsimp only [L]
    ring
  have hproj := thermalNoiseActualLaw_project_tendsto d F scale hpos s t n hmass.le
    hweak (fun k => v (x k)) (v terminal) ((hv.tendsto terminal).comp hterm)
  change Tendsto (fun k => pathObservableLaw (t k) (hpos k)
    (fun π => ⟪v (x k), WithLp.toLp 2 (Y k π)⟫)) atTop _ at hproj
  simp only [hlinear] at hproj
  let A (k : ℕ) (π : Path (t k)) :=
    thermalPeakScore (t k) ((t k).slots * n k) 0 π / scale k - center k
  change Tendsto (fun k => pathObservableLaw (t k) (hpos k) (A k)) atTop _
  exact pathObservableLaw_tendsto_of_compare scale hpos s t A L hproj
    (scoreLinearization_close scale hscale hpos s t n htail center hcenter)

end QG.Scalar.Records

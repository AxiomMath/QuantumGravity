import QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

/-! The coherent mean in the active energy guard is paid by the original
energy of the fitted centre. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.PhysicalEnergyWindow

open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH
open private number_graph_split from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private ampDensity ampDensity_mass from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow

private theorem ampDensity_integrable {f : Amp} (hf : Amplitude f) : Integrable (ampDensity f) :=
  integrable_finsetSum _ fun i _ => (hf.1 i).integrable_norm_pow (by decide)

private theorem density_nonneg (f : Amp) (k : Space3) : 0 ≤ ampDensity f k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The truncated active guard mean is bounded by the dimensionless
uncut physical energy on the same displaced centre. -/
theorem active_weighted_mean_le_energy (c : Constants) (s : Schedule) (j : ℕ)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude y)
    (hA : Amplitude (toAmp units y)) :
    additiveCentreMean (activeWeight c s j) (R • dilate (length c R) (toAmp units y)) ≤
      (R / r j) * e₀ y := by
  let L := length c R
  let f : Amp := R • dilate L (toAmp units y)
  let g := dilate L y
  have hℓ : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hL : 0 < L := mul_pos hR hℓ
  have hr : 0 < r j := by unfold r; positivity
  have hf : Amplitude f := amplitude_smul (R : ℂ) (dilate_valid hL hA)
  have hg := dilate_valid hL hy
  let w := activeWeight c s j
  have hw : Measurable w := (Fields.measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)
  have hwBounds (k : Space3) := Fields.scaledEdge_bounds (s.band j) hr
    (show 0 ≤ frequency c k by unfold frequency; positivity)
  have hi := ampDensity_integrable hf
  have hInt : Integrable (fun k => w k * ampDensity f k) := by
    refine (hi.const_mul (activeWeightBound s j)).mono' (hw.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (.of_forall fun k => ?_)
    have hnon : 0 ≤ w k * ampDensity f k := mul_nonneg (hwBounds k).1 (density_nonneg _ _)
    rw [Real.norm_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_right (hwBounds k).2.2 (density_nonneg _ _)
  have hPoint : ∀ᵐ k ∂volume, w k * ampDensity f k ≤ (R / r j) * ampDensity g k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    refine (mul_le_mul_of_nonneg_right (hwBounds k).2.1 (density_nonneg _ _)).trans_eq ?_
    have hk₀ := norm_pos_iff.mpr hk
    have hp : 0 < ‖L • k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]; positivity
    simp only [ampDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (c.length * ‖k‖ / r j) *
      ‖R • (((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * toAmp units y (L • k) i)‖^2 =
        (R / r j) * ‖((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * y (L • k) i‖^2
    simp only [toAmp, weightedAmp, units, one_mul, Pi.smul_apply]
    rw [norm_smul, norm_mul, norm_smul, norm_mul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp.le, norm_smul,
      Real.norm_of_nonneg hL.le]
    have hLen : L = R * c.length := rfl
    rw [hLen]
    field_simp
  calc
    _ ≤ ∫ k, (R / r j) * ampDensity g k := integral_mono_ae hInt
      ((ampDensity_integrable hg).const_mul (R / r j)) hPoint
    _ = (R / r j) * e₀ y := by
      rw [integral_const_mul, ampDensity_mass hg]
      unfold e₀ normAmp
      rw [dilate_pair hL]

private theorem activeWeight_power_eventually (s : Schedule) :
    ∀ᶠ j in atTop, r j * activeWeightBound s j ≤ r j ^ (-(1/2 : ℝ)) := by
  have hSlow := (s.slow s.band (by simp)).2.1 (1/4 : ℝ) (by norm_num)
  filter_upwards [hSlow] with j hB
  have hr : 0 < r j := by unfold r; positivity
  have hb := ((s.slow s.band (by simp)).2.2 j).le
  have hSq := pow_le_pow_left₀ hb ((le_abs_self _).trans hB) 2
  rw [zero_add] at hSq
  have hSq' : s.band j ^ 2 ≤ r j ^ (1/2 : ℝ) := hSq.trans_eq (by
    rw [← Real.rpow_natCast (r j ^ (1/4 : ℝ)) 2, ← Real.rpow_mul hr.le]
    norm_num)
  calc
    _ = s.band j ^ 2 / r j := by
      unfold activeWeightBound
      field_simp
    _ ≤ (r j ^ (1/2 : ℝ)) / r j := div_le_div_of_nonneg_right hSq' hr.le
    _ = r j ^ (1/2 : ℝ) / r j ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r j ^ (-(1/2 : ℝ)) := by rw [← Real.rpow_sub hr]; norm_num

/-- Any nonnegative subpower coherent mean allowance can be used
with the active one-particle weight at the same stage. -/
theorem activeWeight_tilt_of_subpower (s : Schedule) (M : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hSlow : subpower atTop r (fun j => M j + 1) 0) :
    ∀ᶠ j in atTop, r j * activeWeightBound s j ≤ 1 / (16 * (M j + 1)) := by
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hDec := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hr
  filter_upwards [activeWeight_power_eventually s, hSlow (1/4) (by norm_num),
    (tendsto_order.1 hDec).2 _ (by norm_num : (0 : ℝ) < 1/16)] with j hW hP hD
  have h₀ := hM j
  have hR : 0 < r j := by unfold r; positivity
  rw [zero_add, abs_of_pos (by positivity : 0 < M j + 1)] at hP
  apply (le_div_iff₀ (by positivity : 0 < 16 * (M j + 1))).2
  calc
    _ = 16 * ((r j * activeWeightBound s j) * (M j + 1)) := by ring
    _ ≤ 16 * (r j ^ (-(1/2 : ℝ)) * r j ^ (1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hW hP (by positivity) (by positivity)) (by norm_num)
    _ ≤ 1 := by
      rw [← Real.rpow_add hR,
        show -(1/2 : ℝ) + 1/4 = -(1/4 : ℝ) by norm_num]
      change r j ^ (-(1/4 : ℝ)) < 1/16 at hD
      linarith only [hD]

theorem physical_energy_window_scaled_le_of_bound {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {b : Guard.Cut x s J} (h : Canonical.BH.Windows b) (j : ℕ) {R : ℝ} (hR : 0 < R)
    {y : Amp} (hyE : Amplitude y) (hyA : Amplitude (toAmp units y))
    {M : ℝ} (he : M + 1 ≤ h.energy.edge j)
    (hμBound : (R / r j) * e₀ y ≤ M)
    (hTilt : r j * activeWeightBound s j ≤ 1 / (16 * max 1 M)) {p : ℕ} {G : ℝ} {v : x.H.E}
    (hv : x.F.number.graphBound p v G) :
    let E := h.energy.window (h.activeEnergy j) j 1
    let w := x.F.D (R • dilate (length c R) (toAmp units y)) v
    ‖E w - w‖ ≤ ((1 + r j / 128) ^ (-(p : ℝ)) + Real.exp (-(r j / 128))) * G := by
  let f : Amp := R • dilate (length c R) (toAmp units y)
  let μ := additiveCentreMean (activeWeight c s j) f
  let W := activeWeightBound s j
  have hr : 0 < r j := by unfold r; positivity
  have hf : Amplitude f := amplitude_smul (R : ℂ)
    (dilate_valid (mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))) hyA)
  have hμ : μ ≤ M := (active_weighted_mean_le_energy c s j hR hyE hyA).trans hμBound
  have hDen : 0 < 16 * max 1 M := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hFrac : 1 / (16 * max 1 M) * M ≤ 1/16 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).2
    linarith only [le_max_right 1 M]
  have hμ₀ : 0 ≤ μ := integral_nonneg fun k => mul_nonneg ((Fields.scaledEdge_bounds (s.band j) hr
    (show 0 ≤ frequency c k from mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1) (density_nonneg f k)
  have hCloud : 7 * r j * (r j * W) * μ ≤ (7/16) * r j := by
    calc
      _ = (7 * r j) * ((r j * W) * μ) := by ring
      _ ≤ (7 * r j) * (1 / (16 * max 1 M) * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul hTilt hμ hμ₀ (by positivity)) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hFrac (by positivity)).trans_eq (by ring)
  have hGain : -(r j * (h.energy.edge j - μ)) + 7 * r j * (r j * W) * μ + r j / 128 ≤
      -(r j / 128) := by
    have hMain := mul_le_mul_of_nonneg_left (show 1 ≤ h.energy.edge j - μ by linarith) hr.le
    linarith
  have hBound := displaced_active_energy_window_le h j (t := r j) (K := r j / 128)
    hr.le (hTilt.trans (by
      apply (div_le_iff₀ hDen).2
      linarith only [le_max_left (1 : ℝ) M])) (by positivity) hf hv
  exact hBound.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.mpr hGain))
    ((norm_nonneg _).trans (number_graph_split x.F (show 0 ≤ r j / 128 by positivity) hv).1))

private theorem activeWeight_tilt_small (s : Schedule) :
    ∀ᶠ j in atTop, r j * activeWeightBound s j ≤ 1/32 := by
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hDec := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hr
  filter_upwards [activeWeight_power_eventually s,
    (tendsto_order.1 hDec).2 _ (by norm_num : (0 : ℝ) < 1/32)] with j hw hSmall
  exact hw.trans hSmall.le

/-- The physical energy loss on a live dyad. The bound stays on the
same displaced number graph and scales linearly in its radius. -/
theorem physical_energy_window_scaled_le {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {b : Guard.Cut x s J} (h : Canonical.BH.Windows b) (j : ℕ) {R : ℝ} (hR : 0 < R)
    {y : Amp} (hyE : Amplitude y) (hyA : Amplitude (toAmp units y))
    (he : 3 ≤ h.energy.edge j) (hTilt : r j * activeWeightBound s j ≤ 1/32)
    (hχ : s.χ j (R * e₀ y) ≠ 0) {p : ℕ} {G : ℝ} {v : x.H.E}
    (hv : x.F.number.graphBound p v G) :
    let E := h.energy.window (h.activeEnergy j) j 1
    let w := x.F.D (R • dilate (length c R) (toAmp units y)) v
    ‖E w - w‖ ≤ ((1 + r j / 128) ^ (-(p : ℝ)) + Real.exp (-(r j / 128))) * G := by
  have hr : 0 < r j := by unfold r; positivity
  have hμ : (R / r j) * e₀ y ≤ 2 := by
    rw [show R / r j * e₀ y = (R * e₀ y) / r j by ring]
    exact (div_le_iff₀ hr).mpr ((s.support j).2.1 (subset_tsupport _ hχ)).2
  have hTilt' : r j * activeWeightBound s j ≤ 1 / (16 * max 1 (2 : ℝ)) := by
    convert hTilt using 1
    norm_num
  exact physical_energy_window_scaled_le_of_bound h j hR hyE hyA
    (by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using he) hμ hTilt' hv

/-- A live energy switch has coherent mean at most two. On those actual
centres a plateau edge at least three pays a uniform exponential error
and the old polynomial residual-graph price. The dyadic band costs no
ordinary coherent amplitude bound. -/
theorem physical_energy_window_eventually {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {b : Guard.Cut x s J} (h : Canonical.BH.Windows b) (centres : ℝ → Set Amp)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R,
      Amplitude y ∧ Amplitude (toAmp units y))
    (hEdge : ∀ᶠ j in atTop, 3 ≤ h.energy.edge j)
    {C d n : ℝ} (hC : 0 ≤ C) (p : ℕ) (hp : d+n < (p : ℝ)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ y ∈ centres R,
      s.χ j (R * e₀ y) ≠ 0 → ∀ v : x.H.E, x.F.number.graphBound p v (C * R^d) →
      let E := h.energy.window (h.activeEnergy j) j 1
      let w := x.F.D (R • dilate (length c R) (toAmp units y)) v
      ‖E w - w‖ ≤ R^(-n) := by
  have hTail := eventually_active_stage_of_eventually
    ((hEdge.and (activeWeight_tilt_small s)).mono (fun _ h _ _ => h))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCentres, hTail,
    PhysicalNumberWindow.active_window_price_eventually hC p hp] with R hR hData hStage hRate
  intro j hActive y hy hχ v hv
  obtain ⟨hyE,hyA⟩ := hData y hy
  obtain ⟨he,hTilt⟩ := hStage j hActive
  exact (physical_energy_window_scaled_le h j hR hyE hyA he hTilt hχ hv).trans (hRate j hActive)

end QG.Scalar.Geometry.PhysicalEnergyWindow

import QG.Canonical.LogMass
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Principal values of the two canonical cutoff kernels on differentiable
log-mass columns. A fixed-width kernel cancels the diagonal value exactly. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open QG.Canonical.LogMass

/-- A smooth even plateau with support strictly inside the unit interval. -/
def radialCutoff (massUnit : ℝ) (hmass : 0 < massUnit) : Cutoff where
  massUnit := massUnit
  massUnit_pos := hmass
  value x := step (3 - 4 * x^2)
  smooth j := (step_smooth j).comp (by fun_prop)
  even x := by simp only [neg_sq]
  support := by
    have hsubset : Function.support (fun x : ℝ => step (3 - 4 * x^2)) ⊆
        Icc (-(3 / 4) : ℝ) (3 / 4) := by
      intro x hx
      by_contra hn
      have hx' : (3 / 4 : ℝ) < |x| := by
        apply lt_of_not_ge
        intro hb
        exact hn (abs_le.mp hb)
      have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3/4) (abs_nonneg x)).mpr hx'
      rw [sq_abs] at hsq
      exact hx (step_zero _ (by linarith))
    exact (closure_minimal hsubset isClosed_Icc).trans
      (Icc_subset_Ioo (by norm_num) (by norm_num))
  near_zero := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1/2)] with x hx
    have ha : |x| < 1 / 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
    have hs := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr ha
    rw [sq_abs] at hs
    exact step_one _ (by linarith)

theorem effectiveWidth_bounds {w : Option ℝ} (hw : WidthValid w) (x y : ℝ) :
    0 < effectiveWidth w x y ∧ effectiveWidth w x y ≤ 1 := by
  cases w with
  | none => exact ⟨lt_min one_pos (Real.exp_pos _), min_le_left _ _⟩
  | some a => exact hw

theorem continuous_effectiveWidth (w : Option ℝ) (x : ℝ) :
    Continuous (effectiveWidth w x) := by
  cases w <;> unfold effectiveWidth <;> fun_prop

private theorem kernel_eq_zero_of_far (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {x y : ℝ} (h : 1 ≤ |x - y|) : kernel ϑ w x y = 0 := by
  obtain ⟨hpos, hle⟩ := effectiveWidth_bounds hw x y
  have hlarge : 1 ≤ |(x - y) / effectiveWidth w x y| := by
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, one_mul]
    exact hle.trans h
  have hzero : ϑ.value ((x - y) / effectiveWidth w x y) = 0 := by
    by_contra h
    have hin := ϑ.support (subset_closure (show _ ∈ Function.support ϑ.value from h))
    have hsmall : |(x - y) / effectiveWidth w x y| < 1 := abs_lt.mpr hin
    exact (not_lt_of_ge hlarge) hsmall
  simp [kernel, hzero]

private theorem kernel_eventually_eq (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (x : ℝ) :
    kernel ϑ w x =ᶠ[𝓝 x] fun y => (Real.pi * (x - y))⁻¹ := by
  have hcont : ContinuousAt (fun y : ℝ => (x - y) / effectiveWidth w x y) x :=
    (continuousAt_const.sub continuousAt_id).div (continuous_effectiveWidth w x).continuousAt
      (effectiveWidth_bounds hw x x).1.ne'
  have ht : Tendsto (fun y : ℝ => (x - y) / effectiveWidth w x y) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, zero_div] using hcont
  filter_upwards [ht.eventually ϑ.near_zero] with y hy
  rw [kernel, hy, one_div]

private theorem continuousAt_kernel (ϑ : Cutoff) (w : Option ℝ) (x : ℝ) {y : ℝ}
    (hy : y ≠ x) (hw : WidthValid w) : ContinuousAt (kernel ϑ w x) y := by
  unfold kernel
  have hx : ContinuousAt (fun z : ℝ => x - z) y := continuousAt_const.sub continuousAt_id
  exact ((ϑ.smooth 0).continuous.continuousAt.comp
    (hx.div (continuous_effectiveWidth w x).continuousAt (effectiveWidth_bounds hw x y).1.ne')).div
      (continuousAt_const.mul hx) (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hy.symm))

private theorem measurableSet_excision (x ε : ℝ) : MeasurableSet (excision x ε) :=
  (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet

/-- The canonical excised kernel is integrable against any continuous
log-mass column at each fixed positive excision radius. -/
theorem integrableOn_radial_slice (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (x : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (kernel ϑ w x y : ℂ) * f y) (excision x ε) := by
  let B := Icc (x - 1) (x + 1)
  let C := B ∩ {y : ℝ | ε ≤ |x - y|}
  have hC : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.sub continuous_id).abs)
  have hc : ContinuousOn (fun y => (kernel ϑ w x y : ℂ) * f y) C := by
    intro y hy
    have hne : y ≠ x := by
      intro h
      have habs : ε ≤ |x - y| := hy.2
      rw [h, sub_self, abs_zero] at habs
      exact hε.not_ge habs
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_kernel ϑ w x hne hw)).mul hf.continuousAt).continuousWithinAt
  have hI : IntegrableOn (fun y => (kernel ϑ w x y : ℂ) * f y) (B ∩ excision x ε) :=
    (hc.integrableOn_compact hC).mono_set fun y hy =>
      ⟨hy.1, (show ε < |x - y| from hy.2).le⟩
  have hB : MeasurableSet B := measurableSet_Icc
  have hInd : Integrable (B.indicator (fun y => (kernel ϑ w x y : ℂ) * f y))
      (volume.restrict (excision x ε)) := by
    rw [integrable_indicator_iff hB, IntegrableOn, Measure.restrict_restrict hB]
    exact hI
  refine hInd.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
  · have hfar : 1 ≤ |x - y| := by
      apply le_of_not_gt
      intro hnear
      obtain ⟨ha, hb⟩ := abs_lt.mp hnear
      exact hy ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hy]
    change 0 = (kernel ϑ w x y : ℂ) * f y
    rw [kernel_eq_zero_of_far ϑ hw hfar, Complex.ofReal_zero, zero_mul]

private theorem integral_reference_excision_zero (ϑ : Cutoff) (x ε : ℝ) (b : ℂ) :
    (∫ y in excision x ε, (kernel ϑ (some 1) x y : ℂ) * b) = 0 := by
  let S := excision x ε
  let G := S.indicator fun y : ℝ => (kernel ϑ (some 1) x y : ℂ) * b
  have hμ := (volume : Measure ℝ).measurePreserving_sub_left (2 * x)
  have he (y : ℝ) : G (2 * x - y) = -G y := by
    have ha : x - (2 * x - y) = -(x - y) := by ring
    have hs : 2 * x - y ∈ S ↔ y ∈ S := by simp only [S, excision, mem_ofPred_eq, ha, abs_neg]
    dsimp only [G]
    by_cases hy : y ∈ S
    · rw [ indicator_of_mem (hs.mpr hy), indicator_of_mem hy]
      simp only [kernel, effectiveWidth, div_one, ha, ϑ.even (x - y), mul_neg, div_neg,
        Complex.ofReal_neg, neg_mul]
    · rw [indicator_of_notMem (fun h => hy (hs.mp h)), indicator_of_notMem hy, neg_zero]
  have hi := hμ.integral_comp
    ((Homeomorph.subLeft (2 * x)).toMeasurableEquiv.measurableEmbedding) G
  have hh : (∫ y, G y) = -(∫ y, G y) := by
    rw [← integral_neg]
    exact hi.symm.trans (integral_congr_ae (Eventually.of_forall he))
  rw [← integral_indicator (measurableSet_excision x ε)]
  linear_combination hh / 2

private def centeredRadial (ϑ : Cutoff) (w : Option ℝ) (x : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  (kernel ϑ w x y : ℂ) * f y - (kernel ϑ (some 1) x y : ℂ) * f x

private theorem integrable_centeredRadial (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {d : ℂ} (hd : HasDerivAt f d x) :
    Integrable (centeredRadial ϑ w x f) := by
  classical
  let G := centeredRadial ϑ w x f
  let G' := Function.update G x (-((Real.pi : ℂ)⁻¹) * d)
  have hlim : Tendsto G (𝓝[≠] x) (𝓝 (-((Real.pi : ℂ)⁻¹) * d)) := by
    refine (tendsto_const_nhds.mul hd.tendsto_slope).congr' ?_
    have hle : 𝓝[≠] x ≤ 𝓝 x := nhdsWithin_le_nhds
    have ha := (kernel_eventually_eq ϑ hw x).filter_mono hle
    have hb := (kernel_eventually_eq ϑ (w := some 1) ⟨one_pos, le_rfl⟩ x).filter_mono hle
    filter_upwards [ha, hb] with y hy hz
    unfold G centeredRadial
    rw [hy, hz, slope_def_module]
    simp only [Complex.real_smul]
    push_cast
    rw [show (x : ℂ) - y = -((y : ℂ) - x) by ring]
    simp only [mul_neg, inv_neg, mul_inv, neg_mul]
    ring
  have hcontinuous : Continuous G' := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y = x
    · subst y
      exact continuousAt_update_same.mpr hlim
    · apply (continuousAt_update_of_ne h).mpr
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_kernel ϑ w x h hw)).mul hf.continuousAt).sub
          ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_kernel ϑ (some 1) x h ⟨one_pos, le_rfl⟩)).mul continuousAt_const)
  have hcompact : HasCompactSupport G' := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (x - 1) (x + 1)) isCompact_Icc
    intro y hy
    by_contra h
    have hy' : y ≠ x := by intro he; subst y; exact h ⟨by linarith, by linarith⟩
    have hfar : 1 ≤ |x - y| := by
      apply le_of_not_gt
      intro hnear
      obtain ⟨ha, hb⟩ := abs_lt.mp hnear
      exact h ⟨by linarith, by linarith⟩
    exact hy (by simp [G', Function.update_of_ne hy', G, centeredRadial,
      kernel_eq_zero_of_far ϑ hw hfar, kernel_eq_zero_of_far ϑ (w := some 1) ⟨one_pos, le_rfl⟩ hfar])
  refine (hcontinuous.integrable_of_hasCompactSupport hcompact).congr ?_
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) x
  filter_upwards [hne] with y hy
  exact Function.update_of_ne hy _ _

/-- The excised integrals converge to an ordinary integral for a continuous
column differentiable at the log mass in question. This holds for both the
constant widths and the symmetric mass-dependent width. -/
theorem tendsto_radial_principalValue (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) {d : ℂ} (hd : HasDerivAt f d x) :
    Tendsto (fun ε => ∫ y in excision x ε, (kernel ϑ w x y : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (∫ y, centeredRadial ϑ w x f y)) := by
  let G := centeredRadial ϑ w x f
  have hG : Integrable G := integrable_centeredRadial ϑ hw x hf hd
  have ht : Tendsto (fun ε => ∫ y, (excision x ε).indicator G y)
      (𝓝[>] 0) (𝓝 (∫ y, G y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖G y‖)
    · exact Eventually.of_forall fun ε =>
        hG.aestronglyMeasurable.indicator (measurableSet_excision x ε)
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun y =>
        norm_indicator_le_norm_self _ _
    · exact hG.norm
    · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
        rw [ae_iff]
        simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) x
      filter_upwards [hne] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (abs_pos.mpr (sub_ne_zero.mpr hy.symm)))] with ε hε
      exact (indicator_of_mem (show y ∈ excision x ε from hε) G).symm
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  rw [integral_indicator (measurableSet_excision x ε), show G = fun y =>
    (kernel ϑ w x y : ℂ) * f y - (kernel ϑ (some 1) x y : ℂ) * f x from rfl]
  rw [integral_sub (integrableOn_radial_slice ϑ hw x hf hε)
    (integrableOn_radial_slice ϑ (w := some 1) ⟨one_pos, le_rfl⟩ x continuous_const hε),
    integral_reference_excision_zero, sub_zero]

/-- On smooth columns the symmetric log-mass principal value can be folded
onto the positive line. The width appears only in the translated inputs. -/
theorem tendsto_radial_principalValue_fold (ϑ : Cutoff) {w : ℝ}
    (hw : 0 < w) (hw₁ : w ≤ 1) (x : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    {d : ℂ} (hd : HasDerivAt f d x) :
    Tendsto (fun ε => ∫ y in excision x ε, (kernel ϑ (some w) x y : ℂ) * f y)
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ),
        (ϑ.value r / (Real.pi * r) : ℝ) • (f (x - w * r) - f (x + w * r)))) := by
  let G := centeredRadial ϑ (some w) x f
  let L := fun r : ℝ => x - w * r
  let H := fun r => w • G (L r)
  have hG : Integrable G := integrable_centeredRadial ϑ (w := some w) ⟨hw, hw₁⟩ x hf hd
  have hL (r : ℝ) : HasDerivAt L (-w) r := by
    simpa [L] using ((hasDerivAt_id r).const_mul w).const_sub x
  have hi : Function.Injective L := by
    intro a b h
    change x - w * a = x - w * b at h
    exact mul_left_cancel₀ hw.ne' (by linarith)
  have hs : L '' (univ : Set ℝ) = univ := by
    apply eq_univ_of_forall
    intro y
    refine ⟨(x - y) / w, mem_univ _, ?_⟩
    dsimp [L]
    field_simp
    ring
  have hH : Integrable H := by
    have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun r _ => (hL r).hasDerivWithinAt) hi.injOn G)
    rw [hs, IntegrableOn, Measure.restrict_univ, IntegrableOn, Measure.restrict_univ] at hh
    simpa only [abs_neg, abs_of_pos hw, H] using hh.mp hG
  have hchange : (∫ y, G y) = ∫ r, H r := by
    have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun r _ => (hL r).hasDerivWithinAt) hi.injOn G
    rw [hs, Measure.restrict_univ, abs_neg, abs_of_pos hw] at hh
    exact hh
  have hneg : Integrable (fun r : ℝ => H (-r)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hH
  have hfold : (∫ r, H r) = ∫ r in Ioi (0 : ℝ), (H r + H (-r)) := by
    rw [integral_add hH.integrableOn hneg.integrableOn, integral_comp_neg_Ioi, neg_zero, add_comm,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hH.integrableOn hH.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have hp (r : ℝ) :
      H r + H (-r) = (ϑ.value r / (Real.pi * r) : ℝ) • (f (x - w * r) - f (x + w * r)) := by
    have hminus : x - L r = w * r := by dsimp [L]; ring
    have hplus : x - L (-r) = -(w * r) := by dsimp [L]; ring
    have harg : w * r / w = r := mul_div_cancel_left₀ _ hw.ne'
    have harg' : -(w * r) / w = -r := by rw [neg_div, harg]
    simp only [H, G, centeredRadial, kernel, effectiveWidth, hminus, hplus, harg, harg',
      div_one, mul_neg, div_neg, Complex.ofReal_neg,
      Complex.real_smul]
    rw [ϑ.even (w * r), ϑ.even r, show L (-r) = x + w * r by dsimp [L]; ring]
    dsimp only [L]
    push_cast
    by_cases hr : r = 0
    · simp [hr]
    field_simp [hw.ne', hr, Real.pi_ne_zero]
    ring
  have he := hchange.trans (hfold.trans (integral_congr_ae (Eventually.of_forall hp)))
  rw [← he]
  exact tendsto_radial_principalValue ϑ (w := some w) ⟨hw, hw₁⟩ x hf hd

/-- The canonical momentum-space truncations have the prescribed principal
value wherever their rest-frame half-density columns are continuous and
differentiable at the output log mass. -/
theorem hasPrincipalValue_of_restWave {c : ScalarModel.Constants} (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} (u : ScalarModel.Sector n)
    (hregular : ∀ᵐ k ∂volume,
      let p := c.hbar • k
      let P := ScalarModel.total p
      2 ≤ n ∧ ScalarModel.massShell p → ∀ i : ScalarModel.Spins n,
        let f := fun y => restWave ϑ P.2 (restShape p) u y i
        Continuous f ∧ DifferentiableAt ℝ f (logCoordinate ϑ P)) :
    HasPrincipalValue c ϑ w u := by
  classical
  filter_upwards [hregular] with k hk
  let p := c.hbar • k
  let P := ScalarModel.total p
  let q := restShape p
  let x := logCoordinate ϑ P
  let f (i : ScalarModel.Spins n) (y : ℝ) := restWave ϑ P.2 q u y i
  change (2 ≤ n ∧ ScalarModel.massShell p → ∀ ε > (0 : ℝ), ∀ i,
    IntegrableOn (radialIntegrand ϑ w u p i) (excision x ε)) ∧ _
  constructor
  · intro hp ε hε i
    exact integrableOn_radial_slice ϑ hw x (hk hp i).1 hε
  · intro i
    change Tendsto (fun ε => truncated ϑ w ε u p i) (𝓝[>] 0)
      (𝓝 (transform ϑ w u p i))
    by_cases hp : 2 ≤ n ∧ ScalarModel.massShell p
    · have h (j : ScalarModel.Spins n) := tendsto_radial_principalValue ϑ hw x
        (f := f j) (hk hp j).1 (hk hp j).2.hasDerivAt
      let a (j : ScalarModel.Spins n) := ∫ y, centeredRadial ϑ w x (f j) y
      let aε (ε : ℝ) (j : ScalarModel.Spins n) :=
        ∫ y in excision x ε, (kernel ϑ w x y : ℂ) * f j y
      have ht : Tendsto (fun ε => transport (ScalarModel.boostTo P) q (aε ε) i)
          (𝓝[>] 0) (𝓝 (transport (ScalarModel.boostTo P) q a i)) := by
        unfold transport
        exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (h j)
      have ht' := ht.div_const (halfDensity n (ScalarModel.invariantMass P) P.1 : ℂ)
      have htr : Tendsto (fun ε => truncated ϑ w ε u p i) (𝓝[>] 0)
          (𝓝 (transport (ScalarModel.boostTo P) q a i / (halfDensity n (ScalarModel.invariantMass P) P.1 : ℂ))) :=
        ht'.congr' (Eventually.of_forall fun ε => by
          simp only [truncated, hp]
          rfl)
      simp only [transform, hp, htr.limUnder_eq]
      exact htr
    · simp only [truncated, transform, hp, ↓reduceIte]
      exact tendsto_const_nhds

end QG.Scalar.Scattering

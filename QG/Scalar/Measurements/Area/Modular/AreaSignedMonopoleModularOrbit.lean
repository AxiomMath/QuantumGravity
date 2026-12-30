import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualFourier
import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleReflectedEnergy

/-! The installed scalar degree-zero labels for real logit translation. -/

noncomputable section

open Filter MeasureTheory Set Asymptotics QG.Recognition QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology ContDiff ComplexConjugate ENNReal FourierTransform

namespace QG.Scalar.Laboratory

open private areaLogit_interior_image from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private scalarMonopoleSignedAmp_compact from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole

private theorem areaOrbit_band (I : Band) : I.A < I.B := by
  unfold Band.A Band.B
  linarith [I.inside.1]

/-- Extension by zero of a real logit profile on the positive projective chart. -/
def areaInteriorLogitProfile (a b : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ∈ Ioo a b then q (Real.log ((r-a)/(b-r))) else 0

theorem areaInteriorLogitProfile_pullback {a b : ℝ} (hab : a < b)
    (q : ℝ → ℝ) (u : ℝ) :
    areaInteriorLogitProfile a b q (areaLogitRadius a b 1 u) = q u := by
  rw [areaInteriorLogitProfile, ite_eq_left (areaLogitRadius_mem_interval hab u)]
  simpa only [areaLogitRadius, one_mul, Real.log_exp] using
    congrArg (fun z : ℝ => q (Real.log z))
      (areaProjectiveRadius_coordinate hab (u := Real.exp u) (by positivity))

private theorem areaInteriorLogitProfile_domain {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hR : ∀ u, R < |u| → q u = 0) :
    let K := areaLogitRadius a b 1 '' Icc (-R) R
    IsCompact K ∧ K ⊆ Ioo a b ∧ tsupport (areaInteriorLogitProfile a b q) ⊆ K ∧
      ContDiff ℝ ∞ (areaInteriorLogitProfile a b q) := by
  let K := areaLogitRadius a b 1 '' Icc (-R) R
  have hc : Continuous (areaLogitRadius a b 1) := by
    unfold areaLogitRadius areaProjectiveRadius
    exact (continuous_const.add (continuous_const.mul (continuous_const.mul Real.continuous_exp))).div
      (continuous_const.add (continuous_const.mul Real.continuous_exp)) (fun x => by positivity)
  have hK : IsCompact K := isCompact_Icc.image hc
  have hKI : K ⊆ Ioo a b := by
    rintro _ ⟨u, _, rfl⟩
    exact areaLogitRadius_mem_interval hab u
  have hf0 (r : ℝ) (hr : r ∉ K) : areaInteriorLogitProfile a b q r = 0 := by
    by_cases hi : r ∈ Ioo a b
    · rw [← areaLogit_interior_image hab] at hi
      obtain ⟨u, _, rfl⟩ := hi
      rw [areaInteriorLogitProfile_pullback hab]
      exact hR u (lt_of_not_ge fun h => hr ⟨u, abs_le.mp h, rfl⟩)
    · simp [areaInteriorLogitProfile, hi]
  have hS : tsupport (areaInteriorLogitProfile a b q) ⊆ K :=
    closure_minimal (fun r hr => not_not.mp (fun hn => hr (hf0 r hn))) hK.isClosed
  refine ⟨hK, hKI, hS, contDiff_iff_contDiffAt.mpr fun r => ?_⟩
  by_cases hr : r ∈ Ioo a b
  · have hl : ContDiffAt ℝ ∞ (fun v : ℝ => Real.log ((v-a)/(b-v))) r :=
      (((contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub contDiffAt_id)
        (sub_ne_zero.mpr hr.2.ne')).log
        (div_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)).ne')
    apply (hq.contDiffAt.comp r hl).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with v hv
    simp [areaInteriorLogitProfile, hv]
  · have h0 : areaInteriorLogitProfile a b q =ᶠ[𝓝 r] (fun _ => 0) :=
      mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds (show r ∈ Kᶜ from fun h => hr (hKI h))) hf0
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0

/-- The logit translation with the sign of (k=-\log\delta). -/
def areaMonopoleLogitShift (q : ℝ → ℝ) (t u : ℝ) : ℝ := q (u + 2 * Real.pi * t)

private theorem areaMonopoleLogitShift_support {q : ℝ → ℝ} {R : ℝ}
    (hR : ∀ u, R < |u| → q u = 0) (t u : ℝ)
    (hu : R + |2 * Real.pi * t| < |u|) : areaMonopoleLogitShift q t u = 0 := by
  apply hR
  have h := abs_sub (u + 2 * Real.pi * t) (2 * Real.pi * t)
  rw [add_sub_cancel_right] at h
  linarith

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The interior label uses the installed inverse itself. -/
def areaInteriorMonopoleOrbit (B : FlatInverse e H I) (q : ℝ → ℝ) (t : ℝ) : Amp :=
  B.test (scalarMonopole (areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift q t)))

/-- The exterior label uses the signed momentum reconstruction of the negative
projective reflection. Its decaying affine representative can have tails. -/
def areaExteriorMonopoleOrbit (c : Constants) (H : Harmonics) (I : Band)
    (q : ℝ → ℝ) (t : ℝ) : Amp :=
  scalarMonopoleSignedAmp c H I (areaReflectedLogitProfile I.A I.B (areaMonopoleLogitShift q t))

theorem areaInteriorMonopoleOrbit_domain {q : ℝ → ℝ} {R : ℝ}
    (B : FlatInverse e H I) (hq : ContDiff ℝ ∞ q) (hR : ∀ u, R < |u| → q u = 0)
    (t : ℝ) :
    smoothList (scalarMonopole (areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift q t)))
      I.range ∧ Amplitude (areaInteriorMonopoleOrbit B q t) ∧
      Amplitude (toEnergy c (areaInteriorMonopoleOrbit B q t)) := by
  have hp : ContDiff ℝ ∞ (areaMonopoleLogitShift q t) :=
    hq.comp (contDiff_id.add contDiff_const)
  obtain ⟨hK, hKI, hS, hs⟩ :=
    areaInteriorLogitProfile_domain (areaOrbit_band I) hp (areaMonopoleLogitShift_support hR t)
  have hY := smoothList_scalarMonopole hs hK hKI hS
  exact ⟨hY, B.finite _ hY⟩

theorem areaExteriorMonopoleOrbit_domain (c : Constants) (H : Harmonics) (I : Band)
    {q : ℝ → ℝ} {R : ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0)
    (t : ℝ) :
    Amplitude (areaExteriorMonopoleOrbit c H I q t) ∧
      Amplitude (toEnergy c (areaExteriorMonopoleOrbit c H I q t)) ∧
      (pairAmp (toEnergy c (areaExteriorMonopoleOrbit c H I q t))
        (toEnergy c (areaExteriorMonopoleOrbit c H I q t))).re ≤
        Real.exp (R + |2 * Real.pi * t|)/(I.B-I.A) * ∫ u, (deriv q u)^2 := by
  have hp : ContDiff ℝ 1 (areaMonopoleLogitShift q t) :=
    hq.comp (contDiff_id.add contDiff_const)
  have hd := areaReflectedLogitProfile_lineData (areaOrbit_band I) hp
    (areaMonopoleLogitShift_support hR t)
  exact ⟨scalarMonopoleSignedAmp_amplitude c H I hd,
    scalarMonopoleSignedAmp_energy c H I hd,
    areaReflectedMonopole_signedEnergy_le c H I hq R (2 * Real.pi * t) hR⟩

theorem areaInteriorMonopoleOrbit_eq_signed {q : ℝ → ℝ} {R : ℝ}
    (B : FlatInverse e H I) (hq : ContDiff ℝ ∞ q) (hR : ∀ u, R < |u| → q u = 0)
    (t : ℝ) :
    areaInteriorMonopoleOrbit B q t =ᵐ[volume]
      scalarMonopoleSignedAmp c H I (areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift q t)) := by
  have hp : ContDiff ℝ ∞ (areaMonopoleLogitShift q t) :=
    hq.comp (contDiff_id.add contDiff_const)
  obtain ⟨_, hKI, hS, hs⟩ :=
    areaInteriorLogitProfile_domain (areaOrbit_band I) hp (areaMonopoleLogitShift_support hR t)
  have hS' := hS.trans hKI
  rw [scalarMonopoleSignedAmp_compact c H I hs hS']
  exact (scalarMonopoleFullBand_admitted B hs hS' (areaInteriorMonopoleOrbit_domain B hq hR t).1).1

/-- The two actual orbit labels have the checked mixed kernel at independent
real translation parameters and for independent real logit profiles. -/
theorem areaMonopoleOrbit_mixedGram (B : FlatInverse e H I) {f q : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hq : ContDiff ℝ 1 q) (hqS : ∀ u, S < |u| → q u = 0) (s t : ℝ) :
    let F := areaInteriorMonopoleOrbit B f s
    let G := areaExteriorMonopoleOrbit c H I q t
    let v : ℝ := 1 / (Real.pi * c.hbar) * ∫ u, areaMonopoleLogitShift f s u *
      ∫ z, areaMonopoleLogitShift q t z / (4 * Real.cosh ((u-z)/2)^2)
    pairAmp F G = (v : ℂ) ∧ pairAmp G F = (v : ℂ) := by
  have hp : ContDiff ℝ ∞ (areaMonopoleLogitShift f s) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hq' : ContDiff ℝ 1 (areaMonopoleLogitShift q t) :=
    hq.comp (contDiff_id.add contDiff_const)
  obtain ⟨hK, hKI, hS, hs⟩ :=
    areaInteriorLogitProfile_domain (areaOrbit_band I) hp (areaMonopoleLogitShift_support hfR s)
  simpa only [areaInteriorMonopoleOrbit, areaExteriorMonopoleOrbit,
    areaInteriorLogitProfile_pullback (areaOrbit_band I)] using
      areaSignedMonopole_reflected_mixedGram B hs (hS.trans hKI)
        (smoothList_scalarMonopole hs hK hKI hS) hq' (areaMonopoleLogitShift_support hqS t)

open private areaInvPow_integrableAt from QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitRegularity
open private areaReflectedLogitProfile_energy_eq_exterior from QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitEnergy

private theorem areaOrbit_support {q : ℝ → ℝ} {R : ℝ} (hR : ∀ u, R < |u| → q u = 0) :
    HasCompactSupport q :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    (fun u hu => hR u (lt_of_not_ge fun h => hu (abs_le.mp h)))

private theorem areaOrbit_deriv_zero {q : ℝ → ℝ} {R u : ℝ}
    (hR : ∀ u, R < |u| → q u = 0) (hu : R < |u|) : deriv q u = 0 := by
  have he : q =ᶠ[𝓝 u] (fun _ => 0) :=
    mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds
      (show u ∈ {v : ℝ | R < |v|} from hu)) (fun v hv => hR v hv)
  rw [he.deriv_eq, deriv_const]

private theorem areaOrbit_shift_deriv {q : ℝ → ℝ} (hq : Differentiable ℝ q) (t u : ℝ) :
    deriv (areaMonopoleLogitShift q t) u = deriv q (u + 2 * Real.pi * t) := by
  have h := ((hq (u + 2 * Real.pi * t)).hasDerivAt.comp u
    ((hasDerivAt_id' u).add_const (2 * Real.pi * t))).deriv
  change deriv (fun v => q (v + 2 * Real.pi * t)) u = _
  simpa only [Function.comp_def, mul_one] using h

private def areaOrbit_reciprocalCoordinate (a b u : ℝ) : ℝ :=
  Real.log ((1-a*u)/(1-b*u))

private theorem areaOrbit_reciprocalCoordinate_bigO (a b : ℝ) :
    areaOrbit_reciprocalCoordinate a b =O[𝓝 0] (fun u => u) := by
  have hc (v : ℝ) : DifferentiableAt ℝ (fun u : ℝ => 1-v*u) 0 := by fun_prop
  have hrat := (hc a).div (hc b) (by norm_num)
  have hl := hrat.log (by norm_num)
  have hd : DifferentiableAt ℝ (areaOrbit_reciprocalCoordinate a b) (0 : ℝ) := hl
  have h := hd.hasDerivAt.isBigO_sub
  have hz : areaOrbit_reciprocalCoordinate a b 0 = 0 := by simp [areaOrbit_reciprocalCoordinate]
  simpa only [hz, sub_zero] using h

private theorem areaOrbit_reciprocalCoordinate_eq {a b r : ℝ} (hab : a < b)
    (hr : r ∈ Iio a ∪ Ioi b) (h0 : r ≠ 0) :
    areaOrbit_reciprocalCoordinate a b r⁻¹ = Real.log ((r-a)/(r-b)) := by
  have hb : r ≠ b := hr.elim
    (fun h => ((show r < a from h).trans hab).ne)
    (fun h => (show b < r from h).ne')
  unfold areaOrbit_reciprocalCoordinate
  congr 1
  field_simp [h0, sub_ne_zero.mpr hb]

/-- A single integrable square envelope for all real translates of a compact
C¹ logit profile under negative projective reflection. -/
private theorem areaOrbit_exterior_profile_envelope {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) :
    ∃ E : ℝ → ℝ, Integrable (fun r => (E r)^2) ∧
      ∀ t r, ‖areaReflectedLogitProfile a b (areaMonopoleLogitShift q t) r‖ ≤ E r := by
  obtain ⟨M₀, hM₀⟩ := (areaOrbit_support hR).exists_bound_of_continuous hq.continuous
  have hD : HasCompactSupport (deriv q) := (areaOrbit_support hR).of_isClosed_subset
    isClosed_closure tsupport_deriv_subset
  obtain ⟨M₁, hM₁⟩ := hD.exists_bound_of_continuous hq.continuous_deriv_one
  let C := max (2 * M₀) M₁
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hM₁ 0).trans (le_max_right _ _))
  let X := Iio a ∪ Ioi b
  let V := fun r : ℝ => Real.log ((r-a)/(r-b))
  let E := fun r : ℝ => if r ∈ X then C * min 1 ‖V r‖ else C
  have hMeas : Measurable V := Real.measurable_log.comp
    ((measurable_id.sub measurable_const).div (measurable_id.sub measurable_const))
  have hEmeas : Measurable E :=
    (measurable_const.mul (measurable_const.min hMeas.norm)).ite
      (measurableSet_Iio.union measurableSet_Ioi) measurable_const
  have hE₀ (r : ℝ) : 0 ≤ E r := by
    unfold E
    split_ifs
    · exact mul_nonneg hC (le_min zero_le_one (norm_nonneg _))
    · exact hC
  have hE₁ (r : ℝ) : E r ≤ C := by
    unfold E
    split_ifs
    · exact mul_le_of_le_one_right hC (min_le_left _ _)
    · rfl
  have hLocal : LocallyIntegrable (fun r => E r ^ 2) volume :=
    (locallyIntegrable_const (C^2)).mono (hEmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun r => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hE₀ r) (hE₁ r) 2)
  have hBig (l : Filter ℝ) (hl : Tendsto (fun r : ℝ => r⁻¹) l (𝓝 0))
      (he : ∀ᶠ r in l, r ∈ X ∧ r ≠ 0) :
      E =O[l] fun r => r⁻¹ := by
    have hV : V =O[l] fun r => r⁻¹ := by
      apply ((areaOrbit_reciprocalCoordinate_bigO a b).comp_tendsto hl).congr'
          _ EventuallyEq.rfl
      exact he.mono fun r hr => areaOrbit_reciprocalCoordinate_eq hab hr.1 hr.2
    refine (IsBigO.of_bound' (f := E) (g := fun r => C * V r) ?_).trans (hV.const_mul_left C)
    filter_upwards [he] with r hr
    rw [show E r = C * min 1 ‖V r‖ by simp only [E, ite_eq_left hr.1],
      Real.norm_of_nonneg (mul_nonneg hC (le_min zero_le_one (norm_nonneg _))),
      norm_mul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC
  have hTop := hBig atTop tendsto_inv_atTop_zero
    ((eventually_gt_atTop (max b 0)).mono fun r hr =>
      ⟨Or.inr ((le_max_left _ _).trans_lt hr), ((le_max_right _ _).trans_lt hr).ne'⟩)
  have hBot := hBig atBot tendsto_inv_atBot_zero
    ((eventually_lt_atBot (min a 0)).mono fun r hr =>
      ⟨Or.inl (hr.trans_le (min_le_left _ _)), (hr.trans_le (min_le_right _ _)).ne⟩)
  refine ⟨E, hLocal.integrable_of_isBigO_atBot_atTop
    (by simpa only [inv_pow] using hBot.pow 2) (areaInvPow_integrableAt 2).2
    (by simpa only [inv_pow] using hTop.pow 2) (areaInvPow_integrableAt 2).1, fun t r => ?_⟩
  by_cases hr : r ∈ X
  · rw [areaReflectedLogitProfile, ite_eq_left hr, show E r = C * min 1 ‖V r‖ by
      simp only [E, ite_eq_left hr]]
    change ‖q (0 + 2 * Real.pi * t) - q (V r + 2 * Real.pi * t)‖ ≤ _
    rw [mul_min_of_nonneg _ _ hC, le_min_iff]
    constructor
    · rw [mul_one]
      have hb := norm_sub_le (q (0+2*Real.pi*t)) (q (V r+2*Real.pi*t))
      linarith [hM₀ (0+2*Real.pi*t), hM₀ (V r+2*Real.pi*t), le_max_left (2*M₀) M₁]
    · have hb := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hq.differentiable (by simp) z) (fun z _ => hM₁ z)
        (mem_univ (V r + 2*Real.pi*t)) (mem_univ (0 + 2*Real.pi*t))
      rw [show 0 + 2*Real.pi*t - (V r + 2*Real.pi*t) = -V r by ring, norm_neg] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [areaReflectedLogitProfile, ite_eq_right hr, sub_zero,
      show E r = C by simp only [E, ite_eq_right hr]]
    have hM : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    exact (hM₀ _).trans ((by linarith : M₀ ≤ 2 * M₀).trans (le_max_left _ _))

private theorem areaOrbit_exterior_profile_L2 {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) (s : ℝ) :
    Tendsto (fun t => ∫ r, (areaReflectedLogitProfile a b (areaMonopoleLogitShift q t) r -
      areaReflectedLogitProfile a b (areaMonopoleLogitShift q s) r)^2) (𝓝 s) (𝓝 0) := by
  obtain ⟨E, hE, hbound⟩ := areaOrbit_exterior_profile_envelope hab hq hR
  let g := fun t => areaReflectedLogitProfile a b (areaMonopoleLogitShift q t)
  have hg (t : ℝ) : Continuous (g t) :=
    (areaReflectedLogitProfile_contDiff hab (hq.comp (contDiff_id.add contDiff_const))
      (areaMonopoleLogitShift_support hR t)).continuous
  have hpoint (r : ℝ) : Continuous fun t => g t r := by
    by_cases hr : r ∈ Iio a ∪ Ioi b
    · simp only [g, areaReflectedLogitProfile, ite_eq_left hr, areaMonopoleLogitShift]
      fun_prop
    · simp only [g, areaReflectedLogitProfile, ite_eq_right hr, sub_zero, areaMonopoleLogitShift]
      fun_prop
  have hz : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => 4 * E r ^ 2)
    (.of_forall fun t => (((hg t).sub (hg s)).pow 2).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun r => ?_) (hE.const_mul 4) (ae_of_all _ fun r => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hh := (norm_sub_le (g t r) (g s r)).trans (add_le_add (hbound t r) (hbound s r))
    rw [Real.norm_eq_abs, ← two_mul] at hh
    simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hh 2
  · have h := (((hpoint r).tendsto s).sub (tendsto_const_nhds (x := g s r))).pow 2
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

private theorem areaOrbit_shift_deriv_L2 {q : ℝ → ℝ} {R : ℝ}
    (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) (s : ℝ) :
    Tendsto (fun t => ∫ r, (deriv (areaMonopoleLogitShift q t - areaMonopoleLogitShift q s) r)^2)
      (𝓝 s) (𝓝 0) := by
  let P := areaMonopoleLogitShift q
  let S := R + 2 * Real.pi * (|s| + 1)
  have hP (t : ℝ) : Differentiable ℝ (P t) :=
    (hq.differentiable (by simp)).comp (differentiable_id.add_const _)
  have hDiff (t r : ℝ) : deriv (P t - P s) r =
      deriv q (r + 2 * Real.pi * t) - deriv q (r + 2 * Real.pi * s) := by
    rw [deriv_sub (hP t r) (hP s r), areaOrbit_shift_deriv (hq.differentiable (by simp)),
      areaOrbit_shift_deriv (hq.differentiable (by simp))]
  have hWin : ∀ᶠ t in 𝓝 s, |t| < |s| + 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  have hSz (t : ℝ) (ht : |t| ≤ |s|+1) (r : ℝ) (hr : S < |r|) :
      deriv q (r + 2 * Real.pi * t) = 0 := by
    apply areaOrbit_deriv_zero hR
    have ha := abs_sub (r + 2 * Real.pi*t) (2 * Real.pi*t)
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ha
    dsimp only [S] at hr
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)]
  have hd : Continuous (deriv q) := hq.continuous_deriv_one
  have hD : HasCompactSupport (deriv q) := (areaOrbit_support hR).of_isClosed_subset
    isClosed_closure tsupport_deriv_subset
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuous hd
  let E := (Icc (-S) S).indicator (fun _ => (2*M)^2)
  have hE : Integrable E := by
    dsimp only [E]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  change Tendsto (fun t => ∫ r, (deriv (P t - P s) r)^2) (𝓝 s) (𝓝 0)
  simp_rw [hDiff]
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence E
    (.of_forall fun t => by fun_prop) (hWin.mono fun t ht => ae_of_all _ fun r => ?_)
    hE (ae_of_all _ fun r => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hr : r ∈ Icc (-S) S
    · rw [show E r = (2*M)^2 by simp [E, indicator_of_mem hr]]
      have hh := (norm_sub_le (deriv q (r+2*Real.pi*t)) (deriv q (r+2*Real.pi*s))).trans
        (add_le_add (hM _) (hM _))
      rw [Real.norm_eq_abs, ← two_mul] at hh
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    · have hr' : S < |r| := lt_of_not_ge fun h => hr (abs_le.mp h)
      simp [E, indicator_of_notMem hr, hSz t ht.le r hr', hSz s (by linarith) r hr']
  · have hp : Continuous fun t : ℝ => deriv q (r + 2 * Real.pi * t) := by fun_prop
    have h := ((hp.tendsto s).sub (tendsto_const_nhds
      (x := deriv q (r + 2 * Real.pi * s)))).pow 2
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

private theorem areaOrbit_signed_deriv_L2 {a b R : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) (s : ℝ) :
    Tendsto (fun t => ∫ r, (deriv (areaReflectedLogitProfile a b
      (areaMonopoleLogitShift q t - areaMonopoleLogitShift q s)) r)^2) (𝓝 s) (𝓝 0) := by
  let P := areaMonopoleLogitShift q
  let S := R + 2 * Real.pi * (|s| + 1)
  let C := 2 * Real.exp S / (b-a)
  have hC : 0 ≤ C := by dsimp [C]; positivity [sub_pos.mpr hab]
  have hP (t : ℝ) : ContDiff ℝ 1 (P t) := hq.comp (contDiff_id.add contDiff_const)
  have hWin : ∀ᶠ t in 𝓝 s, |t| < |s| + 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  have hLimit := (areaOrbit_shift_deriv_L2 hq hR s).const_mul C
  rw [mul_zero] at hLimit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (.of_forall fun t => integral_nonneg fun _ => sq_nonneg _) (hWin.mono fun t ht => ?_)
  have hsupp (u : ℝ) (hu : S < |u|) : (P t - P s) u = 0 := by
    have h1 (v : ℝ) (hv : |v| ≤ |s| + 1) : R + |2 * Real.pi * v| < |u| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      dsimp only [S] at hu
      linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * Real.pi)]
    exact sub_eq_zero.mpr ((areaMonopoleLogitShift_support hR t u (h1 t ht.le)).trans
      (areaMonopoleLogitShift_support hR s u (h1 s (by linarith))).symm)
  let p := P t - P s
  let g := areaReflectedLogitProfile a b p
  have hp : ContDiff ℝ 1 p := (hP t).sub (hP s)
  have hg := areaReflectedLogitProfile_lineData hab hp hsupp
  have hgs : Integrable (fun r => deriv g r ^ 2) :=
    (memLp_two_iff_integrable_sq hg.2.2.1.aestronglyMeasurable).1 hg.2.2.1
  have hps : Integrable (fun u => deriv p u ^ 2) := by
    have hK : HasCompactSupport (deriv p) :=
      (areaOrbit_support hsupp).of_isClosed_subset isClosed_closure tsupport_deriv_subset
    apply (hp.continuous_deriv_one.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hK.mul_left (f' := deriv p))
  have hb := areaReflectedLogitProfile_exterior_energy_le hab (hp.differentiable (by simp))
    S (fun _ hu => areaOrbit_deriv_zero hsupp hu)
  change (∫⁻ r in Iio a ∪ Ioi b, ENNReal.ofReal (deriv g r ^ 2)) ≤
    ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (deriv p u ^ 2) at hb
  rw [← areaReflectedLogitProfile_energy_eq_exterior p,
    ← ofReal_integral_eq_lintegral_ofReal hgs (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hps (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hC] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _))).1 hb

open private LineData LineData.mk LineData.smooth LineData.derivInt LineData.decayPos
  LineData.decayNeg fourier_deriv_improper line_half_pairing
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem areaOrbit_transform_sub {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g)
    (hfg : LineData (f-g)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    transform1 (f-g) ξ = transform1 f ξ - transform1 g ξ := by
  have hf' := fourier_deriv_improper (LineData.smooth hf) (LineData.derivInt hf) (LineData.decayPos hf) (LineData.decayNeg hf) hξ
  have hg' := fourier_deriv_improper (LineData.smooth hg) (LineData.derivInt hg) (LineData.decayPos hg) (LineData.decayNeg hg) hξ
  have hfg' := fourier_deriv_improper (LineData.smooth hfg) (LineData.derivInt hfg) (LineData.decayPos hfg) (LineData.decayNeg hfg) hξ
  let M := ((ξ : ℂ)*Complex.I) * (Real.sqrt (2*Real.pi) : ℂ)
  have hM : M ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne')
  change _ = M * transform1 f ξ at hf'
  change _ = M * transform1 g ξ at hg'
  change _ = M * transform1 (f-g) ξ at hfg'
  apply mul_left_cancel₀ hM
  rw [mul_sub, ← hf', ← hg', ← hfg']
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  let K := fun u : ℝ => Complex.exp (↑(-2 * Real.pi * u * (ξ/(2*Real.pi))) * Complex.I)
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hI {v : ℝ → ℝ} (hv : LineData v) :
      Integrable (fun u => K u * ((deriv v u : ℝ) : ℂ)) := by
    refine (Complex.ofRealCLM.integrable_comp (LineData.derivInt hv)).norm.mono'
      (hK.mul (Complex.continuous_ofReal.comp (LineData.smooth hv).continuous_deriv_one)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hKn : ‖K u‖ = 1 := by
      dsimp only [K]
      rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal]
    change ‖K u * ((deriv v u : ℝ) : ℂ)‖ ≤ ‖((deriv v u : ℝ) : ℂ)‖
    rw [norm_mul, hKn, one_mul]
  change (∫ u, K u * ((deriv (f-g) u : ℝ) : ℂ)) =
    (∫ u, K u * ((deriv f u : ℝ) : ℂ)) - ∫ u, K u * ((deriv g u : ℝ) : ℂ)
  rw [← integral_sub (hI hf) (hI hg)]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    change K u * ((deriv (f-g) u : ℝ) : ℂ) =
      K u * ((deriv f u : ℝ) : ℂ) - K u * ((deriv g u : ℝ) : ℂ)
    rw [deriv_sub ((LineData.smooth hf).differentiable (by simp) u) ((LineData.smooth hg).differentiable (by simp) u),
      Complex.ofReal_sub, mul_sub]

private theorem areaOrbit_signed_sub (c : Constants) (H : Harmonics) (I : Band)
    {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g) (hfg : LineData (f-g)) :
    scalarMonopoleSignedAmp c H I (f-g) =
      scalarMonopoleSignedAmp c H I f - scalarMonopoleSignedAmp c H I g := by
  funext k i
  rcases i with ⟨i,j⟩ | ⟨⟨⟩⟩
  · simp [Pi.sub_apply, scalarMonopoleSignedAmp]
  · by_cases hk : 2 * ‖k‖ = 0
    · have hn : ‖k‖ = 0 := by linarith
      simp [scalarMonopoleSignedAmp, Pi.sub_apply, hn]
    · simp only [scalarMonopoleSignedAmp, Pi.sub_apply, Sum.elim_inr,
        areaOrbit_transform_sub hf hg hfg hk, mul_sub, sub_div]

private theorem areaOrbit_reflection_sub (a b : ℝ) (f g : ℝ → ℝ) :
    areaReflectedLogitProfile a b (f-g) =
      areaReflectedLogitProfile a b f - areaReflectedLogitProfile a b g := by
  funext r
  by_cases hr : r ∈ Iio a ∪ Ioi b
  · simp only [areaReflectedLogitProfile, Pi.sub_apply, ite_eq_left hr]
    ring
  · simp [areaReflectedLogitProfile, hr]

/-- Strong one-particle continuity on the physical degree-zero reflected orbit. -/
theorem areaExteriorMonopoleOrbit_continuous (c : Constants) (H : Harmonics) (I : Band)
    {q : ℝ → ℝ} {R : ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) :
    Continuous (fun t => ampLp (areaExteriorMonopoleOrbit c H I q t)) := by
  let P := areaMonopoleLogitShift q
  let g := fun t => areaReflectedLogitProfile I.A I.B (P t)
  let D := fun f => scalarMonopoleSignedAmp c H I f
  have hP (t : ℝ) : ContDiff ℝ 1 (P t) := hq.comp (contDiff_id.add contDiff_const)
  have hG (t : ℝ) := areaReflectedLogitProfile_lineData (areaOrbit_band I) (hP t)
    (areaMonopoleLogitShift_support hR t)
  have hL (t : ℝ) : LineData (g t) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hG t
    exact LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
  change Continuous (fun t => ampLp (D (g t)))
  refine continuous_iff_continuousAt.mpr fun s => ?_
  change Tendsto (fun t => ampLp (D (g t))) (𝓝 s) (𝓝 (ampLp (D (g s))))
  rw [ampLp_tendsto (fun t => scalarMonopoleSignedAmp_amplitude c H I (hG t))
    (scalarMonopoleSignedAmp_amplitude c H I (hG s))]
  have hD (t : ℝ) :
      let d := areaReflectedLogitProfile I.A I.B (P t - P s)
      ContDiff ℝ 1 d ∧ MemLp d 2 volume ∧ MemLp (deriv d) 2 volume ∧
        Integrable (deriv d) ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto d atBot (𝓝 0) := by
    apply areaReflectedLogitProfile_lineData (areaOrbit_band I) ((hP t).sub (hP s))
      (R := max (R + |2 * Real.pi * t|) (R + |2 * Real.pi * s|))
    intro u hu
    exact sub_eq_zero.mpr ((areaMonopoleLogitShift_support hR t u
      ((le_max_left _ _).trans_lt hu)).trans
      (areaMonopoleLogitShift_support hR s u ((le_max_right _ _).trans_lt hu)).symm)
  have hDiff (t : ℝ) :
      normAmp (D (g t) - D (g s)) ≤ Real.sqrt
        (((∫ r, (deriv (areaReflectedLogitProfile I.A I.B (P t - P s)) r)^2) +
          (∫ r, (g t r - g s r)^2)) / c.hbar) := by
    let d := areaReflectedLogitProfile I.A I.B (P t - P s)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hD t
    have hd : LineData d := LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
    have he : d = g t - g s := areaOrbit_reflection_sub I.A I.B (P t) (P s)
    have hL' : LineData (g t - g s) := he ▸ hd
    rw [← areaOrbit_signed_sub c H I (hL t) (hL s) hL', ← he]
    unfold normAmp
    apply Real.sqrt_le_sqrt
    rw [scalarMonopoleSignedAmp_gram c H I (hD t) (hD t)]
    simp only [modeFourierPair, scalarMonopole_at_mode, Complex.div_ofReal_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have hh := (Complex.re_le_norm _).trans (line_half_pairing hd hd).2
    change 2 * (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 d ξ) *
      transform1 d ξ).re / c.hbar ≤ _
    apply div_le_div_of_nonneg_right _ c.quantum.le
    have he' (r : ℝ) : d r = g t r - g s r := congrFun he r
    simp_rw [← he']
    linarith
  have hd := areaOrbit_signed_deriv_L2 (areaOrbit_band I) hq hR s
  have hg := areaOrbit_exterior_profile_L2 (areaOrbit_band I) hq hR s
  have h := ((hd.add hg).div_const c.hbar).sqrt
  simp only [add_zero, zero_div, Real.sqrt_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall hDiff)

/-- Strong continuity of the actual physical Weyl columns at every dilation. -/
theorem areaExteriorMonopoleOrbit_Weyl_continuous (w : Field x) {L : ℝ} (hL : 0 < L)
    {q : ℝ → ℝ} {R : ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0)
    (u : x.H.E) :
    Continuous (fun t => w.W (dilate L (areaExteriorMonopoleOrbit c H I q t)) u) :=
  areaExteriorWeyl_strong_continuous w hL _
    (fun t => (areaExteriorMonopoleOrbit_domain c H I hq hR t).1)
    (areaExteriorMonopoleOrbit_continuous c H I hq hR) u

open private adjoint_commute_left from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-- The algebra generated by every installed smooth compact scalar monopole
read on the literal marked interval. -/
def areaMonopoleIntervalAlgebra (w : Field x) (B : FlatInverse e H I) (L : ℝ) :
    Algebra x.H :=
  generated {A | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ I.range ∧
    smoothList (scalarMonopole f) I.range ∧ A = intervalRead w B L (scalarMonopole f)}

/-- The reflected orbit commutes with the algebra of the installed scalar
monopole reads, at every positive dilation and real orbit parameter. -/
theorem areaExteriorMonopoleOrbit_mem_commutant (w : Field x) (B : FlatInverse e H I)
    {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ} {R : ℝ}
    (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) (t : ℝ) :
    unitaryOp (w.W (dilate L (areaExteriorMonopoleOrbit c H I q t))) ∈
      commutant (areaMonopoleIntervalAlgebra w B L) := by
  let U := w.W (dilate L (areaExteriorMonopoleOrbit c H I q t))
  let G : Algebra x.H := {A | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ I.range ∧
    smoothList (scalarMonopole f) I.range ∧ A = intervalRead w B L (scalarMonopole f)}
  have hG : ∀ V ∈ G, Commute (unitaryOp U) V := by
    rintro V ⟨f, hf, hfS, hY, rfl⟩
    have hp : ContDiff ℝ 1 (areaMonopoleLogitShift q t) :=
      hq.comp (contDiff_id.add contDiff_const)
    have hg := areaReflectedLogitProfile_lineData (areaOrbit_band I) hp
      (areaMonopoleLogitShift_support hR t)
    apply fixed_mark_commute w (dilate_valid hL (scalarMonopoleSignedAmp_amplitude c H I hg))
      (dilate_valid hL (B.finite _ hY).1)
    rw [dilate_pair hL]
    exact scalarMonopoleSignedAmp_test_im_zero B hg
      (fun _ hr => areaReflectedLogitProfile_deriv_zero hr _) hf hfS hY
  have hBoth : unitaryOp U ∈ commutant (G ∪ (fun V => V.adjoint) '' G) := by
    rintro V (hV | ⟨A, hA, rfl⟩)
    · exact hG V hV
    · have hi := adjoint_commute_left U A (hG A hA)
      have hs := congrArg star hi.eq
      unfold Commute SemiconjBy
      simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_adjoint] using hs.symm
  intro T hT
  exact (hT _ hBoth).symm

/-- The physical scalar upper trial on the installed degree-zero algebra.
All integrals are columnwise Bochner integrals over real time. -/
theorem areaExteriorMonopoleOrbit_weighted_trial (w : Field x) (B : FlatInverse e H I)
    {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ} {R : ℝ}
    (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) (s : ℝ) :
    ∃ C : Op x.H, C ∈ commutant (areaMonopoleIntervalAlgebra w B L) ∧
      ‖C‖ ≤ Real.sqrt s / 2 ∧
      ∀ u, C u = ∫ t, areaScalarDualKernel s t •
        w.W (dilate L (areaExteriorMonopoleOrbit c H I q t)) u := by
  let U := fun t => w.W (dilate L (areaExteriorMonopoleOrbit c H I q t))
  have hU (u : x.H.E) : AEStronglyMeasurable (fun t => U t u) volume :=
    (areaExteriorMonopoleOrbit_Weyl_continuous w hL hq hR u).aestronglyMeasurable
  have hk := areaScalarDualKernel_integrable s
  refine ⟨areaWeightedOrbit U hU (areaScalarDualKernel s) hk, ?_, ?_, fun _ => rfl⟩
  · intro T hT
    exact areaWeightedOrbit_commute U hU _ hk T fun t =>
      areaExteriorMonopoleOrbit_mem_commutant w B hL hq hR t T hT
  · exact (areaWeightedOrbit_norm_le U hU _ hk).trans_eq (areaScalarDualKernel_integral_norm s)

open private cis_add_arg from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- Angular Fourier translation with the actual time normalization and sign. -/
theorem areaMonopoleLogitShift_fourier {q : ℝ → ℝ} (hq : Integrable q) (t p : ℝ) :
    transform1 (areaMonopoleLogitShift q t) p =
      cis (2 * Real.pi * p * t) * transform1 q p := by
  let F := fun u => cis (-p*u) * (q u : ℂ)
  have hi : Integrable (areaMonopoleLogitShift q t) :=
    hq.comp_add_right (2 * Real.pi * t)
  rw [transform1_of_integrable hi, transform1_of_integrable hq]
  let τ := 2 * Real.pi * t
  have ht : (∫ u, F (u+τ)) = ∫ u, F u :=
    (measurePreserving_add_right (volume : Measure ℝ) τ).integral_comp
      (Homeomorph.addRight τ).measurableEmbedding F
  have he (u : ℝ) : cis (-p*u) * (areaMonopoleLogitShift q t u : ℂ) =
      cis (2 * Real.pi * p * t) * F (u+τ) := by
    dsimp only [F]
    rw [← mul_assoc, ← cis_add_arg,
      show 2 * Real.pi * p * t + -p * (u + τ) = -p*u by dsimp [τ]; ring]
    rfl
  simp_rw [he, integral_const_mul, ht, mul_div_assoc]
  rfl

end QG.Scalar.Laboratory

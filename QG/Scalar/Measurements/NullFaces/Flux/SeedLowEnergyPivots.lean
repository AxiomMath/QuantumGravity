import QG.Scalar.Measurements.NullFaces.Flux.SeedEvenEnergyMean
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleLimit

/-! Smooth nonvanishing coefficients of the three low radial weights. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param)
open QG.Canonical.Null (Diamond Strict φu φr c₁ lowW polarW)
open scoped ContDiff Topology Interval

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem lowEnergy_positive (R : ℝ) (hR : 0 < R) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 R := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  exact h.mono (fun _ hr => ⟨hr.1,hr.2.le⟩)

private theorem lowEnergy_divide_radius {R : ℝ} (hR : 0 < R) (p : ℕ)
    {f : ℝ → ℝ} {u : ℝ} (hf : ∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m f r)
    (hu : Tendsto (fun r => f r / r^p) (𝓝[>] (0 : ℝ)) (𝓝 u)) :
    ∃ g : ℝ → ℝ, (∀ r ∈ Icc 0 R, ∀ m : ℕ, ContDiffAt ℝ m g r) ∧
      ∀ r ∈ Ioc 0 R, f r = r^p * g r := by
  induction p generalizing f with
  | zero => exact ⟨f,hf,by simp⟩
  | succ p ih =>
    have h0 : 0 ∈ Icc 0 R := ⟨le_rfl,hR.le⟩
    have hPow : Tendsto (fun r : ℝ => r^(p+1)) (𝓝[>] (0 : ℝ)) (𝓝 (0^(p+1))) :=
      (continuous_id.pow _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hEq : (fun r => r^(p+1)*(f r/r^(p+1))) =ᶠ[𝓝[>] (0 : ℝ)] f := by
      filter_upwards [lowEnergy_positive R hR] with r hr
      field_simp [hr.1.ne']
    have hLimit : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero p),zero_mul] using (hPow.mul hu).congr' hEq
    have hf0 : f 0 = 0 := tendsto_nhds_unique
      ((hf 0 h0 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hLimit
    let m := seedTraceRadiusMean 0 (deriv f)
    have hm (r : ℝ) (hr : r ∈ Icc 0 R) (n : ℕ) : ContDiffAt ℝ n m r :=
      (seedEvenEnergy_mean_jet hr (fun t ht =>
        ((hf t ht (n+1)).fderiv_right (by norm_cast)).clm_apply contDiffAt_const)).1
    have hFac (r : ℝ) (hr : r ∈ Ioc 0 R) : f r = r*m r := by
      have hSub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
      have hInt : ContinuousOn (deriv f) (Icc 0 r) := fun t ht =>
        ((hf t (hSub ht) 1).fderiv_right (m := 0) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
        (fun t ht => (hf t (hSub ht) 0).continuousAt.continuousWithinAt)
        (fun t ht => (hf t (hSub (Ioo_subset_Icc_self ht)) 1).differentiableAt_one.hasDerivAt)
        (hInt.intervalIntegrable_of_Icc hr.1.le)
      have hMean := flatFaceRayMean_eq_integral 0 (fun p => deriv f p.1.2) 0 r (0 : Space3)
      rw [hf0,sub_zero] at hFTC
      simpa [m,seedTraceRadiusMean,smul_eq_mul,hFTC] using hMean.symm
    have hQuot : (fun r => f r/r^(p+1)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => m r/r^p := by
      filter_upwards [lowEnergy_positive R hR] with r hr
      rw [hFac r hr,pow_succ]
      field_simp [hr.1.ne']
    obtain ⟨g,hg,hFit⟩ := ih hm (hu.congr' hQuot)
    exact ⟨g,hg,fun r hr => by rw [hFac r hr,hFit r hr,pow_succ]; ring⟩

private theorem lowEnergy_nonzero {R B : ℝ} (hR : 0 < R) (hB : 1 ≤ B) {u : ℝ → ℝ}
    (hu : ContinuousAt u 0) (hLow : ∀ r ∈ Ioc 0 R, B⁻¹ ≤ |u r|) :
    ∀ r ∈ Icc 0 R, u r ≠ 0 := by
  have hPos : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hB)
  intro r hr
  rcases hr.1.eq_or_lt with hr₀ | hr₀
  · subst r
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds
      (hu.abs.tendsto.mono_left nhdsWithin_le_nhds) ((lowEnergy_positive R hR).mono hLow)
    exact abs_pos.mp (hPos.trans_le h)
  · exact abs_pos.mp (hPos.trans_le (hLow r ⟨hr₀,hr.2⟩))

/-- The monopole weight, dipole inner weight and dipole outer weight have orders one, two and three. -/
theorem SeedDiamondRawInputs.lowEnergy_pivots (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∃ U : ℝ → ℝ,
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ,
        ContDiffAt ℝ m (φu D) r ∧ ContDiffAt ℝ m (φr D) r ∧ ContDiffAt ℝ m U r) ∧
      (∀ r ∈ Icc 0 D.rim, φu D r ≠ 0 ∧ φr D r ≠ 0 ∧ U r ≠ 0) ∧
      EqOn (fun r => -lowW D r / c₁ D r) (fun r => r^3 * U r) (Ioc 0 D.rim) := by
  intro D hStrict
  have h0 : 0 ∈ Icc 0 D.rim := ⟨le_rfl,P.rim_pos.le⟩
  have hS (r : ℝ) (hr : r ∈ Icc 0 D.rim) := P.evenEnergy_coefficients hχ hz r hr
  have hW (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m (lowW D) r := by
    obtain ⟨hR,hU,hK,hV⟩ := hS r hr
    have hF := hR.of_le (by simp : (m : ℕ∞ω) ≤ ∞)
    have hG := hU.of_le (by simp : (m : ℕ∞ω) ≤ ∞)
    have hL := hK.of_le (by simp : (m : ℕ∞ω) ≤ ∞)
    have hT := hV.of_le (by simp : (m : ℕ∞ω) ≤ ∞)
    unfold lowW polarW c₁
    exact ((contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).mul hL).sub
      (contDiffAt_const.mul hT))).add (((contDiffAt_const.mul hT).mul
      (contDiffAt_id.pow 2)).mul (hF.pow 2))).sub
      ((((contDiffAt_id.pow 2).mul hF).mul contDiffAt_id).mul hG)
  obtain ⟨W,hWs,hFactor⟩ := lowEnergy_divide_radius P.rim_pos 5 hW
    (P.realize_dipole_tip_limit hχ hz)
  have hφu := lowEnergy_nonzero P.rim_pos hStrict.1 (hS 0 h0).2.1.continuousAt
    (fun r hr => ((hStrict.2 r hr).1 rfl).1)
  have hφr := lowEnergy_nonzero P.rim_pos hStrict.1 (hS 0 h0).1.continuousAt
    (fun r hr => ((hStrict.2 r hr).1 rfl).2.1)
  have hWN : ∀ r ∈ Icc 0 D.rim, W r ≠ 0 := by
    refine lowEnergy_nonzero P.rim_pos hStrict.1 (hWs 0 h0 0).continuousAt ?_
    intro r hr
    have hh := ((hStrict.2 r hr).1 rfl).2.2
    rwa [hFactor r hr,mul_div_cancel_left₀ _ (pow_ne_zero 5 hr.1.ne')] at hh
  let U (r : ℝ) := -W r/φr D r
  refine ⟨U,?_,fun r hr => ⟨hφu r hr,hφr r hr,div_ne_zero (neg_ne_zero.mpr (hWN r hr)) (hφr r hr)⟩,?_⟩
  · intro r hr m
    have hF := (hS r hr).1.of_le (by simp : (m : ℕ∞ω) ≤ ∞)
    exact ⟨(hS r hr).2.1.of_le (by simp),hF,((hWs r hr m).neg.div hF (hφr r hr))⟩
  · intro r hr
    change -lowW D r / (r^2*φr D r) = r^3 * (-W r / φr D r)
    rw [hFactor r hr]
    field_simp [hr.1.ne',hφr r (Ioc_subset_Icc_self hr)]

end QG.Scalar.Laboratory

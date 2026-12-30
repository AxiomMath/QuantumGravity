import QG.Scalar.Measurements.Survey.Rim.PilotRimGridEnergyExterior
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridMomentWeights
import QG.Scalar.Geometry.Flow.LabelHessianEnergy

/-! Fourier concentration and its Cartesian gradient form for the installed TT tensor. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 2200000

open private rim_fourier_mass from QG.Scalar.Measurements.Survey.Rim.PilotRimGridMomentWeights
open private configuration_amplitude configuration_pair from QG.Scalar.Geometry.Flow.LabelHessianEnergy

private theorem rimGridEnergy_parseval (s : Slice) (K : ℝ) :
    Integrable (fun ξ => (‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice s) ξ) ∧
      (∫ ξ, (‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice s) ξ) =
        (∑ j : Axis, flat (sliceD j s) (sliceD j s))/K^2 := by
  let u := weightedSlice (fun ξ : Space3 => ‖ξ‖) s
  have hSq : Integrable (ScalarModel.sq u) := by
    unfold ScalarModel.sq
    apply integrable_finsetSum
    intro i _
    have hi := (configuration_amplitude s).1 i
    exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hDensity (ξ : Space3) : ScalarModel.sq u ξ = ‖ξ‖^2 * ScalarModel.sq (fourierSlice s) ξ := by
    simp only [u, ScalarModel.sq, weightedSlice, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg ξ), mul_pow, Finset.mul_sum]
  have hMass : (∫ ξ, ScalarModel.sq u ξ) = ∑ j : Axis, flat (sliceD j s) (sliceD j s) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← configuration_pair s, ← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun ξ => ?_
    simp only [ScalarModel.sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hScale : (fun ξ => (‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice s) ξ) =
      fun ξ => ScalarModel.sq u ξ / K^2 := by
    funext ξ
    rw [hDensity, div_pow]
    ring
  rw [hScale]
  exact ⟨hSq.div_const _, by rw [integral_div, hMass]⟩

private theorem rimGridEnergy_normalizedDensity (g : TT) (ξ : Space3) :
    ScalarModel.sq (fourierSlice (pilotRimNormalize g,0)) ξ =
      (Real.sqrt (flat (g,0) (g,0)))⁻¹^2 * ScalarModel.sq (fourierSlice (g,0)) ξ := by
  let t := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  have hSlice : ((pilotRimNormalize g,0) : Slice) = t • ((g,0) : Slice) := by
    rw [Prod.smul_mk, smul_zero]
    rfl
  rw [hSlice, fourierSlice_smul]
  simp only [ScalarModel.sq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum, t]

private theorem rimGridEnergy_radialClose {η K : ℝ} (hη : η ≤ 1) (hK : 0 < K)
    {p ξ : Space3} (hp : ‖p‖ = K) (hξ : ξ ∈ pairedCarriers p (η*K)) :
    |(‖ξ‖/K)^2 - 1| ≤ 3*η := by
  have hDistance : |‖ξ‖-K| ≤ η*K := by
    rcases hξ with h | h
    · have h' : |‖ξ‖-‖p‖| ≤ dist ξ p := by
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le _ _
      simpa only [hp] using h'.trans (mem_ball.mp h).le
    · have h' : |‖ξ‖-‖-p‖| ≤ dist ξ (-p) := by
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le _ _
      simpa only [norm_neg,hp] using h'.trans (mem_ball.mp h).le
  have hClose : |‖ξ‖/K - 1| ≤ η := by
    rw [← div_self hK.ne', ← sub_div, abs_div, abs_of_pos hK]
    exact (div_le_iff₀ hK).mpr hDistance
  have hu : 0 ≤ ‖ξ‖/K := div_nonneg (norm_nonneg _) hK.le
  have hUpper : ‖ξ‖/K + 1 ≤ 3 := by
    linarith [(abs_le.mp hClose).2]
  rw [show (‖ξ‖/K)^2 - 1 = (‖ξ‖/K - 1)*(‖ξ‖/K + 1) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ξ‖/K + 1)]
  simpa only [mul_comm η 3] using mul_le_mul hClose hUpper (by positivity) ((abs_nonneg _).trans hClose)

private theorem rimGridEnergy_compare {η K : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1) (hK : 0 < K)
    (f : TT) {p : Space3} (hp : ‖p‖ = K) (hf : flat (f,0) (f,0) = 1) :
    let U := (pairedCarriers p (η*K))ᶜ
    let J := fun ξ : Space3 => (1+‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (f,0)) ξ
    IntegrableOn J U →
    |(∫ ξ, (‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (f,0)) ξ) - 1| ≤ 3*η + ∫ ξ in U, J ξ := by
  intro U J hJ
  let d := ScalarModel.sq (fourierSlice (f,0))
  let w := fun ξ : Space3 => (‖ξ‖/K)^2 * d ξ
  have hd₀ (ξ : Space3) : 0 ≤ d ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hd,hdMass⟩ := rim_fourier_mass (f,0)
  change Integrable d at hd
  have hw : Integrable w := (rimGridEnergy_parseval (f,0) K).1
  have hU : MeasurableSet U := (measurableSet_ball.union measurableSet_ball).compl
  have hI : Integrable (U.indicator J) := (integrable_indicator_iff hU).mpr hJ
  have hDom (ξ : Space3) : |w ξ - d ξ| ≤ (3*η)*d ξ + U.indicator J ξ := by
    have hFactor : |w ξ - d ξ| = |(‖ξ‖/K)^2 - 1| * d ξ := by
      change |(‖ξ‖/K)^2 * d ξ - d ξ| = _
      rw [show (‖ξ‖/K)^2 * d ξ - d ξ = ((‖ξ‖/K)^2 - 1)*d ξ by ring,
        abs_mul, abs_of_nonneg (hd₀ ξ)]
    rw [hFactor]
    by_cases hξ : ξ ∈ U
    · rw [indicator_of_mem hξ]
      have hu : 0 ≤ ‖ξ‖/K := div_nonneg (norm_nonneg _) hK.le
      have ha : |(‖ξ‖/K)^2 - 1| ≤ (1+‖ξ‖/K)^2 := by
        apply abs_le.mpr
        constructor <;> nlinarith
      exact (mul_le_mul_of_nonneg_right ha (hd₀ ξ)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hd₀ ξ)))
    · rw [indicator_of_notMem hξ, add_zero]
      exact mul_le_mul_of_nonneg_right
        (rimGridEnergy_radialClose hη hK hp (by simpa [U] using hξ)) (hd₀ ξ)
  rw [← hf, ← hdMass, ← integral_sub hw hd]
  calc
    _ ≤ ∫ ξ, |w ξ - d ξ| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ξ => w ξ - d ξ)
    _ ≤ ∫ ξ, (3*η)*d ξ + U.indicator J ξ :=
      integral_mono (hw.sub hd).abs ((hd.const_mul _).add hI) hDom
    _ = _ := by rw [integral_add (hd.const_mul _) hI, integral_const_mul, integral_indicator hU, hdMass, hf, mul_one]

theorem pilotRimGridEnergy (χ : ContDiffBump (0 : Space3))
    {lo hi k ρ : ℝ} (hlo : 0 < lo) (hk : 0 < k) (hρ : 0 < ρ) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24 : ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      let w := fun ξ : Space3 => (‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (f,0)) ξ
      flat (f,0) (f,0) = 1 ∧ Integrable w ∧ |(∫ ξ, w ξ) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨a,_,L,ha,_,hL,hFlat⟩ := pilotRimTensor_flat_bounds χ (hi := hi) hlo
  let η := min 1 (ε/6)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨A,_,hExt⟩ := pilotRimGridEnergy_exterior χ hi 1 48 hη
  let d := ρ*(k*ρ)^48
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp hNat).const_mul_atTop
    (mul_pos hk hρ)
  have hRadius : Tendsto (fun N : ℕ => ρ/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hNat).const_mul ρ
  have hTail : Tendsto (fun N : ℕ =>
      a⁻¹ * (Fintype.card Component : ℝ) * (A/(d*(N:ℝ)))^2) atTop (𝓝 0) := by
    have hProd := hNat.const_mul_atTop (show 0 < d by dsimp [d]; positivity)
    have hInv := (tendsto_inv_atTop_zero.comp hProd).const_mul A
    simpa only [div_eq_mul_inv,mul_zero,zero_pow (by decide : 2 ≠ 0),Function.comp_apply] using
      (hInv.pow 2).const_mul (a⁻¹ * (Fintype.card Component : ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ), hGrow.eventually_ge_atTop L,
    hRadius.eventually_lt_const (lt_min zero_lt_one (half_pos hlo)),
    hTail.eventually_lt_const (half_pos hε)] with N hN hGrowN hRadiusN hTailN
  intro K r y p hy hb hp hTan hr hAnn f w
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hKr : K*r = (k*ρ)*(N:ℝ)^(1/24:ℝ) := by
    calc
      _ = (k*ρ)*((N:ℝ)^(25/24:ℝ)*(N:ℝ)⁻¹) := by dsimp only [K,r]; rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hN₀]; norm_num
  have hScale : r*(K*r)^48 = d*(N:ℝ) := by
    rw [hKr, mul_pow, ← Real.rpow_mul_natCast hN₀.le]
    change (ρ/(N:ℝ))*((k*ρ)^48*(N:ℝ)^((1/24:ℝ)*((48:ℕ):ℝ))) = _
    rw [show (1/24:ℝ)*((48:ℕ):ℝ) = 2 by norm_num, Real.rpow_two]
    dsimp only [d]
    field_simp
  have hLK : L ≤ K*r := by rw [hKr]; exact hGrowN
  have hK : 0 < K := (mul_pos_iff_of_pos_right hr).mp (zero_lt_one.trans_le (hL.trans hLK))
  let g := pilotRimTensor χ y p hr K hAnn
  let U := (pairedCarriers p (η*K))ᶜ
  let J := fun ξ : Space3 => (1+‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (g,0)) ξ
  let t := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  have hg : a ≤ flat (g,0) (g,0) :=
    (hFlat y p hy hb hp hTan hr hRadiusN.le hLK hAnn).1.1
  have hf : flat (f,0) (f,0) = 1 := pilotRimNormalize_flat g (ha.trans_le hg)
  have ht : t^2 ≤ a⁻¹ := by
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt (ha.le.trans hg)]
    exact inv_anti₀ ha hg
  obtain ⟨hJ,hJBound⟩ := hExt y p hb hp hr (hRadiusN.le.trans (min_le_left _ _)) hK (hL.trans hLK) hAnn
  change IntegrableOn J U at hJ
  change (∫ ξ in U,J ξ) ≤ (Fintype.card Component : ℝ)*(A/(r*(K*r)^48))^2 at hJBound
  have hJ' : (fun ξ : Space3 => (1+‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (f,0)) ξ) = fun ξ => t^2 * J ξ := by
    funext ξ
    change (1+‖ξ‖/K)^2 * ScalarModel.sq (fourierSlice (pilotRimNormalize g,0)) ξ = t^2 * J ξ
    rw [rimGridEnergy_normalizedDensity]
    dsimp only [t,J]
    ring
  have hComparison := rimGridEnergy_compare hη.le (min_le_left _ _) hK f hp hf
  dsimp only at hComparison
  rw [hJ'] at hComparison
  refine ⟨hf,(rimGridEnergy_parseval (f,0) K).1,(hComparison (hJ.const_mul _)).trans ?_⟩
  rw [integral_const_mul]
  have hWeighted : t^2 * (∫ ξ in U,J ξ) ≤ ε/2 := calc
    _ ≤ a⁻¹ * ((Fintype.card Component : ℝ)*(A/(r*(K*r)^48))^2) :=
      mul_le_mul ht hJBound (integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (inv_nonneg.mpr ha.le)
    _ ≤ ε/2 := by rw [hScale, ← mul_assoc]; exact hTailN.le
  change 3*η + t^2 * (∫ ξ in U,J ξ) ≤ ε
  linarith [min_le_right (1:ℝ) (ε/6)]

theorem pilotRimGridEnergy_physical (χ : ContDiffBump (0 : Space3))
    {lo hi k ρ : ℝ} (hlo : 0 < lo) (hk : 0 < k) (hρ : 0 < ρ) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let K := k*(N:ℝ)^(25/24 : ℝ)
      let r := ρ/(N:ℝ)
      ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      |(∑ j : Axis, flat (sliceD j (f,0)) (sliceD j (f,0)))/K^2 - 1| ≤ ε := by
  intro ε hε
  filter_upwards [pilotRimGridEnergy χ (hi := hi) hlo hk hρ ε hε] with N hN
  intro K r y p hy hb hp hTan hr hAnn f
  have h := (hN y p hy hb hp hTan hr hAnn).2.2
  rw [(rimGridEnergy_parseval (f,0) K).2] at h
  exact h

end QG.Scalar.Measurements.Stations

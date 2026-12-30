import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingMarker
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingRates
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut

/-! Rapid original number graphs for the normalized, total-momentum masked
filling and marker, on the physical dyad aperture. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalMaskedFillingInterior

open BandFockProduct (InRegion join)
open BodyPlacement (Supported markerBand nearestScale)
open PhysicalFillingGeometry (Bands scale markerWindow_subset)
open PhysicalLocalizedFillingPrice (FillingShell momentumBudget windowWidth)
open PhysicalFillingExterior (exteriorShell)
open PhysicalFillingCentreCut (cut cut_supported)
open PhysicalMaskedFillingProduct (join_norm join_exterior join_energy_support)
open PhysicalMaskedFillingCutGraph (length_pos cut_exterior graph_of_test)
open PhysicalMaskedFillingMarker (marker_energy eventually_marker_test)
open PhysicalMaskedFillingRates (eventually_pure_test eventually_mask_tail)
open PhysicalCopyTrueMarker (referenceScale referenceRadius)
open FlatMarkerPhysical (coefficient coefficient_support)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private markerBand_measurable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior
open QG.Scalar.Laboratory (oneDateMarkerRadius_strict_eventually)

variable {c : Constants} (x : Realized c) {radius : Radius} (p : Body.Calibration radius)

def markerRegion (m : ℝ) : Set Space3 :=
  (frequency c) ⁻¹' markerBand (nearestScale m)

theorem markerRegion_measurable (m : ℝ) : MeasurableSet (markerRegion (c := c) m) :=
  (markerBand_measurable _).preimage (by unfold frequency; fun_prop)

set_option maxHeartbeats 1600000 in
/-- Uniform over the physical mass level, all coherent unit coefficients,
and all common restorations at the actual setting. The normalization of
the retained cut is supplied as one uniform inverse norm bound. -/
theorem eventually_masked_number_graph {τ rate count exteriorRadius M β B N : ℝ}
    {bound : ℕ → ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hCount : 0 ≤ count) (hExt : 0 < exteriorRadius)
    (hM : 0 < M) (hAperture : exteriorRadius*M < β)
    (hB : 0 ≤ B) (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ W : FillingShell x p m τ rate count exteriorRadius bound,
      ∀ q : ℕ, ∀ hBands : Bands q, scale q = nearestScale m →
      ∀ T : x.H.E, ‖T‖ = 1 →
        x.F.wave 3 T =ᵐ[volume] coefficient c hBands.pos τ →
        (∀ n, n ≠ 3 → x.F.wave n T =ᵐ[volume] 0) →
      ∀ (u : W.coefficients), ‖u‖ ≤ 1 →
      ∀ (hf : InRegion x (markerRegion (c := c) m)ᶜ (W.install u))
        (ht : InRegion x (markerRegion (c := c) m) T),
      ∀ z : ℂ, ‖z‖ ≤ B →
      ∀ s : IdleLaw.Setting, threshold s ≤ m → m ≤ M * r s.1 →
      ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
      let v := restore x 0 X (z • cut x (momentumBudget q τ)
        (join (markerRegion_measurable m) hf ht))
      ∃ f : ∀ n, Spins n → Shell n → ℂ,
        (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (f n σ)) ∧
        (∑' n, ∫⁻ y in exteriorShell n (β*r s.1),
          ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖f n σ y‖^2)) ≤
          ENNReal.ofReal (((r s.1)^(-N))^2) := by
  let d := β/M
  have hd : exteriorRadius < d := (lt_div_iff₀ hM).mpr hAperture
  let ρ := (d-exteriorRadius)/4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let R₀ := exteriorRadius+ρ
  let R₁ := exteriorRadius+2*ρ
  have hR₀ : exteriorRadius < R₀ := by dsimp [R₀]; linarith
  have hR₀' : 0 < R₀ := hExt.trans hR₀
  have hR₁ : R₁ < d := by dsimp [R₁,ρ]; linarith
  have hβ : 0 < β := (mul_pos hExt hM).trans hAperture
  obtain ⟨K, hK⟩ := exists_nat_ge (2*N+2*(l:ℝ)+1)
  obtain ⟨j,hTail⟩ := eventually_mask_tail hτ (hτ'.trans (by norm_num)) hρ K
  let C₀ := (∫ z, ‖PhysicalFillingCentreCut.kernel z‖) * (2*count^2) + 1
  let C₁ := (count+1)^l * B * C₀
  have hKernel : 0 ≤ ∫ z, ‖PhysicalFillingCentreCut.kernel z‖ := integral_nonneg fun _ => norm_nonneg _
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [eventually_pure_test x p hExt hR₀ (K+4),
    eventually_marker_test x hτ hτ' hR₀' (K+4), hTail,
    eventual_reference (oneDateMarkerRadius_strict_eventually hτ'),
    common_displacement_small (d-exteriorRadius) (sub_pos.mpr hd),
    eventually_ge_atTop (max 1 C₁)] with m hPure hMarker hFourier hRef hShift hm
  intro W q hBands hq T hUnit hT hTzero u hu hf ht z hz s hThreshold hMass X hX
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hC₁ : C₁ ≤ m := (le_max_right _ _).trans hm
  have hOrbit := hFourier q hBands.pos hq
  let σ := momentumBudget q τ
  let v := join (markerRegion_measurable m) hf ht
  have hV : ‖v‖ = ‖u‖ := by
    change ‖join (markerRegion_measurable m) hf ht‖ = _
    rw [join_norm, W.install.norm_map, hUnit, mul_one]
  obtain ⟨_, _, hGuard⟩ := hRef q hq
  have hEnergyT := marker_energy x hBands hτ' hT hTzero hGuard.le
  have hEnergyF : Supported x (W.install u)
      (fun n k _ => n = W.degree ∧ Body.energy c k ≤ PhysicalLargeFilling.target p m + windowWidth m τ) :=
    fun n => (W.support u n).mono fun _ hk i hi =>
      ⟨(hk i hi).1, by linarith [lt_of_abs_lt (hk i hi).2.2.1]⟩
  have hEnergy := join_energy_support (markerRegion_measurable m) hf ht hEnergyF hEnergyT
  have hCutSupport : Supported x (cut x σ v) (fun n k _ => n = W.degree+3 ∧
      Body.energy c k ≤ (PhysicalLargeFilling.target p m + windowWidth m τ) +
        3 * (scale q)^(-2/5:ℝ)) :=
    fun n => (cut_supported x hOrbit.1 hEnergy n).mono fun _ hk i hi => (hk i hi).1
  have hWeight₀ : ((W.degree:ℝ)+3)^2 ≤ count^2*m^4 := by
    calc
      _ ≤ (count*m^2)^2 := pow_le_pow_left₀ (by positivity) W.count_with_marker _
      _ = _ := by ring
  let ε := (2*count^2) * m^(-(K:ℝ))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hTest₀ : ‖test x (length_pos x) (R₀*m) (W.degree+3) v‖ ≤ ε * ‖v‖ := calc
    _ ≤ ((W.degree:ℝ)+3)^2 *
        (‖test x (length_pos x) (R₀*m) W.degree (W.install u)‖ * ‖T‖ +
          ‖W.install u‖ * ‖test x (length_pos x) (R₀*m) 3 T‖) :=
      join_exterior (markerRegion_measurable m) hf ht (W.wave_off u) (length_pos x) _
    _ ≤ count^2*m^4 *
        ((m^(-((K+4 : ℕ):ℝ))*‖u‖)*1 + ‖u‖*m^(-((K+4 : ℕ):ℝ))) := by
      rw [hUnit, W.install.norm_map]
      gcongr <;> first | exact hWeight₀ | exact hPure W u | exact hMarker q hBands hq T hT hTzero
    _ = _ := by
      rw [hV]
      dsimp [ε]
      have hPow : m^4 * m^(-((K+4 : ℕ):ℝ)) = m^(-(K:ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hm₀]
        congr 1
        push_cast
        ring
      have hNorm : ‖(u : x.H.E)‖ = ‖u‖ := rfl
      simp only [hNorm]
      calc
        _ = (2*count^2) * (m^4 * m^(-((K+4 : ℕ):ℝ))) * ‖u‖ := by ring
        _ = _ := by rw [hPow]
  have hTest₁ : ‖test x (length_pos x) (R₁*m) (W.degree+3) (cut x σ v)‖ ≤
      C₀ * m^(-(K:ℝ)) := by
    have hRadius : R₀*m+m*ρ ≤ R₁*m := by dsimp [R₀,R₁]; linarith
    have hRead := cut_exterior x hEnergy hm₀ hOrbit.1 hρ hε hRadius hTest₀ j
    refine hRead.trans ?_
    rw [hV]
    calc
      _ ≤ ((∫ z, ‖PhysicalFillingCentreCut.kernel z‖) * ε + m^(-(K:ℝ))) * 1 := by
        gcongr
        exact hOrbit.2
      _ = _ := by dsimp [C₀, ε]; ring
  have hRadius : R₁*m+‖X‖ ≤ β*r s.1 := calc
    _ ≤ R₁*m+(d-exteriorRadius)*m/2 := add_le_add le_rfl (hX.trans (hShift s hThreshold))
    _ = d*m := by dsimp [R₁,ρ]; ring
    _ ≤ d * (M*r s.1) := mul_le_mul_of_nonneg_left hMass (hExt.trans hd).le
    _ = _ := by dsimp [d]; field_simp [hM.ne']
  have hWeight : (1+((W.degree+3:ℕ):ℝ))^l ≤ (count+1)^l * m^(2*l) := by
    rw [pow_mul, ← mul_pow]
    have hSq : 1 ≤ m^2 := one_le_pow₀ hm₁
    have hDegree := W.count_with_marker
    push_cast
    apply pow_le_pow_left₀ (by positivity) _ l
    linarith
  have hR : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR₀' : 0 < r s.1 := zero_lt_one.trans_le hR
  have hPay : (1+((W.degree+3:ℕ):ℝ))^l * ‖z‖ *
      ‖test x (length_pos x) (R₁*m) (W.degree+3) (cut x σ v)‖ ≤ (r s.1)^(-N) := calc
    _ ≤ ((count+1)^l * m^(2*l)) * B * (C₀*m^(-(K:ℝ))) := by gcongr
    _ = C₁ * m^(2*l-(K:ℝ):ℝ) := by
      have hPow : m^(2*l:ℕ) * m^(-(K:ℝ)) = m^(2*l-(K:ℝ):ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hm₀]
        congr 1
        push_cast
        ring
      dsimp [C₁]
      calc
        _ = ((count+1)^l * B * C₀) * (m^(2*l:ℕ) * m^(-(K:ℝ))) := by ring
        _ = _ := by rw [hPow]
    _ ≤ m * m^(2*l-(K:ℝ):ℝ) := mul_le_mul_of_nonneg_right hC₁ (by positivity)
    _ ≤ m^(-2*N:ℝ) := by
      nth_rw 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm₀]
      exact Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith)
    _ ≤ (r s.1)^(-N) := by
      have hTh : r s.1^(9/10:ℝ) ≤ m := hThreshold
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR₀' _) hTh
        (by linarith : -2*N ≤ 0)).trans ?_
      rw [← Real.rpow_mul hR₀'.le]
      exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  exact graph_of_test x hCutSupport l z X hRadius hPay

end QG.Scalar.Microscopic.PhysicalMaskedFillingInterior

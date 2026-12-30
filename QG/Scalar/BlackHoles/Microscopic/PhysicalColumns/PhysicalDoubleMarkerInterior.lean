import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerRoom
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateExteriorPair

/-! The same Cartesian exterior and number graph for the normalized six-marker wave. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (restore positionWave)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

open PhysicalFillingLevelReads (Input)
open PhysicalFillingGeometry (scale)
open PhysicalSecondaryMarker (Triple)
open QG.Canonical.BodyPlacement (nearestScale)
open PhysicalFillingCentreCut (cut kernel)
open PhysicalLocalizedFillingPrice (momentumBudget)
open PhysicalFillingExterior (exteriorShell)
open PhysicalMaskedFillingCutGraph (length_pos cut_exterior graph_of_test)
open PhysicalMaskedFillingMarker (eventually_marker_test)
open PhysicalMaskedFillingRates (eventually_pure_test eventually_mask_tail)
open PhysicalFillingWindowTransfer (wave_off_of_supported)
open PhysicalMaskedFillingProduct (join_marked_wave)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private primary_measurable_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerMount
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

variable {c : Constants} {x : Realized c} {b : BH.Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- The two marker symmetrizations use the same degree-independent
input exterior norms as the existing one-marker product estimate. -/
theorem marked_test (A : Input x p m τ rate count ext bound) (R : Room A)
    (S : Triple x (nearestScale m) τ) (hUnit : ‖A.marker‖ = 1)
    (hm : 1 ≤ m) {D R₀ : ℝ} (hD : 1 ≤ D) (hCount : count ≤ D)
    (K : ℕ) (u : A.shell.coefficients)
    (hFill : ‖test x (length_pos x) R₀ A.shell.degree (A.shell.install u)‖ ≤
      m ^ (-((K+8 : ℕ):ℝ)) * ‖u‖)
    (hPrimary : ‖test x (length_pos x) R₀ 3 A.marker‖ ≤ m ^ (-((K+8 : ℕ):ℝ)))
    (hSecondary : ‖test x (length_pos x) R₀ 3 S.vector‖ ≤ m ^ (-((K+8 : ℕ):ℝ))) :
    ‖test x (length_pos x) R₀ (A.shell.degree+3+3) (marked A R S u)‖ ≤
      (3*D*(D+6)^4) * m ^ (-(K:ℝ)) * ‖marked A R S u‖ := by
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hN : (A.shell.degree : ℝ) ≤ D*m^2 := by
    have hC := A.shell.count_with_marker
    have h := mul_le_mul_of_nonneg_right hCount (sq_nonneg m)
    linarith
  have hPow (j : ℕ) : m ^ (-(j:ℝ)) ≤ D/m^j := by
    rw [Real.rpow_neg hm₀.le, Real.rpow_natCast, ← one_div]
    exact div_le_div_of_nonneg_right hD (by positivity)
  have hF : ‖test x (length_pos x) R₀ A.shell.degree (A.shell.install u)‖ ≤
      D/m^(K+8) * ‖A.shell.install u‖ := by
    rw [A.shell.install.norm_map]
    exact hFill.trans (mul_le_mul_of_nonneg_right (hPow _) (norm_nonneg _))
  have hResOff : ∀ n, n ≠ A.shell.degree+3 → x.F.wave n (residual A S u) =ᵐ[volume] 0 :=
    wave_off_of_supported x (residual_energy A S u) (fun _ _ _ h => h.1)
  have hS := join_marked_wave secondary_measurable (fill_outside A u) (secondary_inside S)
    (A.shell.wave_off u)
  have hP := join_marked_wave (primary_measurable_pos A) (residual_outside A R S u)
    (primary_inside A R) hResOff
  have hResNorm : ‖residual A S u‖ = ‖A.shell.install u‖ := by
    rw [residual_norm, A.shell.install.norm_map]
  have hRead := QG.Scalar.Binding.PrivateExteriorPair.exterior x (length_pos x) R₀
    hm hD hN K (A.shell.install u) S.vector (residual A S u) A.marker (marked A R S u)
    S.norm_eq hUnit hF (hSecondary.trans (hPow _)) (hPrimary.trans (hPow _)) hResNorm
    (Or.inr ⟨rfl, hS⟩) (EventuallyEq.rfl : x.F.wave 3 S.vector =ᵐ[volume] x.F.wave 3 S.vector)
    (EventuallyEq.rfl : x.F.wave 3 A.marker =ᵐ[volume] x.F.wave 3 A.marker) hP
  rw [marked_norm A R S hUnit, Real.rpow_neg hm₀.le, Real.rpow_natCast, ← div_eq_mul_inv]
  rw [A.shell.install.norm_map] at hRead
  exact hRead

set_option maxHeartbeats 1500000 in
/-- At the original mass and clock aperture, the restored normalized
even filling has the full weighted number-graph tail at every fixed order. -/
theorem eventually_double_number_graph {M β N : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hCount : 0 ≤ count) (hExt : 0 < ext) (hM : 0 < M) (hAperture : ext*M < β)
    (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ A : Input x p m τ rate count ext bound, ∀ R : Room A,
      ∀ S : Triple x (nearestScale m) τ, ‖A.marker‖ = 1 →
      ∀ u : A.shell.coefficients, ‖u‖ ≤ 1 →
      ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, QG.ScalarModel.BH.IdleLaw.threshold s ≤ m → m ≤ M * r s.1 →
      ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
      let v := restore x 0 X (column A R S u)
      ∃ f : ∀ n, Spins n → Shell n → ℂ,
        (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (f n σ)) ∧
        (∑' n, ∫⁻ y in exteriorShell n (β*r s.1),
          ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖f n σ y‖^2)) ≤
          ENNReal.ofReal (((r s.1)^(-N))^2) := by
  let d := β/M
  have hd : ext < d := (lt_div_iff₀ hM).mpr hAperture
  let ρ := (d-ext)/4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let R₀ := ext+ρ
  let R₁ := ext+2*ρ
  have hR₀ : ext < R₀ := by dsimp [R₀]; linarith
  have hR₀' : 0 < R₀ := hExt.trans hR₀
  let D := max 1 count
  have hD : 1 ≤ D := le_max_left _ _
  have hDC : count ≤ D := le_max_right _ _
  let Cpre := 3*D*(D+6)^4
  have hPreNonneg : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (2*N+2*(l:ℝ)+1)
  obtain ⟨j, hTail⟩ := eventually_mask_tail hτ (hτ'.trans (by norm_num)) hρ K
  let C₀ := (∫ z, ‖kernel z‖) * Cpre + 1
  let C₁ := (count+4)^l * 8 * C₀
  have hKernel : 0 ≤ ∫ z, ‖kernel z‖ := integral_nonneg fun _ => norm_nonneg _
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [eventually_pure_test x p hExt hR₀ (τ := τ) (rate := rate) (count := count)
      (bound := bound) (K+8),
    eventually_marker_test x hτ hτ' hR₀' (K+8),
    PhysicalSecondaryMarker.eventually_physical_test x hτ hτ' hR₀' (K+8), hTail,
    common_displacement_small (d-ext) (sub_pos.mpr hd),
    eventually_ge_atTop (max 1 C₁)] with m hPure hPrimary hSecondary hFourier hShift hm
  intro A R S hUnit u hu s hThreshold hMass X hX
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hC₁ : C₁ ≤ m := (le_max_right _ _).trans hm
  have hOrbit := hFourier A.q A.bands.pos A.scale_eq
  let v := marked A R S u
  have hV : ‖v‖ = ‖u‖ := marked_norm A R S hUnit u
  have hTest₀ := marked_test A R S hUnit hm₁ hD hDC K u (hPure A.shell u)
    (hPrimary A.q A.bands A.scale_eq A.marker A.marker_wave A.marker_off) (hSecondary S)
  let ε := Cpre * m^(-(K:ℝ))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hRadiusCut : R₀*m + m*ρ ≤ R₁*m := le_of_eq (by dsimp [R₀,R₁]; ring)
  have hRead := cut_exterior x (marked_energy A R S u) hm₀ hOrbit.1 hρ hε hRadiusCut hTest₀ j
  have hTest₁ : ‖test x (length_pos x) (R₁*m) (A.shell.degree+3+3)
      (cut x (momentumBudget A.q τ) v)‖ ≤ C₀ * m^(-(K:ℝ)) := by
    refine hRead.trans ?_
    rw [hV]
    calc
      _ ≤ ((∫ z, ‖kernel z‖) * ε + m^(-(K:ℝ))) * 1 := by
        gcongr
        exact hOrbit.2
      _ = _ := by dsimp [C₀, ε]; ring
  have hRadius : R₁*m+‖X‖ ≤ β*r s.1 := calc
    _ ≤ R₁*m+(d-ext)*m/2 := add_le_add le_rfl (hX.trans (hShift s hThreshold))
    _ = d*m := by dsimp [R₁,ρ]; ring
    _ ≤ d * (M*r s.1) := mul_le_mul_of_nonneg_left hMass (hExt.trans hd).le
    _ = _ := by dsimp [d]; field_simp [hM.ne']
  have hWeight : (1+((A.shell.degree+3+3:ℕ):ℝ))^l ≤ (count+4)^l * m^(2*l) := by
    rw [pow_mul, ← mul_pow]
    have hSq : 1 ≤ m^2 := one_le_pow₀ hm₁
    have hDegree := A.shell.count_with_marker
    push_cast
    apply pow_le_pow_left₀ (by positivity) _ l
    linarith
  have hR : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR₀' : 0 < r s.1 := zero_lt_one.trans_le hR
  have hPay : (1+((A.shell.degree+3+3:ℕ):ℝ))^l * ‖(8:ℂ)‖ *
      ‖test x (length_pos x) (R₁*m) (A.shell.degree+3+3)
        (cut x (momentumBudget A.q τ) v)‖ ≤ (r s.1)^(-N) := calc
    _ ≤ ((count+4)^l * m^(2*l)) * 8 * (C₀*m^(-(K:ℝ))) := by
      have hn : ‖(8:ℂ)‖ = (8:ℝ) := by norm_num
      rw [hn]
      gcongr
    _ = C₁ * m^(2*l-(K:ℝ):ℝ) := by
      have hPow : m^(2*l:ℕ) * m^(-(K:ℝ)) = m^(2*l-(K:ℝ):ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hm₀]
        congr 1
        push_cast
        ring
      dsimp [C₁]
      calc
        _ = ((count+4)^l * 8 * C₀) * (m^(2*l:ℕ) * m^(-(K:ℝ))) := by ring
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
  exact graph_of_test x (cut_energy A R S u) l 8 X hRadius hPay

end QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

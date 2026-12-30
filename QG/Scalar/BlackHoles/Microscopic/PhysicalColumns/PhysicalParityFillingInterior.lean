import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingLevel

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (restore positionWave threshold)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledParityFilling

open PhysicalFillingLevelReads (Input)
open PhysicalFillingGeometry (scale)
open PhysicalSecondaryMarker (Triple)
open QG.Canonical.BodyPlacement (InteriorGraph nearestScale)
open PhysicalDoubleMarkerMount (Room column columnIso columnIso_apply marked marked_energy
  marked_norm marked_test cut_energy)
open QG.Scalar.Records (ket_inner)
open private norm_sum_sq from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled
open PhysicalFillingCentreCut (cut kernel)
open PhysicalLocalizedFillingPrice (momentumBudget)
open PhysicalFillingExterior (exteriorShell)
open PhysicalMaskedFillingCutGraph (length_pos cut_exterior graph_of_test)
open PhysicalMaskedFillingMarker (eventually_marker_test)
open PhysicalMaskedFillingRates (eventually_pure_test eventually_mask_tail)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

variable {c : Constants} {x : Realized c} {b : BH.Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- At the aperture proportional to the actual body mass, the restored
six-marker filling has the weighted number-graph tail at every fixed order. -/
theorem eventually_double_mass_number_graph {d N : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hCount : 0 ≤ count) (hExt : 0 < ext) (hd : ext < d)
    (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ A : Input x p m τ rate count ext bound, ∀ R : Room A,
      ∀ S : Triple x (nearestScale m) τ, ‖A.marker‖ = 1 →
      ∀ u : A.shell.coefficients, ‖u‖ ≤ 1 →
      ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, threshold s ≤ m →
      ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
      let v := restore x 0 X (column A R S u)
      ∃ f : ∀ n, Spins n → Shell n → ℂ,
        (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (f n σ)) ∧
        (∑' n, ∫⁻ y in exteriorShell n (d*m),
          ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖f n σ y‖^2)) ≤
          ENNReal.ofReal (((r s.1)^(-N))^2) := by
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
  intro A R S hUnit u hu s hThreshold X hX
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
  have hRadius : R₁*m+‖X‖ ≤ d*m := calc
    _ ≤ R₁*m+(d-ext)*m/2 := add_le_add le_rfl (hX.trans (hShift s hThreshold))
    _ = d*m := by dsimp [R₁,ρ]; ring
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

/-- Both branches use the same actual mass aperture and exactly the original
coherent digit ball after translation. -/
theorem eventually_mounted_number_graph {ρ N : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hCount : 0 ≤ count) (hExt : 0 < ext) (hInside : ext < ρ) (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop,
      ∀ {d : ℕ} (V : MountedLevel (x := x) p m τ rate count ext bound d)
        (s : QG.ScalarModel.BH.IdleLaw.Setting), threshold s ≤ m →
      InteriorGraph x V.vector (ρ*m) ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  have hOne := PhysicalHighBodyMaskedMass.eventually_masked_mass_number_graph x p (rate := rate)
    (bound := bound) hτ hτ' hCount hExt hInside (B := 8) (by norm_num) hN l
  have hTwo := eventually_double_mass_number_graph (x := x) (p := p) (rate := rate) (bound := bound)
    hτ hτ' hCount hExt hInside hN l
  filter_upwards [hOne, hTwo] with m hOne hTwo
  intro d V s ht X hX a ha
  by_cases he : V.even = true
  · have hOrth : Orthonormal ℂ (fun j : Fin d => V.compressed.coefficients (ket j)) := by
      rw [orthonormal_iff_ite]
      intro j k
      rw [V.compressed.coefficients.inner_map_map, ket_inner]
      by_cases h : j = k <;> simp [h]
    let u := ∑ j, a j • V.compressed.coefficients (ket j)
    have hu : ‖u‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      simpa only [u, norm_sum_sq hOrth, one_pow] using ha
    have hSum : (∑ j, a j • V.vector j) = column V.compressed.input V.room V.secondary u := by
      simp only [V.even_column he, u, ← columnIso_apply, map_sum, map_smul]
    simpa only [hSum, exteriorShell] using
      hTwo V.compressed.input V.room V.secondary V.compressed.marker_norm u hu s ht X hX
  · let A := Classical.choice V.compressed.interiorInput
    obtain ⟨u, hu, hf, hSum⟩ := A.synthesis a ha
    simpa only [V.odd_column (Bool.eq_false_of_not_eq_true he), hSum, exteriorShell] using
      hOne A.shell A.q A.bands A.scale_eq A.marker A.marker_norm A.marker_wave A.marker_off
        u hu hf A.marker_in (8 : ℂ) (by norm_num : ‖(8 : ℂ)‖ ≤ 8) s ht X hX

end QG.Scalar.Microscopic.PhysicalInstalledParityFilling

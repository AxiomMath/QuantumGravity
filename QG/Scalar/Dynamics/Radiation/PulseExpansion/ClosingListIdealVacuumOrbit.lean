import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourStone
import QG.Scalar.Fields.Operators.PlateauFit
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit

/-! The signed, forced first variation on one bounded colour orbit. -/

noncomputable section

open MeasureTheory NormedSpace Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private idealColour_continuous from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourStone
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {A : Op H} {U : ℝ → Unitary H H} {κ : ℝ}

/-- The signed primitive for the forcing on the vacuum column. -/
def idealVacuumOrbit (U : ℝ → Unitary H H) (κ : ℝ) (f : H.E) (s : ℝ) : H.E :=
  ((κ : ℂ) * Complex.I) • ∫ τ in (0 : ℝ)..s, U τ f

private theorem idealVacuumOrbit_spectral (hA : IsSelfAdjoint A)
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v) :
    ∃ K : Spectrum H, K.operator = everywhere A ∧ ∀ s v, U s v = K.bounded (wave (κ*s)) v := by
  obtain ⟨K, hK, hWave⟩ := boundedSelfAdjointSpectrum A hA
  exact ⟨K, hK, fun s v => (hU s v).trans (hWave (κ*s) v).symm⟩

private theorem idealVacuumOrbit_continuous (hA : IsSelfAdjoint A)
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    (f : H.E) : Continuous (fun s => U s f) := by
  obtain ⟨K, _, hWave⟩ := idealVacuumOrbit_spectral hA hU
  exact idealColour_continuous (K := K) hWave f

theorem idealVacuumOrbit_zero (U : ℝ → Unitary H H) (κ : ℝ) (f : H.E) :
    idealVacuumOrbit U κ f 0 = 0 := by simp [idealVacuumOrbit]

/-- The signed forcing is in the same normalization as the group generator. -/
theorem idealVacuumOrbit_derivative (hA : IsSelfAdjoint A)
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    (f : H.E) (s : ℝ) :
    HasDerivAt (idealVacuumOrbit U κ f)
      (((κ : ℂ) * Complex.I) • (A (idealVacuumOrbit U κ f s) + f)) s := by
  by_cases hκ : κ = 0
  · subst κ
    have hZero : idealVacuumOrbit U 0 f = fun _ => 0 := by
      funext r
      simp [idealVacuumOrbit]
    rw [hZero]
    simpa only [Complex.ofReal_zero, zero_mul, zero_smul] using (hasDerivAt_const s (0 : H.E))
  obtain ⟨K, hK, hWave⟩ := idealVacuumOrbit_spectral hA hU
  have hBase : Graph K.operator f (A f) := by rw [hK, everywhereGraph]
  let q : ℂ := (κ : ℂ) * Complex.I
  have hUCont := idealColour_continuous hWave f
  have hOrbit (r : ℝ) : HasDerivAt (fun τ => U τ f) (q • A (U r f)) r := by
    obtain ⟨hComm, hd⟩ := idealColour_orbit hκ hWave hBase r
    rw [hK, everywhereGraph] at hComm
    rw [← hComm, ← Complex.coe_smul, smul_smul] at hd
    exact hd
  have hInt : ∫ τ in (0 : ℝ)..s, q • A (U τ f) = U s f - f := by
    have hDCont : Continuous (fun τ => q • A (U τ f)) :=
      (A.continuous.comp hUCont).const_smul q
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hOrbit r) (hDCont.intervalIntegrable 0 s)
    have hZero : U 0 f = f := by rw [hWave, mul_zero, waveZero, boundedOne]
    simpa only [hZero] using h
  have hForced : A (idealVacuumOrbit U κ f s) + f = U s f := by
    change A (q • ∫ τ in (0 : ℝ)..s, U τ f) + f = U s f
    rw [map_smul, ← A.intervalIntegral_comp_comm (hUCont.intervalIntegrable 0 s),
      ← intervalIntegral.integral_smul, hInt, sub_add_cancel]
  rw [hForced]
  exact (intervalIntegral.integral_hasDerivAt_right (hUCont.intervalIntegrable 0 s)
    hUCont.stronglyMeasurable.stronglyMeasurableAtFilter hUCont.continuousAt).const_smul q

/-- No energy graph is required for this norm bound at any signed time. -/
theorem idealVacuumOrbit_norm (U : ℝ → Unitary H H) (κ : ℝ) (f : H.E) (s : ℝ) :
    ‖idealVacuumOrbit U κ f s‖ ≤ |κ| * ‖f‖ * |s| := by
  rw [idealVacuumOrbit, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ => U τ f)
    (fun τ _ => (U τ).norm_map f |>.le)).trans_eq (by rw [sub_zero])

/-- The integral preserves any one propagated energy graph with the same
order and uniform price on the signed unit interval. -/
theorem idealVacuumOrbit_graph (hA : IsSelfAdjoint A)
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    (S : Sectors H) (h : ℝ) (f : H.E) (m : ℕ) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hFlow : RareReturnOrderedPowerFlow (S.fock h).energy U m C)
    (hf : (S.fock h).energy.graphBound m f D) {s : ℝ} (hs : |s| ≤ 1) :
    (S.fock h).energy.graphBound m (idealVacuumOrbit U κ f s) (|κ| * C * D) := by
  let E := (S.fock h).energy
  obtain ⟨w, hw, hwN⟩ := hf
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine (sharpCutBound E (powerMeas (m : ℝ)) _ _).mpr fun n => ?_
  let T := E.bounded (cut (powerSymbol (m : ℝ)) n)
  have hCont := idealVacuumOrbit_continuous hA hU f
  change ‖T (idealVacuumOrbit U κ f s)‖ ≤ _
  rw [idealVacuumOrbit, map_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, ← T.intervalIntegral_comp_comm (hCont.intervalIntegrable 0 s),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hAt (r : ℝ) (hr : r ∈ uIoc 0 s) : ‖T (U r f)‖ ≤ C*D :=
    ((sharpCutBound E (powerMeas (m : ℝ)) _ _).mp
        (hFlow r (ordered_signed_interval hs (uIoc_subset_uIcc hr)) hw) n).trans
      (mul_le_mul_of_nonneg_left hwN hC₀)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hAt
  rw [sub_zero] at hBound
  exact hBound.trans (mul_le_of_le_one_right (mul_nonneg hC₀ hD) hs)

theorem idealVacuumOrbit_orthogonal (hA : IsSelfAdjoint A)
    (hU : ∀ s v, U s v = exp ((((κ*s : ℝ) : ℂ) * Complex.I) • A) v)
    {Ω f : H.E} (hΩ : ∀ s, U s Ω = Ω) (hf : ⟪Ω, f⟫_ℂ = 0) (s : ℝ) :
    ⟪Ω, idealVacuumOrbit U κ f s⟫_ℂ = 0 := by
  have hPair (r : ℝ) : ⟪Ω, U r f⟫_ℂ = 0 := by
    rw [← hΩ r, (U r).inner_map_map, hf]
  have hCont := idealVacuumOrbit_continuous hA hU f
  rw [idealVacuumOrbit, inner_smul_right]
  change ((κ : ℂ) * Complex.I) * (innerSL ℂ Ω) (∫ τ in (0 : ℝ)..s, U τ f) = 0
  rw [← (innerSL ℂ Ω).intervalIntegral_comp_comm (hCont.intervalIntegrable 0 s)]
  simp only [innerSL_apply_apply, hPair, intervalIntegral.integral_zero, mul_zero]

end QG.Scalar.Dynamics.Radiation

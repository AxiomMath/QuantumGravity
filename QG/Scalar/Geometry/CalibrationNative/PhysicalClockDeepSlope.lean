import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
import QG.Scalar.Integration.Operations.DyadicSquareGates

/-! The installed fitted energy is free along rays below the probes and
mesh, with the derivative of the dyadic partition kept explicitly. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields
open QG.Scalar.Integration (dyadicGate dyadicGate_deriv_sq_sum_le)
open private dyadicGate_deriv_sq_zero from QG.Scalar.Integration.Operations.DyadicSquareGates
open private native_affine energyNorm_hasDerivAt_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private normAmp_weighted_le weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open QG.Scalar.Geometry.NativePlaneLocality (amplitude_native)

/-- On a native ray below the probes and mesh, the integrated correction
is constant. In the free part the native scale cancels if the ray lies
inside the unit plateau of the taper. -/
theorem native_signed_deep_slope_eq {s : Schedule} {j : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) {y u : Amp}
    (hyA : Amplitude (toAmp units y)) (huA : Amplitude (toAmp units u))
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (b : Fits) (B : Amp → ℝ) {ρ : ℝ}
    (hLow : ∀ k : Space3, ρ < ‖k‖ → native R j u k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ ρ → S.probe i k = 0)
    (hMesh : ∀ i : Fin (nativeRadialMeshWindows s j).count,
      ρ ≤ radialMeshRadius ((nativeRadialMeshWindows s j).left i))
    (hTaper : ρ ≤ s.band j / 2)
    (hSigned : (fun τ : ℝ => b.energy j (native R j (y + τ • u))) =ᶠ[𝓝 0]
      fun τ => regularNativeEnergySymbol S.probe (regularEnergyNativeFree S) B S.project
        (native R j (y + τ • u))) :
    HasDerivAt (fun τ : ℝ => (r j / R) * b.energy j (native R j (y + τ • u)))
      (2 * (pairAmp y u).re) 0 := by
  let z := native R j y
  let C := ∫ x : Space3, (regularEnergyProbePower S.probe (DS.translate x z)) ^ 2 *
    B (S.project (DS.translate x z))
  refine ((native_tapered_free_slope_eq S hR hyA huA
    (fun k hk => hLow k (hTaper.trans_lt hk))).add_const ((r j / R) * C)).congr_of_eventuallyEq ?_
  filter_upwards [hSigned] with τ hτ
  rw [hτ, native_affine,
    regularNativeEnergySymbol_low_ray S hInstalled _ B (amplitude_native hR j hyA)
      (amplitude_native hR j huA) hLow hProbe hMesh]
  simp only [C, z, mul_add]

private theorem normAmp_toEnergy_low {v : Amp} (hv : Amplitude v)
    {ρ : ℝ} (hLow : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) :
    Amplitude (toEnergy units v) ∧
    normAmp (toEnergy units v) ≤ Real.sqrt (units.hbar * ρ) * normAmp v := by
  let w (k : Space3) := Real.sqrt (units.hbar * min ‖k‖ ρ)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hBound (k : Space3) : |w k| ≤ Real.sqrt (units.hbar * ρ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right _ _) units.quantum.le)
  have hEq : toEnergy units v = weightedAmp v w := by
    funext k
    by_cases hk : ρ ≤ ‖k‖
    · simp [toEnergy, weightedAmp, hLow k hk]
    · simp [toEnergy, weightedAmp, w, min_eq_left (le_of_not_ge hk)]
  rw [hEq]
  exact ⟨weighted_amp_of_bound hv hw (Real.sqrt_nonneg _) hBound,
    normAmp_weighted_le hv hw (Real.sqrt_nonneg _) hBound⟩

/-- The retained native slope residuals and the value accuracy give
the full scalar-and-tensor fitted slope. The installed dyadic gate pays
the switch derivative at inverse total energy. -/
theorem fittedSchedule_low_slope_le_of_retained :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule), s.χ = dyadicGate s.floor →
      ∀ (b : Fits) {R : ℝ}, 0 < R → ∀ {y v : Amp},
      Amplitude y → Annular v → 2 * r s.floor < R * e₀ y → ∀ {ρ : ℝ},
      (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
      ∀ {M : ℝ} (g : ℕ → ℝ),
      (∀ j, R * e₀ y ∈ tsupport (s.χ j) →
        HasDerivAt (fun τ : ℝ =>
          (r j / R) * b.energy j (native R j (y + τ • toEnergy units v))) (g j) 0 ∧
          |g j - 2 * (pairAmp y (toEnergy units v)).re| ≤ M * Real.sqrt (units.hbar * ρ) * normAmp v ∧
          |(r j / R) * b.energy j (native R j y) - e₀ y| ≤ e₀ y) →
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => fitted s b R (y + τ • toEnergy units v)) d 0 ∧
        |d| ≤ (M + 2 * (1 + C) * normAmp y) * Real.sqrt (units.hbar * ρ) * normAmp v := by
  obtain ⟨C,hC,hGate⟩ := dyadicGate_deriv_sq_sum_le
  refine ⟨C,hC,?_⟩
  intro s hχ b R hR y v hy hv hHigh ρ hLow M g hRows
  let u := toEnergy units v
  let d₀ := 2 * (pairAmp y u).re
  let m (τ : ℝ) := e₀ (y + τ • u)
  let e := R * e₀ y
  let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
  let η := M * Real.sqrt (units.hbar * ρ) * normAmp v
  have hem : 0 < e := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans_lt hHigh
  obtain ⟨hu,hU⟩ := normAmp_toEnergy_low hv.1 hLow
  have hm : HasDerivAt m d₀ 0 := energyNorm_hasDerivAt_affine hy hu
  obtain ⟨N,D,hD,hCost⟩ := fittedSchedule_sub_common_le_of_nativeResiduals s b R y u
    hy hu hHigh m hm g (η := η) (fun j hj => ⟨(hRows j hj).1, (hRows j hj).2.1⟩)
  have hm0 : m 0 = e₀ y := by simp [m]
  have hw0 (j : ℕ) (hj : s.χ j e = 0) : deriv (w j) e = 0 := by
    change deriv (fun t => s.χ j t ^ 2) e = 0
    rw [hχ]
    exact dyadicGate_deriv_sq_zero (by rwa [hχ] at hj)
  have hDyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hDyad.eventually (eventually_gt_atTop (2 * e)))
  have hSumm : Summable (fun j => |deriv (w j) e|) := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun j hj => ?_
    have hOff : s.χ j e = 0 := by
      by_contra hn
      have hs := ((s.support j).2.1 (subset_tsupport _ hn)).1
      linarith [hK j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))]
    rw [hw0 j hOff, abs_zero]
  have hWindow : (∑ j ∈ Finset.range N, |deriv (w j) e| *
      |(r j / R) * b.energy j (native R j y) - m 0|) ≤ C / R := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, |deriv (w j) e| * e₀ y := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : s.χ j e = 0
        · simp [hw0 j hj]
        · rw [hm0]
          exact mul_le_mul_of_nonneg_left (hRows j (subset_tsupport _ hj)).2.2 (abs_nonneg _)
      _ ≤ (∑' j, |deriv (w j) e|) * e₀ y := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Summable.sum_le_tsum _ (fun j _ => abs_nonneg _) hSumm)
          (sq_nonneg _)
      _ ≤ (C / e) * e₀ y := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [w, hχ] using hGate s.floor e hem
      _ = C / R := by
        have hye : e₀ y ≠ 0 := fun he => hem.ne' (by simp [e, he])
        dsimp only [e]
        field_simp
  have hCost' : |D| ≤ η + C * |d₀| := by
    change |D| ≤ η + |R * d₀| * (∑ j ∈ Finset.range N, |deriv (w j) e| * _) at hCost
    refine hCost.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hWindow (abs_nonneg (R*d₀))) η).trans_eq ?_)
    rw [abs_mul, abs_of_pos hR]
    congr 1
    field_simp
  have hBound₀ : |d₀| ≤ 2 * normAmp y * (Real.sqrt (units.hbar * ρ) * normAmp v) := by
    calc
      _ ≤ 2 * (normAmp y * normAmp u) := by
        dsimp only [d₀]
        rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hy hu)) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hU
          (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg (pairAmp y y).re))
  have hFit : HasDerivAt (fun τ : ℝ => fitted s b R (y + τ • u)) (D + d₀) 0 := by
    exact (hD.add hm).congr_of_eventuallyEq (.of_forall fun τ => (sub_add_cancel _ _).symm)
  refine ⟨D + d₀, hFit, ?_⟩
  calc
    _ ≤ η + (1 + C) * |d₀| := by
      linarith only [abs_add_le D d₀, hCost']
    _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left hBound₀ (by linarith)) η).trans_eq
      (by dsimp only [η]; ring)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover

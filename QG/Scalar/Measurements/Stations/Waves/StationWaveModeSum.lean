import QG.Scalar.Measurements.Stations.AngularModes.StationAxesTransfer
import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfCoordinates

/-! Finite harmonic truncations converge through the canonical null inverse. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private ampLp_finite_sum from QG.Scalar.Fields.Operators.ShiftPlane

private def modeHalfSq (g : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) *
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((g p.1 - g p.2) / (p.1 - p.2)) ^ 2)

private theorem halfSq_eq_tsum (G : Profile) :
    halfSq G = ∑' j, modeHalfSq (G j) := by
  rw [halfSq, ← ENNReal.tsum_mul_left]
  rfl

private theorem modeHalfSq_zero : modeHalfSq 0 = 0 := by
  simp [modeHalfSq]

private theorem completed_restrict_modes {B : ℝ} {G : Profile} (hG : completed B G)
    (keep : ModeIndex → Prop) :
    completed B (fun j => if keep j then G j else 0) := by
  let restrict (P : Profile) : Profile := fun j => if keep j then P j else 0
  have half_le (P : Profile) : halfSq (restrict P) ≤ halfSq P := by
    simp only [halfSq_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hj : keep j
    · simp only [restrict, ite_eq_left hj, le_refl]
    · simp only [restrict, ite_eq_right hj, modeHalfSq_zero, zero_le]
  refine ⟨?_, (half_le G).trans_lt hG.2.1, ?_⟩
  · intro j
    by_cases hj : keep j
    · simpa only [ite_eq_left hj] using hG.1 j
    · simp only [ite_eq_right hj]
      exact ⟨measurable_const, fun _ _ => rfl⟩
  · intro ε hε
    obtain ⟨P, hP, hApprox⟩ := hG.2.2 ε hε
    obtain ⟨K, hK, hInside, hSupport⟩ := hP.1
    refine ⟨restrict P, ⟨⟨K, hK, hInside, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro j
      by_cases hj : keep j
      · simpa only [restrict, ite_eq_left hj] using hSupport j
      · simp [restrict, hj]
    · intro j n
      by_cases hj : keep j
      · simpa only [restrict, ite_eq_left hj] using hP.2.1 j n
      · rw [show restrict P j = 0 from ite_eq_right hj]
        exact contDiff_const
    · intro n m
      refine (ENNReal.tsum_le_tsum (fun j => ?_)).trans_lt (hP.2.2 n m)
      by_cases hj : keep j
      · simp only [restrict, ite_eq_left hj, le_refl]
      · simp [restrict, hj]
    · have hSub : restrict G - restrict P = restrict (G - P) := by
        funext j
        by_cases hj : keep j <;> simp [restrict, hj]
      change halfSq (restrict G - restrict P) < _
      rw [hSub]
      exact (half_le (G - P)).trans_lt hApprox

/-- The canonical inverse pairing with a fixed label is the sum of its single-mode pairings. -/
theorem stationWaveModeSum {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    {H : Harmonics} (V : Canonical.Null.Inverse H D true C)
    {F : Profile} (hF : completed D.B F) (w : Label) :
    HasSum (fun j : ModeIndex => 2 * (pairAmp (amplitude c.hbar w)
      (V.f (fun m => if m = j then F j else 0))).im)
        (2 * (pairAmp (amplitude c.hbar w) (V.f F)).im) := by
  let U (j : ModeIndex) : Profile := fun m => if m = j then F j else 0
  have hU (j : ModeIndex) : completed D.B (U j) := by
    have hEq : U j = fun m => if m = j then F m else 0 := by
      funext m
      by_cases hm : m = j <;> simp [U, hm]
    rw [hEq]
    exact completed_restrict_modes hF (fun m => m = j)
  let T (s : Finset ModeIndex) : Profile := ∑ j ∈ s, U j
  have hTrunc (s : Finset ModeIndex) (m : ModeIndex) : T s m = if m ∈ s then F m else 0 := by
    simp only [T, Finset.sum_apply, U, Finset.sum_ite_eq]
  have hFinite (s : Finset ModeIndex) :
      completed D.B (T s) ∧ V.f (T s) =ᵐ[volume] ∑ j ∈ s, V.f (U j) := by
    have h := stationAxes_sum V (fun (j : ↥s) _ => U j) (fun j _ => hU j)
      (fun _ slot => if slot then 0 else 1)
    simpa only [Fintype.sum_bool, reduceCtorEq, ite_true, ite_false, zero_smul, one_smul,
      zero_add, Finset.sum_coe_sort s U, Finset.sum_coe_sort s (fun j => V.f (U j)), T] using h
  have hTail (s : Finset ModeIndex) :
      halfSq (F - T s) = ∑' j : {j // j ∉ s}, modeHalfSq (F j) := by
    let S : Set ModeIndex := {j | j ∉ s}
    change halfSq (F - T s) = ∑' j : S, modeHalfSq (F j)
    rw [halfSq_eq_tsum, tsum_subtype S (fun j => modeHalfSq (F j))]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ s
    · simp [S, Set.indicator, Pi.sub_apply, hTrunc, hj, modeHalfSq_zero]
    · simp [S, Set.indicator, Pi.sub_apply, hTrunc, hj]
  have hCost : (∑' j, modeHalfSq (F j)) ≠ ⊤ := by
    rw [← halfSq_eq_tsum]
    exact hF.2.1.ne
  have hHalfSq : Tendsto (fun s => halfSq (F - T s)) atTop (𝓝 0) := by
    simpa only [hTail] using ENNReal.tendsto_tsum_compl_atTop_zero hCost
  have hHalfNorm : Tendsto (fun s => halfNorm (F - T s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero, halfNorm] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ≥0∞).toReal)).tendsto.comp
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hHalfSq)
  have hAmp := (V.norm F hF).1
  have hUAmp (j : ModeIndex) := (V.norm (U j) (hU j)).1
  have hTAmp (s : Finset ModeIndex) := (V.norm (T s) (hFinite s).1).1
  have hBound (s : Finset ModeIndex) :
      dist (ampLp (V.f (T s))) (ampLp (V.f F)) ≤ C * halfNorm (F - T s) := by
    have hSub := QG.Scalar.Laboratory.completed_sub_profiles hF (hFinite s).1
    have hSubAmp := V.norm _ hSub
    have hLinear : V.f (F - T s) =ᵐ[volume] V.f F - V.f (T s) := by
      simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
        V.realLinear (T s) F (hFinite s).1 hF (-1)
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hAmp (hTAmp s),
      ← ampLp_congr hSubAmp.1 (amplitude_sub hAmp (hTAmp s)) hLinear, ampLp_norm hSubAmp.1]
    exact hSubAmp.2.2
  have hLimit : Tendsto (fun s => ampLp (V.f (T s))) atTop (𝓝 (ampLp (V.f F))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hBound
      (by simpa only [mul_zero] using hHalfNorm.const_mul C)
  have hLpSum (s : Finset ModeIndex) :
      ampLp (V.f (T s)) = ∑ j ∈ s, ampLp (V.f (U j)) := by
    obtain ⟨hSumAmp, hSumLp⟩ := ampLp_finite_sum s (fun j => V.f (U j)) hUAmp
    exact (ampLp_congr (hTAmp s) hSumAmp (hFinite s).2).trans hSumLp
  have hSum : HasSum (fun j => ampLp (V.f (U j))) (ampLp (V.f F)) := by
    show Tendsto (fun s : Finset ModeIndex => ∑ j ∈ s, ampLp (V.f (U j))) atTop
      (𝓝 (ampLp (V.f F)))
    simpa only [hLpSum] using hLimit
  have hw := amplitude_valid c.quantum w
  have hPair := (Complex.hasSum_im ((innerSL ℂ (ampLp (amplitude c.hbar w))).hasSum hSum)).mul_left 2
  simpa only [innerSL_apply_apply, ampLp_inner hw hAmp, ampLp_inner hw (hUAmp _), U] using hPair

end QG.Scalar.Measurements.Stations

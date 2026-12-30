import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxCoefficient

/-! Vanishing nonlinear ADM flux on the old and changed offer slices. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private metricEntries fluxFactors_lipschitz_near_flat coefficient_difference_falls
  flux_eq_factorSum linearFlux_eq_factorSum fluxFactor fluxFactorSum fluxFactorSum_sub
  falls_of_norm_le_weight
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxCoefficient

set_option maxHeartbeats 1500000 in
/-- A near-flat metric with the stated end rates has vanishing nonlinear
connection flux. In the quarter-order weights, 3 and 7 already suffice
for the area of the physical coordinate sphere. -/
theorem exists_slice_excessFlux_zero :
    ∃ r > (0 : ℝ), ∀ {H : Metric3}, MatSmooth 1 H →
      (∀ x, (H x).IsSymm) → (∀ x, 0 < (H x).det) →
      (∀ x, ‖(fun i j => H x i j) - (fun i j => kr i j)‖ < r) →
      (∀ i j, Falls 3 (fun x => H x i j - kr i j)) →
      (∀ k i j, Falls 7 (entryD H k i j)) →
      Tendsto (surfaceFlux (excessFlux H)) atTop (𝓝 0) := by
  obtain ⟨r,hr,C,hC⟩ := fluxFactors_lipschitz_near_flat
  refine ⟨r,hr,?_⟩
  intro H hh hs hd hNear hEnd hGrad
  apply surface_zero
  let s : Function3 := 1
  have hs' (x : Space3) : 0 < s x := zero_lt_one
  have hEnd' (i j : Axis) : Falls 3 (fun x => H x i j - (s x • (1 : Mat3)) i j) := by
    simpa only [s, Pi.one_apply, one_smul, Matrix.one_apply, kr] using hEnd i j
  have hsNear (x : Space3) :
      ‖metricEntries (s x • (1 : Mat3)) - (fun i j => kr i j)‖ < r := by
    have he : metricEntries (s x • (1 : Mat3)) = fun i j => kr i j := by
      funext i j
      simp [s, metricEntries, Matrix.one_apply, kr]
    rw [he, sub_self, norm_zero]
    exact hr
  have hCoeff (i j k l : Axis) := coefficient_difference_falls
    (fun a b => (hh a b).continuous) hd (show Continuous s from continuous_const)
    hs' hEnd' (C := C) (fun x => hC _ _ (hNear x) (hsNear x)) i j k l
  have hCoeffFlat (i j k l : Axis) :
      Falls 3 (fun x => fluxFactor (H x) i j k l - fluxFactor 1 i j k l) := by
    simpa only [s, Pi.one_apply, one_smul] using hCoeff i j k l
  have hGamma (l i j : Axis) : Falls 7 (flatGamma H l i j) := by
    have he : flatGamma H l i j =
        fun x => (2 : ℝ)⁻¹ * (entryD H i l j x + entryD H j l i x - entryD H l i j x) := by
      funext x
      simp only [flatGamma, div_eq_mul_inv, mul_comm]
    rw [he]
    exact ((hGrad i l j).add (hGrad j l i) |>.sub (hGrad l i j)).scale (2⁻¹ : ℝ)
  intro k
  have he : excessFlux H k = fun x =>
      fluxFactorSum (fun i j a b =>
        (fluxFactor (H x) i j a b) - (fluxFactor 1 i j a b))
        (fun l i j => flatGamma H l i j x) k := by
    funext x
    change Energy.flux H k x - admVector H k x = _
    rw [flux_eq_factorSum, linearFlux_eq_factorSum H hh hs, fluxFactorSum_sub]
  rw [he]
  unfold fluxFactorSum
  apply Decay.sub (d := 10)
  all_goals
    apply Falls.sum Finset.univ
    intro a _
    apply Falls.sum Finset.univ
    intro b _
    apply Falls.sum Finset.univ
    intro l _
  · simpa only [Pi.mul_apply] using (hCoeffFlat a b k l).mul (hGamma l a b)
  · simpa only [Pi.mul_apply] using (hCoeffFlat a k b l).mul (hGamma l a b)

private theorem falls_of_bracket_bound {m d : ℕ} {f : Function3} {C : ℝ}
    (hf : Continuous f) (hd : d ≤ 4 * m)
    (h : ∀ x, ScalarModel.bracket x ^ m * ‖f x‖ ≤ C) : Falls d f := by
  apply falls_of_norm_le_weight (K := C) hf
  intro x
  let b := 1 + ‖x‖ ^ 2
  have hb : 1 ≤ b := by dsimp [b]; linarith [sq_nonneg ‖x‖]
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have he : (d : ℝ) / 4 / 2 ≤ (m : ℝ) / 2 := by
    have hd' : (d : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hd
    linarith
  have hBr : ScalarModel.bracket x ^ m = b ^ ((m : ℝ) / 2) := by
    unfold ScalarModel.bracket
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hbp.le]
    congr 1
    ring
  change ‖f x‖ ≤ C * b ^ (-(d / (4 : ℝ)) / 2)
  rw [show -((d : ℝ) / 4) / 2 = -((d : ℝ) / 4 / 2) by ring, Real.rpow_neg hbp.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hbp _)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb he) (norm_nonneg _)).trans ?_
  simpa only [← hBr] using h x

/-- The canonical charged end bounds imply the quarter-order decay
required by the nonlinear ADM surface term, using only orders zero and
one of the spatial end estimate. -/
theorem sliceMetric_chargeEnd {H : Metric3} (hH : MatSmooth 2 H)
    (hEnd : ∀ i j, Lab.decays 1 (fun x => H x i j - kr i j)) :
    (∀ i j, Falls 3 (fun x => H x i j - kr i j)) ∧
    (∀ k i j, Falls 7 (entryD H k i j)) := by
  constructor
  · intro i j
    obtain ⟨C,hC⟩ := hEnd i j 0
    refine falls_of_bracket_bound (m := 1) (C := C) ((hH i j).continuous.sub continuous_const) (by decide) ?_
    simpa only [Nat.zero_add, norm_iteratedFDeriv_zero] using hC
  · intro k i j
    obtain ⟨C,hC⟩ := hEnd i j 1
    refine falls_of_bracket_bound (C := C) (partialD_continuous ((hH i j).of_le (by decide)) k)
      (show 7 ≤ 4 * 2 by decide) fun x => ?_
    have hpD : ‖entryD H k i j x‖ ≤
        ‖fderiv ℝ (fun y => H y i j - kr i j) x‖ := by
      have he : entryD H k i j x =
          fderiv ℝ (fun y => H y i j - kr i j) x (axis k) := by
        simp only [entryD, partialD, fderiv_sub_const]
      rw [he]
      simpa only [show ‖axis k‖ = 1 by simp [axis], mul_one] using
        (fderiv ℝ (fun y => H y i j - kr i j) x).le_opNorm (axis k)
    refine (mul_le_mul_of_nonneg_left hpD (sq_nonneg _)).trans ?_
    simpa only [norm_iteratedFDeriv_one] using hC x

end QG.Scalar.Geometry.AuxiliaryPrice

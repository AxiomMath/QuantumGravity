import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileSlopes
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGain
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScalar

/-! Two scalar prices for the full ordered profile derivative.
The cap accompanying the first derivative exactly cancels the
denominator in the occupation estimate. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields Radiation

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

private theorem opening_scalar_bounds :
    ∃ K ≥ (0:ℝ), ∀ {L B : ℝ}, 1 ≤ L → ∀ i,
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹ →
      ∀ {f : Amp}, Amplitude f → normAmp f ≤ 1 →
        let R := idealColourCutRadius w i
        let u := wickVertexDyadicStageLength (w.J i)
        let α := newtonCubicScalar C w i L f / L^2
        let q := newtonProfileCentre c L B (1/R) f
        |α| ≤ K*u^124*openingLoad w i L f ∧
        |α| * (L*(1/R))^2 ≤ K*u^124*openingLoad w i L f*|q| := by
  obtain ⟨D,hD,hBound⟩ := broad_scalar_local C w
  let A := 24 / min c.length 1
  let K := max D (D*A^2)
  have hK : 0 ≤ K := hD.trans (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro L B hL i hB f hf hn R u α q
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  let x := openingLoad w i L f
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx : 0 ≤ x := openingLoad_nonneg ..
  have hdL : d ≤ L := (opening_local_center w i hL₀ hf).2.trans
    (mul_le_of_le_one_right hL₀.le hn)
  have hα : |α| ≤ D*u^122*x*(d/L)^2 := by
    unfold α
    rw [abs_div, abs_of_pos (pow_pos hL₀ 2)]
    refine (div_le_div_of_nonneg_right (hBound hL i hf) (sq_nonneg L)).trans_eq ?_
    change D*u^122/R*d^3 / L^2 = D*u^122*(d/R)*(d/L)^2
    ring
  have hq : x^2 ≤ (A*u)^2 * |q| :=
    (opening_local_charge w i hL₀ hB hf).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
  constructor
  · refine hα.trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (div_nonneg hd hL₀.le) ((div_le_one hL₀).mpr hdL))).trans ?_)
    gcongr
    · exact le_max_left ..
    · norm_num
  · calc
      _ ≤ D*u^122*x*(d/L)^2 * (L*(1/R))^2 := mul_le_mul_of_nonneg_right hα (sq_nonneg _)
      _ = D*u^122*x*x^2 := by
        change D*u^122*x*(d/L)^2 * (L*(1/R))^2 = D*u^122*x*(d/R)^2
        field_simp
      _ ≤ D*u^122*x*((A*u)^2*|q|) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (D*A^2)*u^124*x*|q| := by ring
      _ ≤ K*u^124*x*|q| := by gcongr; exact le_max_right ..

theorem opening_scalar_price {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ K ≥ (0:ℝ), ∀ {L B : ℝ}, 1 ≤ L → ∀ i,
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt B)⁻¹ →
      ∀ {f : Amp}, Amplitude f → normAmp f ≤ 1 →
        let R := idealColourCutRadius w i
        let j := w.J i
        let q := newtonProfileCentre c L B (1/R) f
        let z := newtonProfileCentre c L B (j^32/R) f
        let α := newtonCubicScalar C w i L f / L^2
        |α| * |deriv (newtonColourLogFactor δ a j) q| * (L*(1/R))^2 ≤
          K * openingGain w 124 L f i ∧
        |α| * |deriv (newtonColourAffineFactor δ j) z| ≤ K * openingGain w 124 L f i := by
  obtain ⟨D,hD,hScalar⟩ := opening_scalar_bounds C w
  obtain ⟨E,hE,hPrice⟩ := opening_profile_slopes hδ ha
  refine ⟨D*E,mul_nonneg hD hE,?_⟩
  intro L B hL i hB f hf hn R j q z α
  let u := wickVertexDyadicStageLength j
  let x := openingLoad w i L f
  let χ := newtonColourLogFactor δ a j
  let ψ := newtonColourAffineFactor δ j
  have hj : 2 ≤ j := (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hx : 0 ≤ x := openingLoad_nonneg ..
  obtain ⟨hα,hQ⟩ := hScalar hL i hB hf hn
  obtain ⟨hχ,hψ⟩ := hPrice j hj
  constructor
  · calc
      _ = |deriv χ q| * (|α| * (L*(1/R))^2) := by ring
      _ ≤ |deriv χ q| * (D*u^124*x*|q|) := mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
      _ = D*u^124*x*(|deriv χ q| * |q|) := by ring
      _ ≤ D*u^124*x*E := mul_le_mul_of_nonneg_left (hχ q) (by positivity)
      _ = (D*E)*(u^124*1*x) := by ring
      _ ≤ (D*E)*(u^124*j^(1/64:ℝ)*x) := by
        gcongr
        exact Real.one_le_rpow (by linarith) (by norm_num)
  · calc
      _ ≤ (D*u^124*x) * (E*j^(1/64:ℝ)) :=
        mul_le_mul hα (hψ z) (abs_nonneg _) (by positivity)
      _ = (D*E)*(u^124*j^(1/64:ℝ)*x) := by ring

end QG.Scalar.Dynamics.Einstein

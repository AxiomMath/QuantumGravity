import QG.Scalar.Measurements.Stations.Waves.StationWavePeak

open Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Absorb the coupling at the supremum of the weighted family. -/
theorem stationWavePeakBound {d «λ₀» B κ M P : ℝ} (hd : 0 < d) («hλ» : 0 < «λ₀»)
    (hκ : 0 < κ) (hB : κ ≤ B) (hM : 0 ≤ M) (hP : 0 ≤ P)
    {S : Set (ℝ → ℂ)}
    (tests : ∀ f ∈ S, ContinuousOn f (Icc 0 d) ∧ f 0 = 0 ∧
      ∀ r ∈ Ioo (0:ℝ) d, ‖f r‖ ≤ M ∧ DifferentiableAt ℝ f r ∧
        DifferentiableAt ℝ (deriv f) r ∧
        ∃ g ∈ S, ‖r^2 • deriv (deriv f) r - («λ₀»*B) • f r‖ ≤
          P + «λ₀»*(B-κ)*‖g r‖) :
    ∀ f ∈ S, ∀ r ∈ Ioo (0:ℝ) d,
      «λ₀»*κ*((d-r)^2 * ‖f r‖) ≤ 6*d^2*M + d^2*P := by
  intro f hf r hr
  let values : Set ℝ := {x | ∃ g ∈ S, ∃ t ∈ Ioo (0:ℝ) d, x = (d-t)^2 * ‖g t‖}
  let supremum := sSup values
  let error := 6*d^2*M + d^2*P
  let coupling := «λ₀» * (B-κ)
  have hCoeff : 0 < «λ₀» * B := mul_pos «hλ» (hκ.trans_le hB)
  have hCoupling : 0 ≤ coupling := mul_nonneg «hλ».le (sub_nonneg.mpr hB)
  have hError : 0 ≤ error := by dsimp [error]; positivity
  have hWeight {t : ℝ} (ht : t ∈ Ioo (0:ℝ) d) : (d-t)^2 ≤ d^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (sub_le_self d ht.1.le) 2
  have hBdd : BddAbove values := by
    refine ⟨d^2*M, ?_⟩
    rintro x ⟨g, hg, t, ht, rfl⟩
    exact mul_le_mul (hWeight ht) ((tests g hg).2.2 t ht).1 (norm_nonneg _) (sq_nonneg d)
  have hMem : (d-r)^2 * ‖f r‖ ∈ values := ⟨f, hf, r, hr, rfl⟩
  have hLeSup : (d-r)^2 * ‖f r‖ ≤ supremum := le_csSup hBdd hMem
  have hSupNonneg : 0 ≤ supremum := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans hLeSup
  have hEach : ∀ x ∈ values, («λ₀»*B) * x ≤ error + coupling * supremum := by
    rintro x ⟨g, hg, t, ht, rfl⟩
    by_cases htZero : ‖g t‖ = 0
    · rw [htZero, mul_zero, mul_zero]
      exact add_nonneg hError (mul_nonneg hCoupling hSupNonneg)
    obtain ⟨hgCont, hgZero, hgTests⟩ := tests g hg
    obtain ⟨y, hy, hDom, hPeak⟩ := stationWavePeak hgCont hgZero
      (fun s hs => ⟨(hgTests s hs).2.1, (hgTests s hs).2.2.1⟩)
      ht (lt_of_le_of_ne (norm_nonneg _) (fun he => htZero he.symm))
    obtain ⟨u, hu, hRes⟩ := (hgTests y hy).2.2.2
    have huSup : (d-y)^2 * ‖u y‖ ≤ supremum :=
      le_csSup hBdd ⟨u, hu, y, hy, rfl⟩
    have hDerivPrice : 6*y^2*‖g y‖ ≤ 6*d^2*M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2.le 2) (by norm_num))
        (hgTests y hy).1 (norm_nonneg _) (by positivity)
    have hResPrice : (d-y)^2 * ‖y^2 • deriv (deriv g) y - («λ₀»*B) • g y‖ ≤
        d^2*P + coupling * supremum := by
      calc
        _ ≤ (d-y)^2 * (P + coupling * ‖u y‖) :=
          mul_le_mul_of_nonneg_left hRes (sq_nonneg _)
        _ = (d-y)^2 * P + coupling * ((d-y)^2 * ‖u y‖) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hWeight hy) hP)
          (mul_le_mul_of_nonneg_left huSup hCoupling)
    calc
      _ ≤ («λ₀»*B) * ((d-y)^2 * ‖g y‖) := mul_le_mul_of_nonneg_left hDom hCoeff.le
      _ ≤ 6*y^2*‖g y‖ + (d-y)^2 * ‖y^2 • deriv (deriv g) y - («λ₀»*B) • g y‖ :=
        hPeak («λ₀»*B) (y^2) (sq_nonneg y)
      _ ≤ error + coupling * supremum := by
        dsimp only [error]
        linarith only [hDerivPrice, hResPrice]
  have hSupBound : supremum ≤ (error + coupling * supremum)/(«λ₀»*B) := by
    refine csSup_le ⟨_, hMem⟩ fun x hx => (le_div_iff₀ hCoeff).mpr ?_
    rw [mul_comm x]
    exact hEach x hx
  have hAbsorb := (le_div_iff₀ hCoeff).mp hSupBound
  have hFinal : «λ₀»*κ*supremum ≤ error := by
    dsimp only [coupling] at hAbsorb
    nlinarith only [hAbsorb]
  exact (mul_le_mul_of_nonneg_left hLeSup (mul_nonneg «hλ».le hκ.le)).trans hFinal

end QG.Scalar.Measurements.Stations

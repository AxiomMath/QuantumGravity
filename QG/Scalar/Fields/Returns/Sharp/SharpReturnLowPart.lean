import QG.Scalar.Fields.Returns.Sharp.SharpReturnSlack

/-! The low spectrum can be removed after taking the finite-annulus
approximation, with sufficient slack in the inverse-power comparison. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

/-- The approximation errors can be arbitrarily small uniformly in large
rows. Each approximant needs only inverse-power decay faster than the
growth of the low spectral cutoff. -/
theorem sharpReturn_lowPart_tendsto_zero_of_approx {ι : Type*} {l : Filter ι}
    (B : Spectrum H) (hB : B.nonnegative) {a : ι → ℝ} (ha : Tendsto a l atTop)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (v : ι → H.E)
    (hApprox : ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ i in l, ∃ u w : H.E,
      ‖v i-u‖ ≤ ε ∧ Graph (B.power (-p)) u w ∧ ‖w‖ ≤ C*(a i)^(-q)) :
    Tendsto (fun i => ‖B.P (Iic (2*a i)) (v i)‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, happ⟩ := hApprox (ε/2) (half_pos hε)
  have hdecay : Tendsto (fun i => (3:ℝ)^p*C*(a i)^(p-q)) l (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp ha).const_mul ((3:ℝ)^p*C)
    simpa only [Function.comp_apply, mul_zero, neg_sub] using h
  filter_upwards [happ, ha.eventually (eventually_ge_atTop (1 : ℝ)),
    hdecay.eventually_lt_const (half_pos hε)] with i hi hai hd
  obtain ⟨u,w, hclose, hg, hw⟩ := hi
  let P := B.P (Iic (2*a i))
  have hPn : ‖P‖ ≤ 1 := by
    have h := boundedNorm B (indBB (s := Iic (2*a i)) measurableSet_Iic) zero_le_one fun e => by
      by_cases he : e ∈ Iic (2*a i) <;> simp [ind, he]
    rwa [boundedInd B measurableSet_Iic] at h
  have hrest : ‖P (v i-u)‖ ≤ ε/2 := ((P.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hPn)).trans hclose
  have hu : ‖P u‖ ≤ (3:ℝ)^p*C*(a i)^(p-q) := by
    have ha₀ : 0 < a i := zero_lt_one.trans_le hai
    have hpow : (1+2*a i)^p ≤ (3*a i)^p := by
      apply Real.rpow_le_rpow (by positivity) _ hp
      linarith
    calc
      _ ≤ (1+2*a i)^p * ‖w‖ := lowEnergyProjection_of_inversePower B hB hp (by positivity) hg
      _ ≤ (3*a i)^p * (C*(a i)^(-q)) := mul_le_mul hpow hw (norm_nonneg _) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) ha₀.le, sub_eq_add_neg, Real.rpow_add ha₀]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  change ‖P (v i)‖ < ε
  rw [show P (v i) = P (v i-u) + P u by rw [map_sub, sub_add_cancel]]
  linarith [(norm_add_le (P (v i-u)) (P u)), hrest, hu.trans_lt hd]

end QG.Scalar.Fields

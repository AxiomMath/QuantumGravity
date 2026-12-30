import QG.Oscillator.Wall
import QG.Oscillator.PolyScale
import QG.Spectral.Compact

/-! Higher-order number estimates for the unsubtracted finite Hamiltonian. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator.WallLaw

open ScalarModel Spectral QG.Geometry

variable {H : Hilbert} {hbar : ℝ} {n : ℕ} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
variable {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly n} {T : PartialOp H}
variable (h : WallLaw hh U b d w q T)

include h in
/-- A raw Hamiltonian graph pair satisfies the full Hermite testing equation. -/
theorem tests {x y : H.E} (hy : Graph T x y) : TestsPoly hh U (addWall b d w q) x y :=
  fun p => (symmetricPair (symmetricOfSelfAdjoint h.selfAdjoint) (h.graph p) hy).symm

include h in
private theorem wall_graph_of_tests {x y r : H.E} (hy : Graph T x y)
    (hr : TestsPoly hh U q x r) :
    Graph (basisSpectrum (occupationBasis hh U) (wallWeight hbar b d w)).operator x (y - r) := by
  apply (basisOperator _ _ _ _).mpr
  intro m
  simp only [HilbertBasis.repr_apply_apply, occupationBasis_apply, inner_sub_right]
  rw [h.tests hy _, hr _, wall_quant_core hh U, weight_unitPoly, map_smul, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, add_sub_cancel_left]

private theorem wall_power_graph (a : Occupation n → ℝ) (k : ℕ) {x y r z s : H.E}
    (ha : Graph (basisSpectrum (occupationBasis hh U) a).operator x (y - r))
    (hz : Graph (numberOp hh U k) y z)
    (hs : Graph (numberOp hh U k) r s) :
    Graph (basisSpectrum (occupationBasis hh U) (fun m => powerWeight k m * a m)).operator x (z - s) := by
  apply (basisOperator _ _ _ _).mpr
  intro m
  have hsub (u v : H.E) :
      (occupationBasis hh U).repr (u-v) m =
        (occupationBasis hh U).repr u m - (occupationBasis hh U).repr v m := by
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [hsub, (numberOp_graph hh U k y z).mp hz m, (numberOp_graph hh U k r s).mp hs m,
    ← mul_sub, ← hsub, (basisOperator _ _ _ _).mp ha m, ← mul_assoc, Complex.ofReal_mul]

include h in
/-- The raw graph gains the full wall order in the number scale. -/
theorem regularity (hn : 0 < n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z, Graph T x y → Graph (numberOp hh U k) y z →
      ∃ t, Graph (numberOp hh U (k + (d/2+1))) x t ∧ ‖t‖ ≤ C * (‖z‖ + ‖x‖) := by
  let j := d/2
  let a := wallWeight (n := n) hbar b d w
  obtain ⟨c, _, hc, _, ha⟩ := wall_comparison hh hn b d
  have hlow (m : Occupation n) : powerWeight (j+1) m ≤ c⁻¹ * a m := by
    have he := mul_le_mul_of_nonneg_left (ha w m).1 (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at he
  have hnonneg (m : Occupation n) : 0 ≤ a m :=
    (mul_nonneg hc.le (powerWeight_pos _ _).le).trans (ha w m).1
  have hdegree : ∀ r ∈ q, r.2.length ≤ 2*j := by
    simpa only [j, Nat.two_mul_div_two_of_even h.even] using h.degree
  change ∃ C : ℝ, 0 < C ∧ ∀ x y z, Graph T x y → Graph (numberOp hh U k) y z →
    ∃ t, Graph (numberOp hh U (k + (j+1))) x t ∧ ‖t‖ ≤ C * (‖z‖ + ‖x‖)
  induction k with
  | zero =>
    obtain ⟨C, hC, hbase⟩ := h.graph_bound
    refine ⟨C, hC, fun x y z hy hz => ?_⟩
    have he := (numberOp_zero hh U y z).mp hz
    subst z
    simpa only [Nat.zero_add] using hbase x y hy
  | succ k ih =>
    obtain ⟨R, hR, hIH⟩ := ih
    obtain ⟨B, hB, hpoly⟩ := poly_scale hh U (k+1) j
    let M := B * coeffNorm q * R
    have hM : 0 ≤ M := mul_nonneg (mul_nonneg hB.le (coeffNorm_nonneg _)) hR.le
    refine ⟨c⁻¹ * (1+M), by positivity, fun x y z hy hz => ?_⟩
    have hz' : Graph (numberOp hh U (1+k)) y z := by rwa [Nat.add_comm]
    obtain ⟨z₀, hz₀, hz₁⟩ := (numberOp_add hh U 1 k y z).mp hz'
    obtain ⟨u, hu, huB⟩ := hIH x y z₀ hy hz₀
    have hu' : Graph (numberOp hh U ((k+1)+j)) x u := by
      rwa [show (k+1)+j = k+(j+1) by omega]
    obtain ⟨r, s, hr, hs, hsB⟩ := hpoly q hdegree x u hu'
    have hd := wall_power_graph a (k+1) (h.wall_graph_of_tests hy hr) hz hs
    have hcompare (m : Occupation n) :
        |powerWeight (k+1+(j+1)) m| ≤ c⁻¹ * |powerWeight (k+1) m * a m| := by
      rw [abs_of_pos (powerWeight_pos _ _),
        abs_of_nonneg (mul_nonneg (powerWeight_pos _ _).le (hnonneg m)), mul_left_comm c⁻¹]
      rw [show powerWeight (k+1+(j+1)) m =
        powerWeight (k+1) m * powerWeight (j+1) m by simp [powerWeight, pow_add]]
      exact mul_le_mul_of_nonneg_left (hlow m) (powerWeight_pos _ _).le
    obtain ⟨t, ht, htB⟩ := weight_graph_dominated hh U (inv_nonneg.mpr hc.le) hcompare hd
    refine ⟨t, (numberOp_eq hh U _).symm ▸ ht, ?_⟩
    have hs' : ‖s‖ ≤ M * (‖z‖ + ‖x‖) := by
      calc
        _ ≤ (B * coeffNorm q) * ‖u‖ := hsB
        _ ≤ (B * coeffNorm q) * (R * (‖z₀‖ + ‖x‖)) :=
          mul_le_mul_of_nonneg_left huB (mul_nonneg hB.le (coeffNorm_nonneg _))
        _ = M * (‖z₀‖ + ‖x‖) := by simp only [M, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add_left (numberGraph_norm_le hh U 1 hz₁) _) hM
    calc
      ‖t‖ ≤ c⁻¹ * ‖z - s‖ := htB
      _ ≤ c⁻¹ * (‖z‖ + ‖s‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hc.le)
      _ ≤ c⁻¹ * (‖z‖ + M * (‖z‖ + ‖x‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hs' _) (inv_nonneg.mpr hc.le)
      _ ≤ _ := by
        rw [mul_assoc c⁻¹ (1 + M)]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        rw [add_mul, one_mul]
        exact add_le_add_left (le_add_of_nonneg_right (norm_nonneg _)) _

include h in
/-- One wall order of the input controls the raw Hamiltonian in each number graph. -/
theorem upper (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, Graph (numberOp hh U (k+(d/2+1))) x t →
      ∃ y z, Graph T x y ∧ Graph (numberOp hh U k) y z ∧ ‖z‖ ≤ C * ‖t‖ := by
  let Q := addWall b d w q
  obtain ⟨C, hC, hbound⟩ := poly_scale hh U k (d/2+1)
  let M := C * coeffNorm Q
  have hM : 0 ≤ M := mul_nonneg hC.le (coeffNorm_nonneg _)
  refine ⟨1+M, by positivity, fun x t ht => ?_⟩
  obtain ⟨y, z, hy, hz, hzB⟩ := hbound Q (wall_degree b h.even w q h.degree) x t ht
  obtain ⟨u, hu, _⟩ := (numberOp_add hh U k (d/2+1) x t).mp ht
  have hx : x ∈ T.domain := h.domain.symm ▸ hu.choose
  obtain ⟨y', hy'⟩ := graphExists.mp hx
  have he := testsPoly_unique hh U hy (h.tests hy')
  exact ⟨y, z, he.symm ▸ hy', hz,
    hzB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))⟩

end QG.Oscillator.WallLaw

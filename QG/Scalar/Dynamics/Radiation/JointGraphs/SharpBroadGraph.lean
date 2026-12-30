import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
import QG.Scalar.Dynamics.Einstein.MarkedWords.AnnularOrder
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! From cutoff estimates to a full cubic incident graph estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open private annular_projection_split annular_projection_contract
  from QG.Scalar.Dynamics.Einstein.MarkedWords.AnnularOrder
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- An upper-cutoff price of order three halves extends to the whole
incident vector when its cubic graph is controlled at radius `R`. -/
theorem broad_cubic_graph {H : Hilbert} (E : Spectrum H) :
    ∃ C ≥ (0 : ℝ), ∀ (T : Op H) {B : ℝ}, 0 ≤ B →
      (∀ A ≥ (1 : ℝ), ∀ v, E.P (Iic A) v = v → ‖T v‖ ≤ B*A^(3/2 : ℝ)*‖v‖) →
      ∀ {R D : ℝ}, 1 ≤ R → ∀ {v : H.E}, ‖v‖ ≤ D →
        E.graphBound 3 v (D*R^3) → ‖T v‖ ≤ C*B*R^(3/2 : ℝ)*D := by
  let α : ℝ := 3/2
  let γ := (2 : ℝ)^(-α)
  let Q := (2 : ℝ)^α
  have hγ₀ : 0 ≤ γ := Real.rpow_nonneg (by norm_num) _
  have hγ₁ : γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [α])
  have hQ : 0 ≤ Q := Real.rpow_nonneg (by norm_num) _
  refine ⟨1+Q*(1-γ)⁻¹, add_nonneg zero_le_one
    (mul_nonneg hQ (inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le))), ?_⟩
  intro T B hB hCut R D hR v hv hGraph
  obtain ⟨z, hz, hzNorm⟩ := hGraph
  let A (j : ℕ) := R*(2 : ℝ)^j
  let M := B*R^α*D
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hD : 0 ≤ D := (norm_nonneg v).trans hv
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hR₀.le _)) hD
  have hA (j : ℕ) : 1 ≤ A j := calc
    1 ≤ R := hR
    _ ≤ A j := le_mul_of_one_le_right hR₀.le (one_le_pow₀ (by norm_num))
  have hA₀ (j : ℕ) : 0 < A j := zero_lt_one.trans_le (hA j)
  have hNext (j : ℕ) : A (j+1) = 2*A j := by unfold A; rw [pow_succ]; ring
  have hMono (j : ℕ) : A j ≤ A (j+1) := by rw [hNext]; linarith [(hA₀ j).le]
  have hTail (j : ℕ) : ‖E.P (Ioi (A j)) v‖ ≤ (A j)^(-(3 : ℝ)) * (D*R^3) := by
    refine (softFlight_high_tail E (by norm_num : (0 : ℝ) ≤ 3) (hA₀ j).le hz).trans ?_
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (hA₀ j) (by linarith)
      (by norm_num)) hzNorm (norm_nonneg z) (Real.rpow_nonneg (hA₀ j).le _)
  have hBase : ‖T (E.P (Iic (A 0)) v)‖ ≤ M := by
    have hFix := outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
      (subset_rfl : Iic (A 0) ⊆ Iic (A 0)) v
    have hc := hCut (A 0) (hA 0) _ hFix
    have hn := (annular_projection_contract E (measurableSet_Iic (a := A 0)) v).trans hv
    have hRadius : A 0 = R := by simp [A]
    rw [hRadius] at hc hn ⊢
    exact hc.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hB (Real.rpow_nonneg hR₀.le _)))
  have hGeom (j : ℕ) : ((2 : ℝ)^j)^(-α) = γ^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hPower : R^(-α)*R^3 = R^α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR₀]
    congr 1
    norm_num [α]
  have hExponent : α + (-(3 : ℝ)) = -α := by norm_num [α]
  have hStep (j : ℕ) : ‖T (E.P (Ioc (A j) (A (j+1))) v)‖ ≤ Q*M*γ^j := by
    let J := Ioc (A j) (A (j+1))
    have hFix : E.P (Iic (A (j+1))) (E.P J v) = E.P J v :=
      outer_projection_of_subset E measurableSet_Ioc measurableSet_Iic
        (fun _ he => he.2) v
    have hTailProj : E.P J (E.P (Ioi (A j)) v) = E.P J v := by
      change (E.P J * E.P (Ioi (A j))) v = E.P J v
      rw [← E.inter _ _ measurableSet_Ioc measurableSet_Ioi,
        inter_eq_left.mpr (show J ⊆ Ioi (A j) from fun _ he => he.1)]
    have hNorm : ‖E.P J v‖ ≤ (A j)^(-(3 : ℝ)) * (D*R^3) := by
      rw [← hTailProj]
      exact (annular_projection_contract E measurableSet_Ioc _).trans (hTail j)
    calc
      ‖T (E.P J v)‖ ≤ B*(A (j+1))^α*‖E.P J v‖ :=
        hCut _ (hA (j+1)) _ hFix
      _ ≤ B*(A (j+1))^α*((A j)^(-(3 : ℝ))*(D*R^3)) :=
        mul_le_mul_of_nonneg_left hNorm (mul_nonneg hB (Real.rpow_nonneg (hA₀ _).le _))
      _ = B*Q*((A j)^α*(A j)^(-(3 : ℝ)))*(D*R^3) := by
        rw [hNext, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hA₀ j).le]
        unfold Q
        ring
      _ = B*Q*(A j)^(-α)*(D*R^3) := by
        rw [← Real.rpow_add (hA₀ j), hExponent]
      _ = Q*M*γ^j := by
        rw [show A j = R*(2 : ℝ)^j from rfl, Real.mul_rpow hR₀.le (by positivity), hGeom]
        unfold M
        calc
          _ = Q*(B*(R^(-α)*R^3)*D)*γ^j := by ring
          _ = _ := by rw [hPower]
  have hPartial (j : ℕ) :
      ‖T (E.P (Iic (A j)) v)‖ ≤ M + Q*M*(∑ k ∈ Finset.range j, γ^k) := by
    induction j with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using hBase
    | succ j ih =>
      calc
        _ = ‖T (E.P (Iic (A j)) v) + T (E.P (Ioc (A j) (A (j+1))) v)‖ := by
          rw [← map_add, annular_projection_split E (hMono j)]
        _ ≤ ‖T (E.P (Iic (A j)) v)‖ + ‖T (E.P (Ioc (A j) (A (j+1))) v)‖ :=
          norm_add_le _ _
        _ ≤ (M + Q*M*(∑ k ∈ Finset.range j, γ^k)) + Q*M*γ^j := add_le_add ih (hStep j)
        _ = _ := by rw [Finset.sum_range_succ]; ring
  have hUniform (j : ℕ) :
      ‖T (E.P (Iic (A j)) v)‖ ≤ (1+Q*(1-γ)⁻¹)*B*R^α*D := by
    have hSum : (∑ k ∈ Finset.range j, γ^k) ≤ (1-γ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hγ₀ hγ₁]
      exact (summable_geometric_of_lt_one hγ₀ hγ₁).sum_le_tsum _ (fun k _ => pow_nonneg hγ₀ k)
    refine (hPartial j).trans ?_
    calc
      _ ≤ M + Q*M*(1-γ)⁻¹ :=
        add_le_add (le_refl M) (mul_le_mul_of_nonneg_left hSum (mul_nonneg hQ hM))
      _ = _ := by unfold M; ring
  have hAt : Tendsto A atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hR₀
  have hDecay : Tendsto (fun j => (A j)^(-(3 : ℝ)) * (D*R^3)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp hAt).mul_const (D*R^3)
  have hApprox : Tendsto (fun j => E.P (Iic (A j)) v) atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hDecay
    have hSplit := outer_projection_compl E (measurableSet_Iic (a := A j)) v
    rw [compl_Iic] at hSplit
    have hDiff : v - E.P (Iic (A j)) v = E.P (Ioi (A j)) v :=
      sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hSplit.symm)
    rw [dist_comm, dist_eq_norm, hDiff]
    exact hTail j
  exact le_of_tendsto' ((T.continuous.tendsto v).comp hApprox).norm hUniform

end QG.Scalar.Dynamics.Radiation

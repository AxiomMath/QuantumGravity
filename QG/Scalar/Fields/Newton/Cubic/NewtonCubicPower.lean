import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn

/-! Free-energy graph estimates from additive spectral transfer and a linear cap bound. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem cubic_power_dyad_measurable (j : ℕ) : MeasurableSet (responseIncidentDyad j) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Iic) j

private theorem cubic_power_dyad_sum (E : Spectrum H) (v : H.E) :
    HasSum (fun j => E.P (responseIncidentDyad j) v) v := by
  have hUnion : (⋃ j, responseIncidentDyad j) = univ := by
    unfold responseIncidentDyad
    rw [iUnion_disjointed, eq_univ_iff_forall]
    intro e
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt e (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨j, hj.le⟩
  simpa only [hUnion, E.unit, one_apply_eq_self] using
    spectral_hasSum E responseIncidentDyad cubic_power_dyad_measurable
      (fun _ _ h => disjoint_disjointed _ h) v

private theorem cubic_power_dyad_capped (E : Spectrum H) (j : ℕ) (v : H.E) :
    E.P (Iic ((2 : ℝ)^j)) (E.P (responseIncidentDyad j) v) = E.P (responseIncidentDyad j) v := by
  have hBand : responseIncidentDyad j ⊆ Iic ((2 : ℝ)^j) :=
    disjointed_subset (fun l : ℕ => Iic ((2 : ℝ)^l)) j
  change (E.P (Iic ((2 : ℝ)^j)) * E.P (responseIncidentDyad j)) v = _
  rw [← E.inter _ _ measurableSet_Iic (cubic_power_dyad_measurable j), inter_eq_right.mpr hBand]

private theorem cubic_power_dyad_norm (E : Spectrum H) (hE : E.nonnegative) (j k : ℕ)
    {v y : H.E} (hy : Graph (E.power (k : ℝ)) v y) :
    ‖E.P (responseIncidentDyad j) v‖ ≤ ((2 : ℝ)^k / ((2 : ℝ)^j)^k) * ‖y‖ := by
  let B := responseIncidentDyad j
  let b := (2 : ℝ)^j
  have hb : 0 < b := by dsimp only [b]; positivity
  have hB : MeasurableSet B := cubic_power_dyad_measurable j
  obtain ⟨z, hz, hzN⟩ := graphOfDomination (indBB hB).1 (powerMeas (k : ℝ)) hy
    (C := (2 : ℝ)^k / b^k) (by positivity) (by
      filter_upwards [positiveAE hE v] with e he
      rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      by_cases h : e ∈ B
      · have hLower : b / 2 ≤ 1 + e := by
          cases j with
          | zero =>
            dsimp [b]
            linarith
          | succ j =>
            have hBand : e ∈ responseIncidentDyad (j+1) := h
            rw [responseIncidentDyad, disjointed_eq_inter_compl] at hBand
            have hPrev : e ∈ (Iic ((2 : ℝ)^j))ᶜ :=
              mem_iInter.mp (mem_iInter.mp hBand.2 j) (Nat.lt_succ_self j)
            have hEdge : (2 : ℝ)^j < e := not_le.mp hPrev
            rw [show b = (2 : ℝ)^j * 2 by exact pow_succ _ _]
            linarith
        have hPow := pow_le_pow_left₀ (show 0 ≤ b/2 by positivity) hLower k
        rw [div_pow] at hPow
        simp only [ind, indicator_of_mem h, Pi.one_apply, norm_one]
        calc
          1 = ((2 : ℝ)^k / b^k) * (b^k / (2 : ℝ)^k) := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
      · simp only [ind, indicator_of_notMem h, norm_zero]
        positivity)
  rwa [graphUnique hz (graphBounded E (indBB hB) v), boundedInd E hB] at hzN

private theorem cubic_power_dyad_price (m k j : ℕ) {d K q : ℝ}
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    let b := (2 : ℝ)^j
    (1+b+d)^m * (K*(1+b)^k * ((2 : ℝ)^(m+k+2) / b^(m+k+2) * q)) ≤
      ((2 : ℝ)^(m+k+2)*2^k*(2+d)^m * K * q) * (1/4 : ℝ)^j := by
  intro b
  have hOne : 1 ≤ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hb : 0 < b := zero_lt_one.trans_le hOne
  have hCap : 1+b+d ≤ (2+d)*b := by
    have h := mul_le_mul_of_nonneg_left hOne (show 0 ≤ 1+d by positivity)
    nlinarith only [h]
  have hDecay : (b^2)⁻¹ = (1/4 : ℝ)^j := by
    dsimp only [b]
    rw [pow_right_comm, ← inv_pow]
    norm_num
  calc
    _ ≤ ((2+d)*b)^m * (K*(2*b)^k * ((2 : ℝ)^(m+k+2) / b^(m+k+2) * q)) := by
      gcongr
      linarith
    _ = ((2 : ℝ)^(m+k+2)*2^k*(2+d)^m*K*q) * (b^2)⁻¹ := by
      rw [mul_pow, mul_pow, pow_add b (m+k) 2, pow_add b m k]
      field_simp
    _ = _ := by rw [hDecay]

/-- A symmetric operator with fixed additive energy transfer and a cap
bound of degree k maps the order-(m+k+2) graph to the order-m graph.
The constant depends only on the two orders and the transfer width. -/
theorem newton_cubic_power_degree (m k : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (D : Submodule ℂ H.E),
        (∀ (t : ℝ), 0 ≤ t → ∀ u : H.E, E.P (Iic t) u = u → u ∈ D) →
      ∀ (Q : D →ₗ[ℂ] H.E),
        (∀ x v : D, ⟪Q x, (v : H.E)⟫_ℂ = ⟪(x : H.E), Q v⟫_ℂ) →
      ∀ {K : ℝ}, 0 ≤ K →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          E.P (Iic (t+d)) (Q v) = Q v) →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          ‖Q v‖ ≤ K*(1+t)^k*‖v.val‖) →
      ∀ (v : D) {y : H.E}, Graph (E.power ((m+k+2 : ℕ) : ℝ)) v.val y →
        E.graphBound (m : ℝ) (Q v) (C*K*‖y‖) := by
  let A := (2 : ℝ)^(m+k+2)*2^k*(2+d)^m
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A / (1-1/4), by positivity, ?_⟩
  intro H E hE D hD Q hSym K hK hTransfer hNorm v y hy
  let band (u : H.E) (j : ℕ) : D :=
    ⟨E.P (responseIncidentDyad j) u,
      hD ((2 : ℝ)^j) (by positivity) _ (cubic_power_dyad_capped E j u)⟩
  have hRows (j : ℕ) : E.graphBound (m : ℝ) (Q (band v.val j))
      ((A*K*‖y‖) * (1/4 : ℝ)^j) := by
    let b := (2 : ℝ)^j
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hCap : E.P (Iic b) (band v.val j).val = (band v.val j).val :=
      cubic_power_dyad_capped E j v.val
    obtain ⟨z, hz, hzN⟩ := reached_wait_capped_power E hE
      (show 0 ≤ b+d by positivity) (Nat.cast_nonneg m) (hTransfer b hb _ hCap)
    refine ⟨z, hz, hzN.trans ?_⟩
    rw [Real.rpow_natCast, ← add_assoc]
    have hBand : ‖(band v.val j).val‖ ≤ ((2 : ℝ)^(m+k+2) / b^(m+k+2)) * ‖y‖ :=
      cubic_power_dyad_norm E hE j (m+k+2) hy
    calc
      _ ≤ (1+b+d)^m * (K*(1+b)^k * ((2 : ℝ)^(m+k+2) / b^(m+k+2) * ‖y‖)) := by
        exact mul_le_mul_of_nonneg_left
          ((hNorm b hb _ hCap).trans (mul_le_mul_of_nonneg_left hBand (by positivity)))
          (by positivity)
      _ ≤ _ := cubic_power_dyad_price m k j hd hK (norm_nonneg y)
  obtain ⟨u, hu, z, hz, hzN⟩ := response_graph_geometric_series E hE
    (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num) _ hRows
  have hTest (x : D) : ⟪(x : H.E), u⟫_ℂ = ⟪(x : H.E), Q v⟫_ℂ := by
    have hLeft := hu.mapL (innerSL ℂ (x : H.E))
    have hRight := (cubic_power_dyad_sum E v.val).mapL (innerSL ℂ (Q x))
    simp only [innerSL_apply_apply] at hLeft hRight
    rw [← hSym x v]
    refine hLeft.unique (hRight.congr_fun ?_)
    intro j
    exact (hSym x (band v.val j)).symm
  have hEq : u = Q v := by
    apply ext_inner_left ℂ
    intro x
    have hLeft := (cubic_power_dyad_sum E x).mapL (innerSLFlip ℂ u)
    have hRight := (cubic_power_dyad_sum E x).mapL (innerSLFlip ℂ (Q v))
    simp only [innerSLFlip_apply_apply] at hLeft hRight
    exact hLeft.unique (hRight.congr_fun fun j => hTest (band x j))
  refine ⟨z, hEq ▸ hz, hzN.trans_eq ?_⟩
  ring

/-- The degree-one cap bound yields the order-(m+3) to order-m graph estimate. -/
theorem newton_cubic_power (m : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (D : Submodule ℂ H.E),
        (∀ (t : ℝ), 0 ≤ t → ∀ u : H.E, E.P (Iic t) u = u → u ∈ D) →
      ∀ (Q : D →ₗ[ℂ] H.E),
        (∀ x v : D, ⟪Q x, (v : H.E)⟫_ℂ = ⟪(x : H.E), Q v⟫_ℂ) →
      ∀ {K : ℝ}, 0 ≤ K →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          E.P (Iic (t+d)) (Q v) = Q v) →
        (∀ (t : ℝ), 0 ≤ t → ∀ v : D, E.P (Iic t) v.val = v.val →
          ‖Q v‖ ≤ K*(1+t)*‖v.val‖) →
      ∀ (v : D) {y : H.E}, Graph (E.power ((m+3 : ℕ) : ℝ)) v.val y →
        E.graphBound (m : ℝ) (Q v) (C*K*‖y‖) := by
  simpa only [pow_one, Nat.add_assoc] using newton_cubic_power_degree m 1 d hd

end QG.Scalar.Fields

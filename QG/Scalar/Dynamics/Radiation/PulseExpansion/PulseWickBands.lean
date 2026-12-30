import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickQuadratic
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOutputGraph

/-! From an additive transfer bound and a capped linear estimate to
one full graph power, without an exponent loss at the endpoint. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private wickVertexDyadic_nonnegativeWindow
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOutputGraph
open private pulse_contact_truncation from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

variable {H : Hilbert} {c : Constants} {S : Sectors H}

private theorem pulse_bin_bound (E : Spectrum H) {w D : ℝ} (j : ℕ) (v : H.E) :
    let u := E.P (wickVertexDyadic_energyBin w 0 D j) v
    E.P (Iic (w*(j+1:ℝ))) u = u := by
  let J := wickVertexDyadic_energyBin w 0 D j
  change (E.P (Iic _) * E.P J) v = E.P J v
  rw [← E.inter _ _ measurableSet_Iic (wickVertexDyadic_energyBin_measurable _ _ _ _),
    inter_eq_right.mpr (show J ⊆ Iic (w*(j+1:ℝ)) from fun _ h => h.2.2.le)]

private theorem pulse_bin_gap (E : Spectrum H) {w D a : ℝ} (hw : 0 < w) (ha : a < w)
    {i j : ℕ} (hij : j+1 < i) {v : H.E}
    (hv : E.P (Iic (w*(j+1:ℝ) + a)) v = v) (u : H.E) :
    ⟪E.P (wickVertexDyadic_energyBin w 0 D i) u, v⟫_ℂ = 0 := by
  let J := wickVertexDyadic_energyBin w 0 D i
  have hJ : MeasurableSet J := wickVertexDyadic_energyBin_measurable _ _ _ _
  have hEmpty : J ∩ Iic (w*(j+1:ℝ)+a) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro e ⟨he,ht⟩
    have h : (j:ℝ)+2 ≤ i := by exact_mod_cast (show j+2 ≤ i by omega)
    have he' : w*(i:ℝ) ≤ e := he.2.1
    exact not_lt.mpr (mem_Iic.mp ht) (by linarith [mul_le_mul_of_nonneg_left h hw.le])
  have hz : E.P J v = 0 := by
    rw [← hv]
    change (E.P J * E.P (Iic _)) v = _
    rw [← E.inter _ _ hJ measurableSet_Iic,hEmpty]
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  have hAdj : (E.P J).adjoint = E.P J := E.symm J hJ
  change ⟪E.P J u,v⟫_ℂ = 0
  rw [← hAdj,ContinuousLinearMap.adjoint_inner_left,hz,inner_zero_right]

private theorem pulse_bin_lower (E : Spectrum H) {w D L : ℝ} (hw : 0 < w) (hL : 0 < L)
    {v z : H.E} (hv : Graph (E.mult fun e => powerSymbol 1 (L*e)) v z) (j : ℕ) :
    let P := E.P (wickVertexDyadic_energyBin w 0 D j)
    (1+L*(w*j)) * ‖P v‖ ≤ ‖P z‖ := by
  let J := wickVertexDyadic_energyBin w 0 D j
  let P := E.P J
  let b := 1+L*(w*j)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hJ : MeasurableSet J := wickVertexDyadic_energyBin_measurable _ _ _ _
  have hm : Measurable (fun e : ℝ => powerSymbol 1 (L*e)) := (powerMeas 1).comp (by fun_prop)
  have hBound (e : ℝ) : ‖ind J e‖ ≤ b⁻¹ * ‖powerSymbol 1 (L*e)‖ := by
    by_cases he : e ∈ J
    · have h : b ≤ 1+L*e := add_le_add_right (mul_le_mul_of_nonneg_left he.2.1 hL.le) _
      rw [show ind J e = 1 by simp [ind,he], norm_one, powerSymbol, Real.rpow_one,
        Complex.norm_real, Real.norm_of_nonneg (hb.le.trans h), inv_mul_eq_div]
      exact (one_le_div hb).mpr h
    · rw [show ind J e = 0 by simp [ind, he], norm_zero]
      positivity
  obtain ⟨y,hy,hn⟩ := graphOfDomination (indBB hJ).1 hm (projectionGraph hJ hm hv)
    (by positivity : 0 ≤ b⁻¹) (ae_of_all _ hBound)
  have hP : E.P J (E.P J v) = E.P J v := by
    change (E.P J * E.P J) v = _
    rw [← E.inter _ _ hJ hJ, inter_self]
  rw [graphUnique hy (graphBounded _ (indBB hJ) _), boundedInd _ hJ,hP,inv_mul_eq_div] at hn
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hb).mp hn)

private theorem pulse_bin_domain (S : Sectors H) (c : Constants) {w D : ℝ} (hw : 0 < w)
    (j : ℕ) (u : H.E) :
    (S.fock c.hbar).energy.P (wickVertexDyadic_energyBin w 0 D j) u ∈
      (idealColourEnergyPower S c).domain := by
  let E := (S.fock c.hbar).energy
  exact (reached_wait_capped_power E (S.energyScale c.quantum).nonnegative
    (by positivity : 0 ≤ w*(j+1:ℝ)) (by norm_num : (0:ℝ) ≤ 253)
    (pulse_bin_bound E j u)).choose_spec.1.1

set_option maxHeartbeats 1000000 in
private theorem pulse_cap_form
    (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    {r d a C L : ℝ} (hr : 0 < r) (hd : 1 ≤ d) (ha : a < d/r) (hC : 0 ≤ C) (hL : 0 < L)
    (hSym : ∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ)
    (hTrans : ∀ t : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic t) v = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (t+a)) (Q v) = Q v)
    (hCap : ∀ t : ℝ, 1 ≤ t → ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic (t/r)) v = (v : H.E) → ‖Q v‖ ≤ C*t*‖(v : H.E)‖)
    {v z : H.E} (hv : Graph ((S.fock (L*c.hbar)).energy.power 1) v z)
    (D : ℝ) (V : (idealColourEnergyPower S c).domain)
    (hV : (V : H.E) = (S.fock c.hbar).energy.P (Iic D) v) (u : H.E) :
    ‖⟪(S.fock c.hbar).energy.P (Iic D) u, Q V⟫_ℂ‖ ≤
      3 * (C * (d+r/L)) * (‖u‖ * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  let w := d/r
  have hd₀ := zero_lt_one.trans_le hd
  have hw : 0 < w := div_pos hd₀ hr
  obtain ⟨M, hM⟩ := exists_nat_gt (D/w)
  have hMW : D < w*M := by simpa only [mul_comm] using (div_lt_iff₀ hw).mp hM
  let s := Finset.range M
  let J (j : ℕ) := wickVertexDyadic_energyBin w 0 D j
  let P j := E.P (J j)
  let U (j : ℕ) (x : H.E) : (idealColourEnergyPower S c).domain :=
    ⟨P j x, pulse_bin_domain S c hw j x⟩
  let edge (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1
  have hRow (i : ℕ) (_ : i ∈ s) : (s.filter (edge i)).card ≤ 3 := by
    simpa only [edge,and_comm] using wickVertexDyadic_energyBin_degree s i
  have hCol (j : ℕ) (_ : j ∈ s) : (s.filter (fun i => edge i j)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree s j
  have hSum (x : H.E) : ∑ j ∈ s, P j x = E.P (Iic D) x := by
    rw [wickVertexDyadic_nonnegativeWindow E (S.energyScale c.quantum).nonnegative]
    exact (wickVertexDyadic_energyBin_resolution E hw (le_refl 0) hMW x).1
  have hSumV : ∑ j ∈ s, U j v = V := by
    apply Subtype.ext
    rw [Submodule.coe_sum,hV]
    exact hSum v
  have hBound (x : H.E) : Real.sqrt (∑ j ∈ s, ‖P j x‖^2) ≤ ‖x‖ := by
    have he : (∑ j ∈ s, ‖P j x‖^2) = ‖E.P (Icc 0 D) x‖^2 :=
      (wickVertexDyadic_energyBin_resolution E hw (le_refl 0) hMW x).2
    rw [he,Real.sqrt_sq (norm_nonneg _)]
    exact (fromSpectral E).toEvents.contract measurableSet_Icc _
  have hZero (i j : ℕ) (hij : ¬edge i j) : ⟪P i u, Q (U j v)⟫_ℂ = 0 := by
    have hg {i j : ℕ} (hij : j+1 < i) (x y : H.E) :
        ⟪P i x, Q (U j y)⟫_ℂ = 0 :=
      pulse_bin_gap E hw ha hij (hTrans _ _ (pulse_bin_bound E j y)) x
    rcases not_and_or.mp hij with hi | hj
    · exact hg (lt_of_not_ge hi) u v
    · change ⟪(U i u : H.E), Q (U j v)⟫_ℂ = _
      rw [← hSym, ← inner_conj_symm]
      change starRingEnd ℂ ⟪P j v, Q (U i u)⟫_ℂ = _
      rw [hg (lt_of_not_ge hj), map_zero]
  have hBlock (j : ℕ) : ‖Q (U j v)‖ ≤ C*(d+r/L)*‖P j z‖ := by
    have hCut : E.P (Iic (d*(j+1:ℝ)/r)) (U j v) = (U j v : H.E) := by
      rw [show d*(j+1:ℝ)/r = w*(j+1:ℝ) by dsimp only [w]; ring]
      exact pulse_bin_bound E j v
    have hRatio : d*(j+1:ℝ) ≤ (d+r/L)*(1+L*(w*j)) := by
      have he : r/L*(L*(w*j)) = d*j := by dsimp only [w]; field_simp
      linarith [show 0 ≤ d * (L*(w*j)) by positivity, show 0 ≤ r/L by positivity]
    have hLow : (1+L*(w*j))*‖P j v‖ ≤ ‖P j z‖ :=
      pulse_bin_lower E hw hL ((pulse_scaled_energy_graph S c L 1 v z).mp hv) j
    calc
      _ ≤ C*(d*(j+1:ℝ))*‖P j v‖ :=
        hCap _ (one_le_mul_of_one_le_of_one_le hd (by simp)) _ hCut
      _ ≤ C*((d+r/L)*(1+L*(w*j)))*‖P j v‖ := by gcongr
      _ = C*(d+r/L)*((1+L*(w*j))*‖P j v‖) := by ring
      _ ≤ _ := by gcongr
  have hForm (i j : ℕ) : ‖⟪P i u, Q (U j v)⟫_ℂ‖ ≤ C*(d+r/L)*(‖P i u‖*‖P j z‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hBlock j) (norm_nonneg _)).trans_eq (by ring)
  change ‖⟪E.P (Iic D) u,Q V⟫_ℂ‖ ≤ _
  rw [← hSum,← hSumV, map_sum,sum_inner]
  simp_rw [inner_sum]
  apply (wickVertexDyadic_bandedSum s s edge 3
    (fun i hi => by convert hRow i hi using 1; rw [Finset.filter_congr_decidable])
    (fun j hj => by convert hCol j hj using 1; rw [Finset.filter_congr_decidable])
    (fun i j => ⟪P i u, Q (U j v)⟫_ℂ) (fun i => ‖P i u‖) (fun j => ‖P j z‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (by positivity : 0 ≤ C*(d+r/L))
    (fun i _ j _ => hZero i j) (fun i _ j _ _ => hForm i j)).trans
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hBound u) (hBound z) (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)

/-- A symmetric quadratic with finite transfer has the precise first
scaled graph price. The width d is in shell units. -/
theorem pulse_banded_graph
    (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (hQ : IdealColourGraphBound S c Q)
    {r d a C L : ℝ} (hr : 0 < r) (hd : 1 ≤ d) (ha : a < d/r) (hC : 0 ≤ C) (hL : 0 < L)
    (hSym : ∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ)
    (hTrans : ∀ t : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic t) v = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (t+a)) (Q v) = Q v)
    (hCap : ∀ t : ℝ, 1 ≤ t → ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic (t/r)) v = (v : H.E) → ‖Q v‖ ≤ C*t*‖(v : H.E)‖)
    (v : (idealColourEnergyPower S c).domain) {z : H.E}
    (hv : Graph ((S.fock (L*c.hbar)).energy.power 1) (v:H.E) z) :
    ‖Q v‖ ≤ 3 * (C * (d+r/L)) * ‖z‖ := by
  have hd₀ := zero_lt_one.trans_le hd
  by_cases h : Q v = 0
  · rw [h,norm_zero]
    positivity
  let E := (S.fock c.hbar).energy
  obtain ⟨V,hV,hLim⟩ := hQ.truncation (fun n => n) tendsto_natCast_atTop_atTop v
  have hInner : Tendsto (fun n : ℕ => ⟪E.P (Iic (n : ℝ)) (Q v), Q (V n)⟫_ℂ)
      atTop (𝓝 ⟪Q v,Q v⟫_ℂ) := (pulse_contact_truncation E (fun n => n)
    tendsto_natCast_atTop_atTop (Q v)).inner hLim
  have hNorm : ‖⟪Q v,Q v⟫_ℂ‖ ≤ 3 * (C * (d+r/L)) * (‖Q v‖ * ‖z‖) :=
    le_of_tendsto hInner.norm (Eventually.of_forall fun n =>
      pulse_cap_form Q hr hd ha hC hL hSym hTrans hCap hv _ _ (hV n) (Q v))
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hNorm
  change ‖((‖Q v‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hNorm
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),pow_two] at hNorm
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  exact hNorm.trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation

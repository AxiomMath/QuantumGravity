import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWidthCommutator
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport

/-! The actual radial width in the upper insertion gives an inverse-count
price for the energy commutator of its total radial carrier. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock Boson Recognition Scattering QG.Spectral Set
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {M : RadialDelay.UpperMesh} {width : ℕ → Option ℝ}

private theorem upperWidth_count_price (d : RadialDelay.Design c M) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ n, d.d n ≤ K * ((1 + (n : ℝ)) ^ j)⁻¹ := by
  let g := fun n : ℕ => (1 + (n : ℝ)) ^ j * Real.exp (-Real.log 2 * n)
  have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Tendsto g atTop (nhds 0) := by
    have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (ht.const_mul_atTop hlog)).const_mul (Real.exp (Real.log 2) / Real.log 2 ^ j))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [] with n
    dsimp only [g, Function.comp_apply]
    rw [mul_pow, show -(Real.log 2 * (1 + (n : ℝ))) = -Real.log 2 - Real.log 2 * n by ring,
      sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    field_simp
  obtain ⟨K, hK⟩ := hg.bddAbove_range
  let C := max K 0
  refine ⟨C, le_max_right _ _, fun n => ?_⟩
  have h := (hK (Set.mem_range_self n)).trans (le_max_left K 0)
  have he : Real.exp (-Real.log 2 * n) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), neg_mul, mul_neg]
  have hp : 0 < (1 + (n : ℝ)) ^ j := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  change (1+(n : ℝ))^j * Real.exp (-Real.log 2 * n) ≤ C at h
  rw [he, mul_comm] at h
  exact (mul_le_mul_of_nonneg_right (d.d_bounds n).2 hp.le).trans h

set_option maxHeartbeats 650000 in
/-- Keep the exact width of the original occupation sector. -/
private theorem upperCarrier_width_sector
    (T : Carrier x ϑ width) (hscreen : OccupationRadialRestScreen x ϑ width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    {v w y : x.H.E} (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 1)) v w)
    (hy : Graph (x.F.energy.mult (radialFockEnergySymbol 0 1)) (T.op v) y) (n : ℕ) :
    let u := y - T.op w
    (sectorInner (x.F.wave n u) (x.F.wave n u)).re ≤
      (radialEnergyCommuteSchurBound (width n) B 1)^2 *
        (sectorInner (x.F.wave n w) (x.F.wave n w)).re := by
  intro u
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact rareReturn_radialRelativeCommutator_sector T hscreen hB hcut le_rfl 1 hw hy m
  · let S := fockCoordinates x.F
    have hwave := (fock_energy_graph_wave x.F (radialFockEnergySymbol_measurable 0 1) _ _).mp hy n
    have hneg := S.wave_smul n (-1 : ℂ) (T.op w)
    rw [neg_one_smul] at hneg
    have hz : x.F.wave n u =ᵐ[volume] 0 := by
      filter_upwards [hwave, T.wave_small (Nat.lt_of_not_ge hn) v,
        T.wave_small (Nat.lt_of_not_ge hn) w, S.wave_add n y (-T.op w), hneg]
        with k hwave hv hw hadd hneg
      change x.F.wave n (y - T.op w) k = 0
      dsimp [S, fockCoordinates] at hadd hneg
      rw [sub_eq_add_neg, hadd, hwave, hv, hneg, hw]
      simp
    rw [Boson.sectorInner_congr hz hz]
    have hz' : (sectorInner (0 : Sector n) 0).re = 0 := by simp [sectorInner]
    rw [hz']
    exact mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg _)

private theorem upperCarrier_number_read
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j n : ℕ) (v : x.H.E) :
    let z := closingInverseNumber S c.hbar j v
    (sectorInner (x.F.wave n z) (x.F.wave n z)).re =
      (((1+(n : ℝ))^j)⁻¹)^2 * (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  intro z
  have h := (S.number_graph (hbar := c.hbar) (closingInverseNumberSymbol_borel j).1 v z).mp
    (graphBounded (S.fock c.hbar).number (closingInverseNumberSymbol_borel j) v) n
  rw [hF]
  change (sectorInner (S.wave n z) (S.wave n z)).re = _ *
    (sectorInner (S.wave n v) (S.wave n v)).re
  rw [sectorInner_congr h h]
  change (sectorInner (closingInverseNumberSymbol j n • S.wave n v)
    (closingInverseNumberSymbol j n • S.wave n v)).re = _
  rw [sector_smul_left, sector_smul_right]
  simp only [closingInverseNumberSymbol,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, pow_two, mul_assoc]
  rw [abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]

set_option maxHeartbeats 1000000 in
/-- The energy commutator of the prescribed upper radial carrier costs
any inverse power of the original incident number, on the maximal
energy graph. The right hand side contains the actual energy image. -/
theorem rareReturn_outgoing_upper_carrier_width
    (d : RadialDelay.Design c M) (T : Carrier x ϑ (fun n => some (d.d n)))
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {v w : x.H.E}, Graph x.F.energy.operator v w →
      ∃ y, Graph x.F.energy.operator (T.op v) y ∧
        ‖y - T.op w‖ ≤ C * ‖closingInverseNumber S c.hbar j w‖ := by
  obtain ⟨K, hK, hd⟩ := upperWidth_count_price d j
  obtain ⟨B, hB'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ϑ.smooth 1).continuous.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB' 0 (by norm_num))
  have hB (t : ℝ) : |ϑ.value t| ≤ B := by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · exact hB' t ht
    · have hz : ϑ.value t = 0 := by
        by_contra hne
        exact ht (Set.Ioo_subset_Icc_self (ϑ.support (subset_closure hne)))
      simpa only [hz, abs_zero] using hB₀
  let C := 2 * radialEnergyCommuteEntryBound B 1 * K
  have hC : 0 ≤ C := by dsimp only [C]; positivity [radialEnergyCommuteEntryBound_nonneg hB₀ 1]
  have hEq : radialFockEnergySymbol 0 1 = freq := by ext e; simp [radialFockEnergySymbol, freq]
  refine ⟨C, hC, ?_⟩
  intro v w hw
  have hw' : Graph (x.F.energy.mult (radialFockEnergySymbol 0 1)) v w := by rw [hEq]; exact hw
  have hscr := occupationRadialCarrier_restScreen x ϑ (fun n => some (d.d n))
  obtain ⟨y, hy, -⟩ := occupationRadial_energy_graph T hscr hB₀ hB le_rfl 1 hw'
  have hy' : Graph x.F.energy.operator (T.op v) y := by rwa [hEq] at hy
  refine ⟨y, hy', ?_⟩
  let z := closingInverseNumber S c.hbar j w
  have hsector (n : ℕ) :
      (sectorInner (x.F.wave n (y - T.op w)) (x.F.wave n (y - T.op w))).re ≤
        C^2 * (sectorInner (x.F.wave n z) (x.F.wave n z)).re := by
    have h := upperCarrier_width_sector T hscr hB₀ hB hw' hy n
    rw [upperCarrier_number_read S hF]
    refine h.trans ?_
    rw [← mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sectorInner_diag_nonneg _)
    apply pow_le_pow_left₀ (radialEnergyCommuteSchurBound_nonneg (T.widthValid n) hB₀ 1) _ 2
    dsimp [radialEnergyCommuteSchurBound, C]
    calc
      _ = (2 * radialEnergyCommuteEntryBound B 1) * d.d n := by ring
      _ ≤ (2 * radialEnergyCommuteEntryBound B 1) * (K * ((1+(n : ℝ))^j)⁻¹) :=
        mul_le_mul_of_nonneg_left (hd n)
          (mul_nonneg (by norm_num) (radialEnergyCommuteEntryBound_nonneg hB₀ 1))
      _ = _ := by ring
  have hu := fock_sector_diagonal_hasSum x.F (y - T.op w)
  have hz := (fock_sector_diagonal_hasSum x.F z).mul_left (C ^ 2)
  have hsq := hu.summable.tsum_le_tsum hsector hz.summable
  rw [hu.tsum_eq, hz.tsum_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private theorem upperCarrier_inverse_energy_graph
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j : ℕ)
    {v y : x.H.E} (hy : Graph x.F.energy.operator v y) :
    Graph x.F.energy.operator (closingInverseNumber S c.hbar j v)
      (closingInverseNumber S c.hbar j y) := by
  let G := closingInverseNumber S c.hbar j
  have hr (z : x.H.E) (n : ℕ) :=
    (S.number_graph (hbar := c.hbar) (closingInverseNumberSymbol_borel j).1 z (G z)).mp
      (graphBounded (S.fock c.hbar).number (closingInverseNumberSymbol_borel j) z) n
  have hy' : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  rw [hF]
  change Graph ((S.fock c.hbar).energy.mult freq) (G v) (G y)
  apply (S.energy_graph freqMeas _ _).mpr
  intro n
  filter_upwards [hr v n, hr y n, (S.energy_graph freqMeas _ _).mp hy' n] with k hv hz he
  rw [hv, hz, he, smul_smul, smul_smul, mul_comm]

private theorem upperCarrier_inverse_cell
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j i : ℕ) (v : x.H.E) :
    closingInverseNumber S c.hbar j (cellProjection x M i v) =
      cellProjection x M i (closingInverseNumber S c.hbar j v) := by
  let U := UpperClock.cellEvent c M i
  have hU := cellEvent_measurable c M i
  change closingInverseNumber S c.hbar j (x.F.energy.P U v) =
    x.F.energy.P U (closingInverseNumber S c.hbar j v)
  rw [hF]
  change (ShellObservable.number.spectral S).bounded (closingInverseNumberSymbol j)
      ((S.fock c.hbar).energy.P U v) = _
  unfold closingInverseNumber
  rw [← boundedInd _ hU,
    wickVertexDyadic_energyShell_commute S c.hbar ShellObservable.number
      (closingInverseNumberSymbol_borel j) (indBB hU), boundedInd _ hU]
  rfl

set_option maxHeartbeats 850000 in
/-- The cell compression of the radial carrier has the same rapid
incident-number price, with one power of its physical energy ceiling. -/
theorem rareReturn_outgoing_upper_cell_carrier_width
    (d : RadialDelay.Design c M) (T : Carrier x ϑ (fun n => some (d.d n)))
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : ℕ) {v y : x.H.E}, Graph x.F.energy.operator v y →
      ∃ e, Graph x.F.energy.operator (UpperClock.cellRadial (M := M) T i v)
        (UpperClock.cellRadial (M := M) T i y + e) ∧
        ‖e‖ ≤ C * (c.mass * M.edge (i+1)) * ‖closingInverseNumber S c.hbar j v‖ := by
  obtain ⟨C, hC, hCarrier⟩ := rareReturn_outgoing_upper_carrier_width d T S hF j
  refine ⟨C, hC, ?_⟩
  intro i v y hy
  let U := UpperClock.cellEvent c M i
  let P := cellProjection x M i
  let G := closingInverseNumber S c.hbar j
  let a := c.mass * M.edge (i+1)
  have hU := cellEvent_measurable c M i
  have hP (z : x.H.E) : ‖P z‖ ≤ ‖z‖ := reached_projection_contract _ hU z
  have hyP : Graph x.F.energy.operator (P v) (P y) := projectionGraph hU freqMeas hy
  obtain ⟨z, hz, hErr⟩ := hCarrier hyP
  have hzP : Graph x.F.energy.operator (P (T.op (P v))) (P z) := projectionGraph hU freqMeas hz
  let e := P (z - T.op (P y))
  have he : UpperClock.cellRadial (M := M) T i y + e = P z := by
    change P (T.op (P y)) + P (z - T.op (P y)) = P z
    rw [← map_add, add_sub_cancel]
  refine ⟨e, he ▸ hzP, ?_⟩
  have hyG := upperCarrier_inverse_energy_graph S hF j hyP
  have hG : G (P v) = P (G v) := upperCarrier_inverse_cell S hF j i v
  have ha : 0 ≤ a := (mul_pos (planck_pos c)
    (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le (i+1))))).le
  have hLaw : ∀ᵐ r ∂x.F.energy.law (G (P v)), r ∈ U := by
    rw [hG]
    change ∀ᵐ r ∂x.F.energy.law (x.F.energy.P U (G v)), r ∈ U
    rw [projLaw x.F.energy hU]
    exact ae_restrict_mem hU
  obtain ⟨y', hy', hY⟩ := graphOfDomination freqMeas bbOne.1 (graphOne x.F.energy (G (P v))) ha (by
    filter_upwards [hLaw] with r hr
    change r ∈ UpperClock.cellEvent c M i at hr
    rw [UpperClock.cellEvent_eq_Ico] at hr
    change ‖(r : ℂ)‖ ≤ a * ‖(1 : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one,
      abs_of_nonneg ((mul_pos (planck_pos c)
        (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le i)))).le.trans hr.1)]
    exact hr.2.le)
  rw [graphUnique hy' hyG] at hY
  calc
    ‖e‖ ≤ ‖z - T.op (P y)‖ := hP _
    _ ≤ C * ‖G (P y)‖ := hErr
    _ ≤ C * (a * ‖G (P v)‖) := mul_le_mul_of_nonneg_left hY hC
    _ ≤ C * a * ‖G v‖ := by
      rw [hG, mul_assoc C a]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP (G v)) ha) hC

end QG.Scalar.Fields

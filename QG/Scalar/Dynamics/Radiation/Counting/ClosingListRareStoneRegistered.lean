import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStonePrices

/-! The actual registered wait transmits the polynomial Stone-row price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private graphBound_free_rare graphBound_add_rare graphBound_smul_rare
  graphBound_zero_rare graphBound_radius_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

private theorem closingList_stoneWait_carry {f : Factors x} (hf : Assigned x f) {p : ℝ} (hp : 0 ≤ p) :
    ∃ k ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (T : ℝ) {v z : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm v) z →
      x.F.energy.graphBound p (x.J.symm (x.wait T v)) (C*‖z‖) := by
  let U := x.J.trans x.energyMap
  obtain ⟨m, D, hm, hD, hInv⟩ := hf.2.2.2.2 p hp
  obtain ⟨k, C, hk, hC, hFwd⟩ := hf.2.2.2.1 m hm
  refine ⟨k, hk, D*C, mul_nonneg hD.le hC.le, fun T {v z} hz => ?_⟩
  have hForward := closing_apply_graphControl hFwd hz
  change x.F.energy.graphBound m (U (x.J.symm v)) (C*‖z‖) at hForward
  change x.F.energy.graphBound m (x.energyMap (x.J (x.J.symm v))) (C*‖z‖) at hForward
  rw [LinearIsometryEquiv.apply_symm_apply] at hForward
  obtain ⟨u, hu, huN⟩ := graphBound_free_rare T hForward
  rw [← energyMap_wait] at hu
  obtain ⟨y, hy, hyN⟩ := closing_apply_graphControl hInv hu
  change Graph (x.F.energy.power p) (x.J.symm (x.energyMap.symm (x.energyMap (x.wait T v)))) y at hy
  rw [LinearIsometryEquiv.symm_apply_apply] at hy
  exact ⟨y, hy, (hyN.trans (mul_le_mul_of_nonneg_left huN hD.le)).trans_eq (by ring)⟩

private theorem closingList_cutCap_graph {v : x.H.E} (hv : boundedEnergy x 1 v) {p : ℝ} (hp : 0 ≤ p) :
    x.F.energy.graphBound p v (2^p*‖v‖) := by
  have h := response_projection_supported (x := x) x.F.energy (measurableSet_Iic (a := (1 : ℝ))) v
  rw [show x.F.energy.P (Iic (1 : ℝ)) v = v from hv] at h
  simpa only [one_add_one_eq_two] using positivePower_of_upper_support x.F.energy
    (freeOrbit x.F c.quantum).positive hp zero_le_one h

/-- For each fixed scalar closing history the actual Stone-row price is
O(L^(7/2)); each waited first variation has all fixed cut graphs O(L^(7/4)). -/
theorem closingList_registered_stoneRows (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (hf : Assigned x f)
    (d : History) (hAnn : ∀ e ∈ d, Annular (amplitude c.hbar e.1)) (hScalar : scalarList c d)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ D ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∃ v K,
      ClosingListStoneRows w L d v K ∧ K ≤ D*L^(7/2 : ℝ) ∧
      x.F.energy.graphBound p (x.J.symm v) (C*L^(7/4 : ℝ)) := by
  induction d using List.reverseRecOn generalizing p with
  | nil =>
    refine ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun L => ⟨0, 0, .nil, ?_, ?_⟩⟩
    · rw [zero_mul]
    · rw [map_zero, zero_mul]
      exact graphBound_zero_rare p le_rfl
  | @append_singleton d e ih =>
    let z := e.1
    let T := e.2
    have he : e ∈ d ++ [e] := List.mem_append_right d (by simp)
    have hz := hAnn e he
    have hzS := hScalar e he
    obtain ⟨k, _, W, hW, hWait⟩ := closingList_stoneWait_carry hf hp
    let s := max 1 k
    have hs : 0 ≤ s := zero_le_one.trans (le_max_left _ _)
    obtain ⟨D, hD, C, hC, hPrev⟩ := ih
      (fun a ha => hAnn a (List.mem_append_left [e] ha))
      (fun a ha => hScalar a (List.mem_append_left [e] ha)) s hs
    obtain ⟨J, hJ, hPrice⟩ := closingList_scaledStone_price w A S B hx hF z
    have hOpening := closingList_scalarVacuumStone_cap w A S B hx hF hf z hz hzS
    refine ⟨D+J*J+J*C, by positivity, W*(C+2^s*J), by positivity, ?_⟩
    filter_upwards [hPrev, hOpening, eventually_ge_atTop (1 : ℝ)] with L hPrev hOpening hL
    obtain ⟨v, K, hRows, hK, hv⟩ := hPrev
    obtain ⟨y, hy, hyCap⟩ := hOpening
    have hE := (freeOrbit x.F c.quantum).positive
    obtain ⟨vE, hvE, hvEN⟩ := hv
    have hVac : Graph (x.F.energy.power 1) (x.J.symm x.o) x.o := by
      rw [show x.J.symm x.o = x.o from x.J.symm_apply_eq.mpr (fieldMap_preserves_vacuum hf).symm]
      exact vacuum_power x 1
    obtain ⟨y', hy', hyN⟩ := hPrice hL hVac
    rw [graphUnique hy' hy, vacuum_norm, mul_one] at hyN
    have hyS := closingList_cutCap_graph hyCap hs
    rw [LinearIsometryEquiv.norm_map] at hyS
    obtain ⟨yE, hyE, hyEN⟩ := hyS
    have hY : ‖yE‖ ≤ (2^s*J)*L^(7/4 : ℝ) :=
      hyEN.trans ((mul_le_mul_of_nonneg_left hyN (by positivity)).trans_eq (by ring))
    obtain ⟨yv, hyv, hyvN⟩ := closingList_cutCap_graph hyCap zero_le_one
    obtain ⟨vv, hvv, hvvN⟩ := powerMono hE (le_max_left 1 k) hvE
    obtain ⟨z₀, hz₀, hz₀N⟩ := hPrice hL hyv
    obtain ⟨z₁, hz₁, hz₁N⟩ := hPrice hL hvv
    let v' := x.wait (L*T) (v+Complex.I • y)
    refine ⟨v', K+‖z₀‖/2+‖z₁‖, ?_, ?_, ?_⟩
    · cases e
      exact ClosingListStoneRows.snoc z T hRows hy hz₀ hz₁
    · have hL₀ := zero_lt_one.trans_le hL
      have hPow : L^(7/4 : ℝ)*L^(7/4 : ℝ) = L^(7/2 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      have hYv : ‖yv‖ ≤ 2*(J*L^(7/4 : ℝ)) := by
        rw [Real.rpow_one, LinearIsometryEquiv.norm_map] at hyvN
        exact hyvN.trans (mul_le_mul_of_nonneg_left hyN (by norm_num))
      have hZ₀ : ‖z₀‖/2 ≤ J*J*L^(7/2 : ℝ) := by
        have h := hz₀N.trans (mul_le_mul_of_nonneg_left hYv (by positivity : 0 ≤ J*L^(7/4 : ℝ)))
        have he : (J*L^(7/4 : ℝ))*(2*(J*L^(7/4 : ℝ))) = 2*(J*J)*(L^(7/2 : ℝ)) := by
          rw [← hPow]; ring
        rw [he] at h
        linarith
      have hZ₁ : ‖z₁‖ ≤ J*C*L^(7/2 : ℝ) := by
        refine (hz₁N.trans (mul_le_mul_of_nonneg_left (hvvN.trans hvEN) (by positivity))).trans_eq ?_
        rw [← hPow]
        ring
      exact (add_le_add (add_le_add hK hZ₀) hZ₁).trans_eq (by ring)
    · have hInputs := graphBound_add_rare (x := x) (show x.F.energy.graphBound s (x.J.symm v)
          (C*L^(7/4 : ℝ)) from ⟨vE, hvE, hvEN⟩)
        (graphBound_smul_rare (x := x) Complex.I (show x.F.energy.graphBound s (x.J.symm y)
          ((2^s*J)*L^(7/4 : ℝ)) from ⟨yE, hyE, hY⟩))
      rw [Complex.norm_I, one_mul, ← map_smul, ← map_add, ← add_mul] at hInputs
      obtain ⟨z', hz', hz'N⟩ := hInputs
      obtain ⟨z'', hz'', hz''N⟩ := powerMono hE (le_max_right 1 k) hz'
      exact graphBound_radius_rare (hWait (L*T) hz'')
        ((mul_le_mul_of_nonneg_left (hz''N.trans hz'N) hW).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation

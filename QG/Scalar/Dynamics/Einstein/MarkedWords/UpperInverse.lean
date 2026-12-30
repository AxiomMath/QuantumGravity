import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperMixed

/-! Transfer of the inverse mixed graph to the exact upper signed wait. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private ResponseCutMixedBound.mono from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false

/-- The installed inverse identification prices the mixed cut graph from
the ordinary spectral graph of order `23/15`. -/
def ResponseInverseMixed {c : Constants} (x : Realized c) (S : Sectors x.H) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ v y, Graph (x.F.energy.power (23/15)) v y →
    ResponseCutMixedBound x S (x.energyMap.symm v) (K * ‖y‖)

variable {c : Constants} {x : Realized c}

/-- Omission of the lower radial pair costs only the entering norm.
This applies after synthesis of the retained terms too. -/
theorem response_upper_transfer (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Packets x} {collision : CollisionData} {f : Factors x} (h : Assigned x f)
    (R : QG.Canonical.RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false) :
    ∃ K ≥ (1 : ℝ), ∀ (t : ℝ) (v : x.H.E) {M : ℝ},
      ResponseCutMixedBound x S (x.J ((x.J.trans x.energyMap).symm (x.F.free t v))) M →
      let W := (x.J.trans x.energyMap).symm.trans (response_wait_without_lower R t)
      ResponseCutMixedBound x S (x.J (W v)) (K*M) := by
  have hComparison : ∃ J > (0 : ℝ), ∀ (t : ℝ) (w : x.H.E), x.F.energy.graphBound 1
      (x.J.symm (x.wait t (x.J w)) - response_wait_without_lower R t w) (J * ‖w‖) := by
    have hFree (t : ℝ) (w : x.H.E) : lowerClock_freeUnitary x t w = x.F.free t w := rfl
    simpa only [response_wait_without_lower, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_trans, hFree] using
        response_assigned_wait_lower_difference_of_end_graphs h R hEnd (a := 1) zero_le_one
  obtain ⟨J, hJ, hLower⟩ := hComparison
  let B := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1 + B*J, le_add_of_nonneg_right (mul_nonneg hB hJ.le), ?_⟩
  intro t v M hv W
  have hvN : ‖v‖ ≤ M := by
    simpa only [LinearIsometryEquiv.norm_map,free_norm (x := x)] using hv.norm_le
  obtain ⟨z, a, hz, ha, hN⟩ := hv
  let T := x.J.trans x.energyMap
  rw [x.J.symm_apply_apply] at hz ha
  have hFull : x.J.symm (x.wait t (x.J (T.symm v))) = T.symm (x.F.free t v) := by
    rw [response_cut_wait_spectral, ← show T = x.J.trans x.energyMap from rfl, T.apply_symm_apply]
  obtain ⟨e, he, heN⟩ := hLower t (T.symm v)
  have hPower : x.F.energy.power 1 = (S.fock c.hbar).energy.power 1 := by rw [hF]
  rw [hFull, hPower] at he
  rw [T.symm.norm_map] at heN
  have hError : Graph ((S.fock c.hbar).energy.power 1) (W v - T.symm (x.F.free t v)) (-e) := by
    rw [← neg_sub (T.symm (x.F.free t v)) (W v)]
    exact graphMem.mpr (((S.fock c.hbar).energy.power 1).graph.neg_mem (graphMem.mp he))
  have hErrorN : ‖-e‖ ≤ J * M := by
    rw [norm_neg]
    exact heN.trans (mul_le_mul_of_nonneg_left hvN hJ.le)
  obtain ⟨z', a', hz', ha', hN'⟩ := response_raised_moment_add_error S c.quantum hz ha hError
  refine ⟨z', a', by simpa only [x.J.symm_apply_apply] using hz',
    by simpa only [x.J.symm_apply_apply] using ha', hN'.trans ?_⟩
  calc
    _ ≤ M + B * (J * M) := add_le_add hN (mul_le_mul_of_nonneg_left hErrorN hB)
    _ = _ := by ring

/-- A signed free flight preserves the entering spectral graph value's norm. -/
theorem response_upper_inverse_mixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Packets x} {collision : CollisionData} {f : Factors x} (h : Assigned x f)
    (R : QG.Canonical.RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    (hInv : ResponseInverseMixed x S) :
    ∃ K ≥ (0 : ℝ), ∀ (t : ℝ) (v : x.H.E) {M : ℝ}, x.F.energy.graphBound (23/15) v M →
      let W := (x.J.trans x.energyMap).symm.trans (response_wait_without_lower R t)
      ResponseCutMixedBound x S (x.J (W v)) (K*M) := by
  obtain ⟨K,hK,hInverse⟩ := hInv
  obtain ⟨C,hC,transfer⟩ := response_upper_transfer S hF h R hEnd
  refine ⟨C*K,mul_nonneg (zero_le_one.trans hC) hK,?_⟩
  intro t v M hv W
  obtain ⟨y, hy, hyN⟩ := hv
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph (23/15) t hy
  rw [mul_assoc]
  apply transfer
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact ResponseCutMixedBound.mono (hInverse _ _ hFree)
    (mul_le_mul_of_nonneg_left (hFreeN.le.trans hyN) hK)

end QG.Scalar.Fields

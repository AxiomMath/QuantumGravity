import QG.Scalar.Integration.Calibration.CalibrationReadFrameBudget

/-! Transfer a polynomial cut-Weyl estimate at the assigned order to both
exact pulled energy columns. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The graph order depends only on the controlled product. Both the
full registered map and its three principal factors satisfy this bound. -/
theorem calibrationControlled_powerOrder (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U) :
    ∃ m : ℕ, 0 < m ∧ ∃ A > (0 : ℝ), ∀ {v w : x.H.E},
      Graph (x.F.energy.power m) v w →
      x.F.energy.graphBound 1 (U v) (A * ‖w‖) := by
  obtain ⟨q, A, _, hA, hFit⟩ := hU 1 zero_le_one
  obtain ⟨j, hj⟩ := exists_nat_ge q
  refine ⟨j + 1, Nat.succ_pos j, A, hA, fun {v w} hw => ?_⟩
  have hq : q ≤ ((j + 1 : ℕ) : ℝ) := hj.trans (Nat.cast_le.mpr (Nat.le_succ j))
  obtain ⟨u, hu, hn⟩ := powerMono (freeOrbit x.F c.quantum).positive hq hw
  obtain ⟨y, hy, hN⟩ := hFit ⟨v, hu.choose⟩
  rw [hu.choose_spec] at hN
  exact ⟨y, hy, hN.trans (mul_le_mul_of_nonneg_left hn hA.le)⟩

/-- The installed fit determines a single integer input order for the
first shifted output graph, independent of the receiver date and radius. -/
theorem calibrationAssigned_powerOrder {factors : Factors x} (hAssigned : Assigned x factors) :
    ∃ m : ℕ, 0 < m ∧ ∃ A > (0 : ℝ), ∀ {v w : x.H.E},
      Graph (x.F.energy.power m) v w →
      x.F.energy.graphBound 1 (x.energyMap (x.J v)) (A * ‖w‖) :=
  calibrationControlled_powerOrder (x.J.trans x.energyMap) hAssigned.2.2.2.1

set_option maxHeartbeats 1000000 in
/-- Once the original recentering and the two physical cut Weyls have graph
bounds at the selected order, the fit contributes one common constant. -/
theorem calibrationReadFrames_pulledPair_of_cutBounds
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {m : ℕ} {A C K : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hFit : ∀ {v w : x.H.E}, Graph (x.F.energy.power m) v w →
      x.F.energy.graphBound 1 (x.energyMap (x.J v)) (A * ‖w‖))
    (ρ : State x.H) (u : lp (fun _ : ℕ => x.H.E) 2)
    (hu : ∀ j, Graph (x.F.energy.power m) (ρ.vec j) (u j))
    (f b s : Amp)
    (hRecenter : ∀ {v w : x.H.E}, Graph (x.F.energy.power m) v w →
      x.F.energy.graphBound m (x.F.D s v) (C * ‖w‖))
    (hCut : ∀ g ∈ ({f, f + b} : Set Amp), ∀ {v w : x.H.E},
      Graph (x.F.energy.power m) v w → x.F.energy.graphBound m (E.W S B g v) (K * ‖w‖)) :
    ∃ before after : lp (fun _ : ℕ => x.H.E) 2,
      (∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B f s (ρ.vec j))
        (calibrationReadFrame E S B f s (before j))) ∧
      (∀ j, Graph x.F.energy.operator (calibrationReadFrame E S B (f + b) s (ρ.vec j))
        (calibrationReadFrame E S B (f + b) s (after j))) ∧
      ‖before‖ ≤ 1 + A * K * C * ‖u‖ ∧ ‖after‖ ≤ 1 + A * K * C * ‖u‖ := by
  have hMul : 0 ≤ A * K * C := mul_nonneg (mul_nonneg hA hK) hC
  have hRead (g : Amp) (hg : g ∈ ({f, f + b} : Set Amp)) :
      ∀ {v w : x.H.E}, Graph (x.F.energy.power m) v w →
        x.F.energy.graphBound 1 (calibrationReadFrame E S B g s v) (A * K * C * ‖w‖) := by
    intro v w hw
    obtain ⟨r, hr, hR⟩ := hRecenter hw
    obtain ⟨z, hz, hZ⟩ := hCut g hg hr
    obtain ⟨y, hy, hY⟩ := hFit hz
    refine ⟨y, hy, ?_⟩
    calc
      _ ≤ A * ‖z‖ := hY
      _ ≤ A * (K * (C * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_left hR hK)) hA
      _ = _ := by ring
  obtain ⟨before, hBefore, hBeforeNorm⟩ := state_pulledOperator_lp_of_powerBound
    (calibrationReadFrame E S B f s) ρ hMul u hu (hRead f (by simp))
  obtain ⟨after, hAfter, hAfterNorm⟩ := state_pulledOperator_lp_of_powerBound
    (calibrationReadFrame E S B (f + b) s) ρ hMul u hu (hRead (f + b) (by simp))
  exact ⟨before, after, hBefore, hAfter, hBeforeNorm, hAfterNorm⟩

/-- Polynomial graph coefficients give the signed graph budget required by
the ordinary occupation tail estimate. -/
theorem calibrationPulledDifference_poly {H : Hilbert}
    (before after : lp (fun _ : ℕ => H.E) 2) {R A K C D : ℝ}
    (hR : 1 ≤ R) (m : ℕ)
    (hBefore : ‖before‖ ≤ 1 + A * (K * R ^ m) * C * D)
    (hAfter : ‖after‖ ≤ 1 + A * (K * R ^ m) * C * D) :
    ‖after - before‖ ≤ (2 + 2 * A * K * C * D) * R ^ m := by
  calc
    _ ≤ ‖after‖ + ‖before‖ := norm_sub_le _ _
    _ ≤ (1 + A * (K * R ^ m) * C * D) + (1 + A * (K * R ^ m) * C * D) :=
      add_le_add hAfter hBefore
    _ = 2 + (2 * A * K * C * D) * R ^ m := by ring
    _ ≤ 2 * R ^ m + (2 * A * K * C * D) * R ^ m :=
      add_le_add_left (le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 by norm_num)
        (one_le_pow₀ hR : 1 ≤ R ^ m)) _
    _ = _ := by ring

end QG.Scalar.Integration

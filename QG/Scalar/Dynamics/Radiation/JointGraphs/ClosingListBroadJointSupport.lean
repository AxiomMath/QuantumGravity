import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! Support and domain of the joint energy and number cutoff. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

/-- The joint cap imposes the same free-energy cap and preserves
each free-energy power graph. -/
theorem broad_joint_support {c : Constants} (S : Sectors H) (n : ℕ) :
    let E := (S.fock c.hbar).energy
    let J := S.jointEnergy c.hbar 1
    let P := J.P (Iic (n : ℝ))
    (∀ v, E.P (Iic (n : ℝ)) (P v) = P v) ∧
      ∀ (m : ℕ) {v y}, Graph (E.power m) v y → Graph (E.power m) (P v) (P y) := by
  intro E J P
  constructor
  · intro v
    have hFix : P (P v) = P v := by
      change (J.P (Iic (n : ℝ)) * J.P (Iic (n : ℝ))) v = P v
      rw [← J.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    simpa only [div_one] using newton_cubic_joint_free_cap S
      (h := c.hbar) (L := 1) (b := (n : ℝ)) zero_lt_one
      (by simpa only [one_mul] using hFix)
  · intro m v y h
    have hWave := S.energy_graph (hbar := c.hbar) (powerMeas m)
    apply (hWave (P v) (P y)).mpr
    intro j
    filter_upwards [(hWave v y).mp h j,
      (shellEnergy c.hbar 1).spectral_event S (Iic (n : ℝ)) measurableSet_Iic j v,
      (shellEnergy c.hbar 1).spectral_event S (Iic (n : ℝ)) measurableSet_Iic j y]
      with k hk hv hy
    change S.wave j (P v) k = _ at hv
    change S.wave j (P y) k = _ at hy
    rw [hy, hv, hk]
    split <;> simp only [smul_zero]

/-- The common domain of the joint powers is the intersection of the
common domains of the free-energy and number powers. -/
theorem broad_joint_core_iff (S : Sectors H) (c : Constants) (u : H.E) :
    u ∈ movingEnergyCore (S.jointEnergy c.hbar 1) ↔
      u ∈ movingEnergyCore (S.fock c.hbar).energy ∧
      u ∈ movingEnergyCore (S.fock c.hbar).number := by
  constructor
  · intro hu
    have hMarginals (m : ℕ) :
        u ∈ ((S.fock c.hbar).energy.power m).domain ∧
          u ∈ ((S.fock c.hbar).number.power m).domain := by
      obtain ⟨⟨_, hn, _⟩, _, he, _⟩ := QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg m)
        (movingCorePower_graph (S.jointEnergy c.hbar 1) m ⟨u, hu⟩)
      exact ⟨he.1, hn.1⟩
    exact ⟨(Submodule.mem_iInf _).mpr fun m => (hMarginals m).1,
      (Submodule.mem_iInf _).mpr fun m => (hMarginals m).2⟩
  · rintro ⟨he, hn⟩
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨_, hGraph, _⟩ := rareReturn_incident_joint_of_marginal_graphs S c.quantum m
      (movingCorePower_graph (S.fock c.hbar).energy m ⟨u, he⟩)
      (movingCorePower_graph (S.fock c.hbar).number m ⟨u, hn⟩)
    exact hGraph.1

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetVelocity
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSoftArc

/-! The retained middle shells are partitioned by the parity of their square block. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private broad_soft_retained from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSoftArc

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The near and far retained indices at initial depth zero. -/
def broadJetIndices (d : ℕ) (z : Bool) (l : ℝ) : Finset ℕ :=
  let h := opening_retained d 0 z l
  h.choose ∪ h.choose_spec.choose

theorem broad_jet_indices (d : ℕ) (z : Bool) {l : ℝ} (hl : 1 ≤ l) (i : ℕ) :
    i ∈ broadJetIndices d z l ↔ Nat.sqrt (d+i) % 2 = z.toNat ∧
      l^(98/100 : ℝ) ≤ r (d+i) ∧ r (d+i) ≤ l^32 := by
  have hm : r 0^(2/3 : ℝ) ≤ l^(98/100 : ℝ) := by
    simpa only [r, pow_zero, Real.one_rpow] using
      Real.one_le_rpow (x := l) (z := (98/100 : ℝ)) hl (by norm_num)
  exact (broad_soft_retained hl hm (opening_retained d 0 z l).choose_spec.choose_spec).2.2 i

/-- Adding the two parity velocities gives the rescaled cubic velocity
over the entire radial band. -/
theorem broad_jet_partition {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {l : ℝ} (hl : 1 ≤ l) {u : Amp} (hu : Amplitude u) :
    ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32) ∧
      broadJetVelocity C w (broadJetIndices w.d false l) l u +
        broadJetVelocity C w (broadJetIndices w.d true l) l u =
        l⁻¹ • middleSpeed C w I hl hu := by
  let I₀ := broadJetIndices w.d false l
  let I₁ := broadJetIndices w.d true l
  have h₀ (i : ℕ) : i ∈ I₀ ↔ Nat.sqrt (w.d+i) % 2 = 0 ∧
      l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32 :=
    broad_jet_indices w.d false hl i
  have h₁ (i : ℕ) : i ∈ I₁ ↔ Nat.sqrt (w.d+i) % 2 = 1 ∧
      l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32 :=
    broad_jet_indices w.d true hl i
  have hDisjoint : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ => by
    have hz := ((h₀ i).mp hi₀).1
    have ho := ((h₁ i).mp hi₁).1
    omega
  refine ⟨I₀ ∪ I₁, ?_, ?_⟩
  · intro i
    rw [Finset.mem_union, h₀ i, h₁ i]
    constructor
    · rintro (hi | hi) <;> exact hi.2
    · intro hi
      by_cases hz : Nat.sqrt (w.d+i) % 2 = 0
      · exact Or.inl ⟨hz, hi⟩
      · exact Or.inr ⟨by omega, hi⟩
  · change broadJetVelocity C w I₀ l u + broadJetVelocity C w I₁ l u =
      l⁻¹ • middleSpeed C w (I₀ ∪ I₁) hl hu
    rw [broad_jet_velocity_eq C w I₀ hl hu, broad_jet_velocity_eq C w I₁ hl hu, ← smul_add]
    simp only [middleSpeed, Finset.sum_union hDisjoint]

end QG.Scalar.Dynamics.Radiation

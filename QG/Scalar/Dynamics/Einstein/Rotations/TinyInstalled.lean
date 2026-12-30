import QG.Scalar.Dynamics.Einstein.Rotations.TinyPlacement
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRotation

/-! Free-energy graph bounds for the particle-cancelled installed map. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

set_option autoImplicit false

/-- In comoving coordinates the particle-cancelled map differs from the
forward splitting rotation by order `L⁻¹` and has a uniform graph bound. -/
theorem tiny_installed_graph {c : Constants} {x : Realized c} {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hWindow : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (Q : Unitary x.H x.H) (hQ : GraphControl x.F.energy Q)
    {d : ℝ} (hd : 0 < d) (hFix : ∀ v, boundedEnergy x d v → Q v = v)
    {f : Factors x} (h : Assigned x f) (hBounds : Canonical.FactorBounds f)
    (hReg : f.regular = Z.trans Q) {J : ℝ} (hJ : 0 < J) (hLow : NewtonLowSquare f S J)
    (m : ℕ) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power k) v z →
      let R := x.F.scaling L
      let U := x.J.trans f.particle.symm
      x.F.energy.graphBound m (R.symm (U (R v) - Z (R v))) (K/L * ‖z‖) ∧
      x.F.energy.graphBound m (R.symm (U (R v))) (K * ‖z‖) := by
  obtain ⟨kP, A, hA, hPlace⟩ := tiny_placement_difference S hF h hBounds hJ hLow m 1
  obtain ⟨kQ, B, hB, hOuter⟩ := tiny_regular_difference C ramp hρ hρ₀ hρ₁ windows hWindow
    hCap S hF Z hZ Q hQ hd hFix m 1
  obtain ⟨T, hT, hRotate⟩ := tiny_rotation_energy C ramp hρ hρ₀ hρ₁ windows hWindow hCap S hF Z hZ m
  let k := max kP (max kQ m)
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  refine ⟨k, A+B+T, add_nonneg (add_nonneg hA hB) hT, ?_⟩
  intro L hL v z hz R U
  obtain ⟨zP, hzP, hzPN⟩ := powerMono hE (Nat.cast_le.mpr (le_max_left kP (max kQ m))) hz
  obtain ⟨zQ, hzQ, hzQN⟩ := powerMono hE
    (Nat.cast_le.mpr ((le_max_left kQ m).trans (le_max_right kP (max kQ m)))) hz
  obtain ⟨zM, hzM, hzMN⟩ := powerMono hE
    (Nat.cast_le.mpr ((le_max_right kQ m).trans (le_max_right kP (max kQ m)))) hz
  obtain ⟨p, hp, hpN⟩ := hPlace hL hzP
  obtain ⟨q, hq, hqN⟩ := hOuter hL hzQ
  obtain ⟨t, ht, htN⟩ := hRotate hL hzM
  change Graph (E.power m) (R.symm (U (R v) - f.regular (R v))) p at hp
  change Graph (E.power m) (R.symm ((Z.trans Q) (R v) - Z (R v))) q at hq
  change Graph (E.power m) (R.symm (Z (R v))) t at ht
  rw [← hReg] at hq
  have hDiff : Graph (E.power m) (R.symm (U (R v) - Z (R v))) (p+q) := by
    rw [show R.symm (U (R v) - Z (R v)) =
      R.symm (U (R v) - f.regular (R v)) + R.symm (f.regular (R v) - Z (R v)) by
      rw [← map_add, sub_add_sub_cancel]]
    exact graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hp) (graphMem.mp hq))
  have hFull : Graph (E.power m) (R.symm (U (R v))) (p+q+t) := by
    rw [show R.symm (U (R v)) = R.symm (U (R v) - Z (R v)) + R.symm (Z (R v)) by
      rw [← map_add, sub_add_cancel]]
    exact graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hDiff) (graphMem.mp ht))
  simp only [pow_one] at hpN hqN
  have hL₀ := zero_lt_one.trans_le hL
  have hDiffN : ‖p+q‖ ≤ (A+B)/L * ‖z‖ := by
    calc
      _ ≤ ‖p‖ + ‖q‖ := norm_add_le _ _
      _ ≤ A/L * ‖zP‖ + B/L * ‖zQ‖ := add_le_add hpN hqN
      _ ≤ (A+B)/L * ‖z‖ := by
        rw [add_div, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hzPN (div_nonneg hA hL₀.le))
          (mul_le_mul_of_nonneg_left hzQN (div_nonneg hB hL₀.le))
  refine ⟨⟨p+q, hDiff, hDiffN.trans ?_⟩, ⟨p+q+t, hFull, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hT) hL₀.le) (norm_nonneg _)
  · calc
      _ ≤ ‖p+q‖ + ‖t‖ := norm_add_le _ _
      _ ≤ (A+B)/L * ‖z‖ + T * ‖zM‖ := add_le_add hDiffN htN
      _ ≤ (A+B+T) * ‖z‖ := by
        rw [add_mul (A+B) T]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (div_le_self (add_nonneg hA hB) hL) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hzMN hT)

end QG.Scalar.Dynamics.Einstein

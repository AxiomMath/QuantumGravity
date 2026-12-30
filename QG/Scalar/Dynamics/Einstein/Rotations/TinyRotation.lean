import QG.Scalar.Dynamics.Einstein.Rotations.TinyFloor
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral
import QG.Witness.Core

/-! Forward rotation and removal of the low-fixing outer regular factor. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering Fields

set_option autoImplicit false

/-- The two forward window flows preserve each shifted free-energy graph
in the comoving frame, uniformly for `L ≥ 1`. -/
theorem tiny_rotation_energy {c : Constants} {x : Realized c} {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hWindow : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power m) v z →
      x.F.energy.graphBound m ((x.F.scaling L).symm (Z (x.F.scaling L v))) (K*‖z‖) := by
  obtain ⟨V, hProd, _, hFlow⟩ := rareReturn_splittingWindow_scaledFlows
    C ramp hρ hρ₀ hρ₁ windows hWindow hCap S Z hZ
  obtain ⟨K, hK, hRun⟩ := hFlow m (Nat.cast_nonneg m)
  refine ⟨K*K, by positivity, ?_⟩
  intro L hL v z hz
  have hL₀ := zero_lt_one.trans_le hL
  rw [hF] at hz ⊢
  change (S.fock c.hbar).energy.graphBound m ((S.scaling L).symm (Z (S.scaling L v))) _
  have hLab : Graph ((S.fock (L*c.hbar)).energy.power m) (S.scaling L v) (S.scaling L z) :=
    (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mpr
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
  have hDate : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨a, ha, haN⟩ := hRun hL 0 1 hDate hLab
  obtain ⟨b, hb, hbN⟩ := hRun hL 1 1 hDate ha
  rw [hProd, LinearIsometryEquiv.trans_apply]
  refine rareReturn_ordered_scaledPrice S c hL₀ ⟨b, hb, hbN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map] at haN
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left haN hK.le

/-- After the rotation, a regular factor fixing a physical low-energy
window changes the comoving column by any prescribed inverse power of `L`
on a sufficiently high free-energy graph. -/
theorem tiny_regular_difference {c : Constants} {x : Realized c} {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hWindow : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) (Q : Unitary x.H x.H) (hQ : GraphControl x.F.energy Q)
    {d : ℝ} (hd : 0 < d) (hFix : ∀ v, boundedEnergy x d v → Q v = v) (m a : ℕ) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power k) v z →
      let R := x.F.scaling L
      x.F.energy.graphBound m (R.symm ((Z.trans Q) (R v) - Z (R v))) (K/L^a * ‖z‖) := by
  let I := LinearIsometryEquiv.refl ℂ x.H.E
  obtain ⟨k, D, hD, hFloor⟩ := tiny_floor_difference S hF Q I hQ
    (QG.Witness.identityControl x.F.energy) hd (fun v hv => hFix v hv) m a
  obtain ⟨K, hK, hRotation⟩ := tiny_rotation_energy C ramp hρ hρ₀ hρ₁ windows hWindow hCap S hF Z hZ k
  refine ⟨k, D*K, mul_nonneg hD hK, ?_⟩
  intro L hL v z hz R
  let u := R.symm (Z (R v))
  obtain ⟨w, hw, hwN⟩ := hRotation hL hz
  have hu : R u = Z (R v) := R.apply_symm_apply _
  have h := hFloor hL hw
  change x.F.energy.graphBound m (R.symm (Q (R u) - R u)) (D/L^a * ‖w‖) at h
  rw [hu] at h
  obtain ⟨y, hy, hyN⟩ := h
  refine ⟨y, hy, hyN.trans ?_⟩
  calc
    _ ≤ (D/L^a) * (K*‖z‖) := mul_le_mul_of_nonneg_left hwN (by positivity)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein

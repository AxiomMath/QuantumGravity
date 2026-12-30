import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingHomogeneous
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRotation

/-! Comoving graph prices for the two colour flows and low-fixing factors. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private closingList_homogeneous_of_fixed
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareSpectralCarry

set_option autoImplicit false

private theorem comovingPrice_of_same_order {c : Constants} {x : Realized c}
    (U : Unitary x.H x.H)
    (h : ∀ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power m) v z →
      x.F.energy.graphBound m ((x.F.scaling L).symm (U (x.F.scaling L v))) (K*‖z‖)) :
    ComovingPrice x U := by
  intro m
  obtain ⟨K, hK, hPrice⟩ := h m
  refine ⟨m, le_rfl, max 1 K, le_max_left _ _, ?_⟩
  intro L R M hR hRL _ v hIn
  obtain ⟨z, hz, hzN⟩ := hIn m le_rfl
  refine bound_enlarge (hPrice (hR.trans hRL) hz) ?_
  calc
    _ ≤ max 1 K * (R^m * M) :=
      mul_le_mul (le_max_right _ _) hzN (norm_nonneg _) (hK.trans (le_max_right _ _))
    _ = R^m * (max 1 K * M) := by ring

/-- The same-order graph prices for the two signed colour flows give
the comoving price in both orientations of the installed rotation. -/
theorem comovingPrice_rotation {c : Constants} {x : Realized c} {N : ℕ}
    (C : WickVertexCubeFamily N) (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hWindow : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) : ComovingPrice x Z ∧ ComovingPrice x Z.symm := by
  refine ⟨comovingPrice_of_same_order Z (QG.Scalar.Dynamics.Einstein.tiny_rotation_energy
    C ramp hρ hρ₀ hρ₁ windows hWindow hCap S hF Z hZ), comovingPrice_of_same_order Z.symm ?_⟩
  obtain ⟨V, hProd, hInv, hFlow⟩ := rareReturn_splittingWindow_scaledFlows
    C ramp hρ hρ₀ hρ₁ windows hWindow hCap S Z hZ
  intro m
  obtain ⟨K, hK, hRun⟩ := hFlow m (Nat.cast_nonneg m)
  refine ⟨K*K, mul_nonneg hK.le hK.le, ?_⟩
  intro L hL v z hz
  have hL₀ := zero_lt_one.trans_le hL
  rw [hF] at hz ⊢
  have hwLab : Graph ((S.fock (L*c.hbar)).energy.power m) (S.scaling L v) (S.scaling L z) :=
    (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mpr
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
  have hDate : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨u, hu, huN⟩ := hRun hL 1 (-1) hDate hwLab
  obtain ⟨y, hy, hyN⟩ := hRun hL 0 (-1) hDate hu
  have hAction (a : x.H.E) : Z.symm a = V 0 (-1) (V 1 (-1) a) := by
    rw [hProd, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, hInv, hInv]
  rw [hAction]
  refine rareReturn_ordered_scaledPrice S c hL₀ ⟨y, hy, hyN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map] at huN
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left huN hK.le

/-- A unitary fixing a positive laboratory energy interval gives the
comoving price for itself and its inverse under their graph controls. -/
theorem comovingPrice_fixed {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    {d : ℝ} (hd : 0 < d) (hFix : ∀ v, boundedEnergy x d v → U v = v)
    (h : ScalarModel.GraphControl x.F.energy U ∧ ScalarModel.GraphControl x.F.energy U.symm) :
    ComovingPrice x U ∧ ComovingPrice x U.symm := by
  have hInv (v : x.H.E) (hv : boundedEnergy x d v) : U.symm v = v :=
    U.symm_apply_eq.mpr (hFix v hv).symm
  exact ⟨comovingPrice_of_homogeneous S hF U hd (closingList_homogeneous_of_fixed U hFix) h.1,
    comovingPrice_of_homogeneous S hF U.symm hd (closingList_homogeneous_of_fixed U.symm hInv) h.2⟩

end QG.Scalar.Fields

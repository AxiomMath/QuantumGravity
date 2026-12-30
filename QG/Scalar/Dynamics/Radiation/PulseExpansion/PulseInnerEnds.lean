import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInner
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowPlacement

/-! The inverse identification on an arbitrary comoving second graph.
The estimate can be used at exit by testing the inverse on the model column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private outgoing_entry_colour_norm from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingEntry

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem inner_inverse_graph {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power 2) v z →
      x.F.energy.graphBound 2 ((x.F.scaling L).symm (Z.symm (x.F.scaling L v))) (K*‖z‖) := by
  obtain ⟨V,hProd,hInv,hFlow⟩ := rareReturn_splittingWindow_scaledFlows
    C ramp hρ hρ₀ hρ₁ windows hd hCap S Z hZ
  obtain ⟨K,hK,hRun⟩ := hFlow 2 (by norm_num)
  refine ⟨K*K,by positivity,?_⟩
  intro L hL v z hz
  have hL₀ := zero_lt_one.trans_le hL
  rw [hF] at hz ⊢
  have hLab : Graph ((S.fock (L*c.hbar)).energy.power 2) (S.scaling L v) (S.scaling L z) :=
    (rareReturn_ordered_scaledGraph S c hL₀ 2 _ _).mpr
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
  have hDate : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl,by norm_num⟩
  obtain ⟨a,ha,haN⟩ := hRun hL 1 (-1) hDate hLab
  obtain ⟨b,hb,hbN⟩ := hRun hL 0 (-1) hDate ha
  rw [hProd, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, hInv, hInv]
  refine rareReturn_ordered_scaledPrice S c hL₀ ⟨b,hb,hbN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map] at haN
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left haN hK.le

private theorem inner_inverse_cut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P : Unitary x.H x.H) {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (hFix : ∀ v, boundedEnergy x d v → P v = v) {v z : x.H.E}
    (hz : Graph (x.F.energy.power 2) ((x.F.scaling L).symm v) z) :
    ‖P.symm v-v‖ ≤ 2*d^(-(2:ℝ))*L^(-(2:ℝ))*‖z‖ := by
  have h := outgoing_entry_colour_norm S hF P hd hL hFix 2
    (v := v) (z := z) (by simpa using hz)
  norm_num only [Nat.cast_ofNat] at h
  refine h.trans ?_
  have hPow := Real.rpow_le_rpow_of_nonpos (mul_pos hL hd)
    (le_add_of_nonneg_left zero_le_one) (by norm_num : -(2:ℝ) ≤ 0)
  rw [Real.mul_rpow hL.le hd.le] at hPow
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg z)).trans_eq (by ring)

/-- The input is arbitrary in the maximal second graph. The constant
does not depend on the incident energy, the date or the strength. -/
def InnerEnds (x : Realized c) (Z : Unitary x.H x.H) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
    Graph (x.F.energy.power 2) v z →
    ‖x.J.symm (x.F.scaling L v) - Z.symm (x.F.scaling L v)‖ ≤ K*L^(-(2:ℝ))*‖z‖

theorem inner_ends_of_low_fixation {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z Q : Unitary x.H x.H)
    (hZ : windows.Rotation C ramp ρ S Z)
    (hAssigned : Assigned x f) (hReg : f.regular = Z.trans Q)
    {d b₀ : ℝ} (hd₀ : 0 < d) (hb₀ : 0 < b₀)
    (hPrefix : ∀ v, boundedEnergy x d v → f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → Q v = v)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v) :
    InnerEnds x Z := by
  obtain ⟨K,hK,hFlow⟩ := inner_inverse_graph C ramp hρ hρ₀ hρ₁ windows hd hCap S hF Z hZ
  let P := (((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans f.placement
  let A := Q.trans f.particle
  let a := min b₀ 1
  have ha : 0 < a := lt_min hb₀ one_pos
  have hFix (v : x.H.E) (hv : boundedEnergy x a v) : A v = v := by
    change f.particle (Q v) = v
    rw [hOuter v (boundedEnergy_mono (min_le_left _ _) hv),
      hPart v (boundedEnergy_mono (min_le_right _ _) hv)]
  refine ⟨2*a^(-(2:ℝ)) + 2*d^(-(2:ℝ))*K,by positivity,?_⟩
  intro L hL v z hz
  let u := x.F.scaling L v
  have hL₀ := zero_lt_one.trans_le hL
  have h₁ := inner_inverse_cut S hF A ha hL₀ hFix (v := u) (z := z)
    (by simpa only [u,LinearIsometryEquiv.symm_apply_apply] using hz)
  obtain ⟨w,hw,hwN⟩ := hFlow hL hz
  have h₂ := inner_inverse_cut S hF P hd₀ hL₀ hPrefix hw
  have hJ : x.J.symm u = P.symm (Z.symm (A.symm u)) := by
    rw [hAssigned.2.1, Factors.finalMap, hReg]
    rfl
  change ‖x.J.symm u-Z.symm u‖ ≤ _
  rw [hJ]
  calc
    _ ≤ ‖P.symm (Z.symm (A.symm u)) - P.symm (Z.symm u)‖ +
        ‖P.symm (Z.symm u)-Z.symm u‖ := by
          simpa only [dist_eq_norm] using dist_triangle
            (P.symm (Z.symm (A.symm u))) (P.symm (Z.symm u)) (Z.symm u)
    _ ≤ 2*a^(-(2:ℝ))*L^(-(2:ℝ))*‖z‖ + 2*d^(-(2:ℝ))*L^(-(2:ℝ))*(K*‖z‖) := by
      rw [← map_sub,P.symm.norm_map,← map_sub,Z.symm.norm_map]
      exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left hwN (by positivity)))
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation

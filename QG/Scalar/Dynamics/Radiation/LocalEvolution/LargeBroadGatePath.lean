import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadGateStone

/-! Remove the bounded gate at two endpoints after a signed Stone
comparison along a differentiable path or an exact orbit. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private orbit_graph group_zero from QG.Boson.Propagation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem gate_endpoint_errors (U : Unitary completedHilbert completedHilbert)
    (G : Op completedHilbert) (x y : completedHilbert.E) {ε D : ℝ}
    (hx : ‖G x - x‖ ≤ ε) (hy : ‖G y - y‖ ≤ ε)
    (hGate : ‖G y - U (G x)‖ ≤ D) : ‖y - U x‖ ≤ 2*ε + D := by
  have hStart : ‖U (G x) - U x‖ ≤ ε := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hx
  calc
    ‖y - U x‖ ≤ ‖y - G y‖ + ‖G y - U x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖y - G y‖ + (‖G y - U (G x)‖ + ‖U (G x) - U x‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε + (D + ε) :=
      add_le_add (by rwa [norm_sub_rev]) (add_le_add hGate hStart)
    _ = 2*ε + D := by ring

/-- A bound on the gated generator defect controls transport along the
entire signed interval, up to the two endpoint gate errors. -/
theorem broad_gate_path {A : Spectrum completedHilbert}
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone A U)
    (G : Op completedHilbert) (κ t : ℝ) (x : ℝ → completedHilbert.E) {M ε : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∃ v a, HasDerivAt x v s ∧
      Graph A.operator (G (x s)) a ∧ ‖G v - (Complex.I * (κ : ℂ)) • a‖ ≤ M)
    (h₀ : ‖G (x 0) - x 0‖ ≤ ε) (ht : ‖G (x t) - x t‖ ≤ ε) :
    ‖x t - U (κ*t) (x 0)‖ ≤ 2*ε + |t| *M := by
  let rate (q : ℝ) := κ*(t-q)
  let F (q : ℝ) := U (rate q) (G (x q))
  have hD (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ M := by
    obtain ⟨v, a, hx, ha, hError⟩ := h s hs
    have hRate : HasDerivAt rate (-κ) s := by
      simpa only [rate, id_eq, mul_neg, mul_one] using
        ((hasDerivAt_id s).const_sub t).const_mul κ
    have hOrbit := (orbit_graph hU (response_stone_group hU) ha (rate s)).1.scomp s hRate
    have hCont (z : completedHilbert.E) : ContinuousAt (fun q => U (rate q) z) s :=
      ((response_stone_continuous hU z).comp (by unfold rate; fun_prop)).continuousAt
    have hPath := (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hx
    have hMove := response_moving_clock_deriv (fun q => U (rate q)) hCont hPath hOrbit
    let defect := G v - (Complex.I * (κ : ℂ)) • a
    have hDerivative :
        (-κ) • (Complex.I • U (rate s) a) + U (rate s) (G v) = U (rate s) defect := by
      dsimp only [defect]
      rw [map_sub, (U (rate s)).map_smul (Complex.I * (κ : ℂ)) a,
        ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, neg_mul, neg_smul,
        mul_comm (κ : ℂ) Complex.I, sub_eq_add_neg, add_comm]
    exact ⟨U (rate s) defect, hDerivative ▸ hMove, by
      rw [LinearIsometryEquiv.norm_map]
      exact hError⟩
  have hBound : ‖F t - F 0‖ ≤ M*‖t - 0‖ :=
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hD s hs).choose_spec.1.differentiableAt)
      (fun s hs => by obtain ⟨d, hd, hn⟩ := hD s hs; rwa [hd.deriv])
      left_mem_uIcc right_mem_uIcc
  apply gate_endpoint_errors (U (κ*t)) G (x 0) (x t) h₀ ht
  simpa only [F, rate, sub_self, sub_zero, mul_zero, Real.norm_eq_abs, mul_comm M,
    group_zero (response_stone_group hU)] using hBound

/-- A graph estimate in terms of distance to one exact incident orbit
extends to that orbit from the dense generator domain. -/
theorem broad_gate_exact (A B : Spectrum completedHilbert)
    {U V : ℝ → Unitary completedHilbert completedHilbert}
    (hU : Stone A U) (hV : Stone B V) (G : Op completedHilbert)
    (x : completedHilbert.E) (t : ℝ) {C M ε : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v w, Graph B.operator v w →
      ∃ a, Graph A.operator (G v) a ∧ ‖G w-a‖ ≤ M+C*‖v-V (t*s) x‖)
    (h₀ : ‖G x-x‖ ≤ ε) (ht : ‖G (V t x)-V t x‖ ≤ ε) :
    ‖V t x-U t x‖ ≤ 2*ε+|t| *M := by
  let left (z : completedHilbert.E) := ‖G (V t z) - U t (G z)‖
  let right (z : completedHilbert.E) := |t| *(M+C*‖z-x‖)
  have hL : Continuous left :=
    ((G.continuous.comp (V t).continuous).sub ((U t).continuous.comp G.continuous)).norm
  have hR : Continuous right :=
    (continuous_const.add ((continuous_id.sub continuous_const).norm.const_mul C)).const_mul |t|
  have hDomain : (B.operator.domain : Set completedHilbert.E) ⊆ {z | left z ≤ right z} := by
    intro z hz
    let w := B.operator ⟨z, hz⟩
    have hGraph : Graph B.operator z w := ⟨hz, rfl⟩
    refine broad_gate_stone A B hU hV G hGraph t (M := M+C*‖z-x‖) ?_
    intro s hs
    obtain ⟨a, ha, hDefect⟩ :=
      h s hs _ _ (orbit_graph hV (response_stone_group hV) hGraph (t*s)).2
    exact ⟨a, ha, by
      simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hDefect⟩
  have hDense : Dense (B.operator.domain : Set completedHilbert.E) :=
    (B.real id measurable_id).dense_domain
  have hGate : left x ≤ right x := closure_minimal hDomain (isClosed_le hL hR) (hDense x)
  exact gate_endpoint_errors (U t) G x (V t x) h₀ ht (by
    simpa only [left, right, sub_self, norm_zero, mul_zero, add_zero] using hGate)

end QG.Scalar.Dynamics.Radiation

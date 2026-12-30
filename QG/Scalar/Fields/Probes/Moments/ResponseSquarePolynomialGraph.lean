import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeOutgoing
import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticEnergyShear

/-! Polynomial graph price for the actual residual and outgoing Stone column. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants}

theorem response_large_annular_first_energy_interpolation
    (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    {L : ℝ} (hL : 0 < L) (B : WhiteBasis) {s : ℝ} (hs : s ≠ 0) :
    FirstEnergyInterpolation (S.fock c.hbar).energy
      ((responseLargeKickQuadratic a hL f).action S B) s := by
  let P := responseLargeKickQuadratic a hL f
  refine firstEnergyInterpolation_of_quadratic_action c.quantum S P B ?_ rfl ?_ hs
  · change (0 : realFrameSpace →L[ℝ] ℝ).comp (dilationFrame hL).toContinuousLinearEquiv.toContinuousLinearMap = 0
    exact ContinuousLinearMap.zero_comp _
  · obtain ⟨_, _, _, _, hGraph⟩ := response_large_annular_quadratic_graph_at a S hf
    intro t v
    have hv : Graph ((S.fock c.hbar).energy.power (1 : ℕ))
        (v : H.E) ((S.fock c.hbar).energy.power 1 v) := by
      rw [Nat.cast_one]
      exact ⟨v.property, rfl⟩
    obtain ⟨y, hy, _⟩ := hGraph 1 hL B t hv
    simpa only [Nat.cast_one] using hy.choose

theorem response_large_annular_quadratic_polynomial_graph
    (a : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f)
    (m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) (B : WhiteBasis) {v z : H.E},
      Graph ((S.fock c.hbar).energy.power m) v z →
      (S.fock c.hbar).energy.graphBound m
        ((responseLargeKickQuadratic a hL f).action S B (-1 / c.hbar) v)
        (C * rareReturn_annularLog δ L ^ (2*(2*(m+2)+5)*m) * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  let τ := -1 / c.hbar
  let n := 2*(m+2)+5
  obtain ⟨δ, hδ, K, hK, hGraph⟩ := response_large_annular_quadratic_graph_at a S hf
  let C := 1 + ∑ j ∈ Finset.range (m+1), K j
  have hC : 0 < C := by
    change 0 < 1 + ∑ j ∈ Finset.range (m+1), K j
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hK j).le)
  have hKC (j : ℕ) (hj : j ≤ m) : K j ≤ C :=
    (Finset.single_le_sum (f := K) (fun i _ => (hK i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
  let D := (1 + Real.exp 1 ^ 2) * (1 + |τ| * C)^2
  refine ⟨δ, hδ, D^m, by dsimp [D]; positivity, ?_⟩
  intro L hL B v z hz
  let P := responseLargeKickQuadratic a hL f
  let hlog := rareReturn_annularLog δ L
  let k := C * hlog^n
  have hlog₁ : 1 ≤ hlog := le_max_left _ _
  have hlog₀ := zero_lt_one.trans_le hlog₁
  have hk : 0 < k := mul_pos hC (pow_pos hlog₀ _)
  let s := k⁻¹
  have hs : 0 < s := inv_pos.mpr hk
  have hi (t : ℝ) : (P.action S B t).symm = P.action S B (-t) := by
    ext w
    apply (P.action S B t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, P.group, add_neg_cancel, P.action_zero]
  have hSmall (j : ℕ) (hj : j ≤ m) (p : ℝ) (hp : |p| = s) {v' z' : H.E}
      (hz' : Graph (E.power j) v' z') : E.graphBound j (P.action S B p v') (Real.exp 1 * ‖z'‖) := by
    obtain ⟨y, hy, hyn⟩ := hGraph j hL B p hz'
    have hn : 2*(j+2)+5 ≤ n := by dsimp [n]; omega
    have hn' : hlog^(2*(j+2)+5) ≤ hlog^n := pow_le_pow_right₀ hlog₁ hn
    have hbound : K j * hlog^(2*(j+2)+5) * |p| ≤ 1 := by
      rw [hp]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul (hKC j hj) hn' (pow_nonneg hlog₀.le _) hC.le) hs.le).trans_eq ?_
      exact mul_inv_cancel₀ hk.ne'
    exact ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) (norm_nonneg _))⟩
  obtain ⟨y, hy, hyn⟩ := response_quadratic_energy_interpolate E (S.energyScale c.quantum).nonnegative
    (P.action S B) hi s hs (Real.exp 1) (Real.one_le_exp zero_le_one)
    m hSmall (response_large_annular_first_energy_interpolation a S hf hL B hs.ne') τ hz
  refine ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have ht : |τ / s| = |τ| * C * hlog^n := by
    rw [abs_div, abs_of_pos hs, show s = k⁻¹ from rfl, div_inv_eq_mul]
    dsimp only [k]
    ring
  have ht' : 1 + |τ / s| ≤ (1 + |τ| * C) * hlog^n := by
    rw [ht, add_mul, one_mul, mul_assoc]
    exact add_le_add (one_le_pow₀ hlog₁) le_rfl
  have hfactor :
      (1 + Real.exp 1^2) * (1 + |τ / s|)^2 ≤ D * hlog^(2*n) := by
    calc
      _ ≤ (1 + Real.exp 1^2) * ((1 + |τ| * C) * hlog^n)^2 := by gcongr
      _ = _ := by dsimp only [D]; rw [mul_pow, ← pow_mul, Nat.mul_comm 2 n]; ring
  calc
    _ ≤ (D * hlog^(2*n))^m := pow_le_pow_left₀ (by positivity) hfactor m
    _ = _ := by rw [mul_pow, ← pow_mul]

theorem response_large_annular_first_kick_outgoing_polynomial_moment {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f probe : Amp}
    (hf : Annular f) (hp : Amplitude probe) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {b₀ y₀ : x.H.E},
      Graph (generators a S B (dilate L probe)).1.operator S.vac b₀ →
      Graph ((S.fock c.hbar).energy.power (2*N : ℕ)) ((S.scaling L).symm b₀) y₀ →
      let α := 2 * (pairAmp (dilate L (L • f)) (dilate L probe)).im
      let F := responseLargeKickCenterLabel a hL f
      ∃ b z, Graph (w.Φ (dilate L probe)).operator (w.W (dilate L (L • f)) (x.J S.vac)) b ∧
        Graph (responseSquareMoment S (responseCoherentSquareCenter F) N) (x.J.symm b) z ∧
        ‖z‖ ≤ (C * rareReturn_annularLog δ L ^ (2*(2*(2*N+2)+5)*(2*N)) * (‖y₀‖ + |α|)) *
          (((L^2)⁻¹ * (c.hbar^2)⁻¹) + D * L^(ε-1))^N := by
  obtain ⟨δ, hδ, C, hC, hQ⟩ := response_large_annular_quadratic_polynomial_graph a S hf (2*N)
  refine ⟨δ, hδ, C, hC, response_large_annular_first_kick_outgoing_moment_of_graph
    w a S B hx hf hp N hε _ ?_ (fun hL => hQ hL B)⟩
  intro L _
  exact mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

end QG.Scalar.Fields

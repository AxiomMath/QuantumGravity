import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Operators.Translate

/-! The actual outgoing amplitude-L Stone column in the shifted frame. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_annular_budget_bounds response_vacuum_shifted_graph
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private shift_support normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {H : Hilbert} {c : Constants}

/-- The same annular radius controls the exponential growth rates on
    all integer shifted-energy graphs, for either signed date. -/
theorem response_large_annular_quadratic_graph_at (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) :
    ∃ δ > (0 : ℝ), ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ (m : ℕ) {L : ℝ} (hL : 0 < L) (B : WhiteBasis) (t : ℝ) {v z : H.E},
        Graph ((S.fock c.hbar).energy.power m) v z →
        (S.fock c.hbar).energy.graphBound m
          ((responseLargeKickQuadratic a hL f).action S B t v)
          (Real.exp (C m * rareReturn_annularLog δ L ^ (2*(m+2)+5) * |t|) * ‖z‖) := by
  obtain ⟨δ, M, hδ, hδM, hSupp⟩ := hf.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨Cq, hCq, hQ⟩ := rareReturn_annular_quadratic_graphControl a S hδ hM
  let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
  let K := 1 + 2 * normAmp f
  have hA : 0 < A := by dsimp [A]; positivity [Real.pi_pos]
  have hK : 0 < K := by dsimp [K, normAmp]; positivity
  refine ⟨δ, hδ, fun m => Cq m * K * (2*A)^(2*(m+2)+5), fun m => by positivity [hCq m], ?_⟩
  intro m L hL B t v z hz
  let n := 2*(m+2)+5
  let g := dilate L (L • f)
  let d := shift g
  let hlog := rareReturn_annularLog δ L
  let r := δ/(2*hlog)
  let R := 2*(1+M)*hlog
  let cost (j : ℕ) := Cq j * ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / (L * Real.sqrt (r^3)) * ‖d‖
  have hH : 1 ≤ hlog := le_max_left _ _
  have hr : 0 < r := by dsimp [r]; positivity [zero_lt_one.trans_le hH]
  have hg : Amplitude g := dilate_valid hL (line_valid hf.1 L)
  have hd := shift_support hg (by
    intro k hk
    have hz : f (L • k) = 0 := by
      apply hSupp
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le]
      intro hn
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hn.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hn.2)⟩
    funext i
    simp [g, dilate, hz])
  have hNorm : ‖d‖ ≤ L*K := by
    have h := shift_bound hg
    have he : g = L • dilate L f := dilate_smul_amp L L f
    have hn : normAmp (L • dilate L f) = L * normAmp f := by
      simpa only [mul_one, abs_of_pos hL] using normAmp_strength hL hf.1 1
    rw [he, hn] at h
    change ‖shift g‖ ≤ _
    rw [he]
    exact h.trans (by dsimp [K]; nlinarith)
  have hControl : (responseLargeKickQuadratic a hL f).GraphControl S B
      (S.fock c.hbar).energy cost := hQ hL d B hd
  obtain ⟨y, hy, hyn⟩ := hControl.action_bound (S.energyScale c.quantum).nonnegative m t hz
  refine ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
  have hBudget := (response_annular_budget_bounds hδ hM hH m).1
  have hRatio : ‖d‖ / L ≤ K := (div_le_iff₀ hL).mpr (by rwa [mul_comm])
  let k := ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / Real.sqrt (r^3)
  have hk : 0 ≤ k := by dsimp [k, R]; positivity [zero_lt_one.trans_le hH]
  have hBudget' : k ≤ (2*A*hlog)^n := hBudget
  calc
    cost m * |t| = Cq m * |t| * (‖d‖ / L) * k := by
      dsimp [cost, k]
      ring
    _ ≤ Cq m * |t| * K * (2*A*hlog)^n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRatio (by positivity [hCq m]))
        hBudget' hk (by positivity [hCq m])
    _ = _ := by change _ = Cq m * K * (2*A)^n * hlog^n * |t|; rw [mul_pow]; ring

/-- Fixed physical kick time on the exact shifted-energy graph. -/
theorem response_large_annular_quadratic_graph (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) (B : WhiteBasis) {v z : H.E},
      Graph ((S.fock c.hbar).energy.power m) v z →
      (S.fock c.hbar).energy.graphBound m
        ((responseLargeKickQuadratic a hL f).action S B (-1 / c.hbar) v)
        (Real.exp (C * rareReturn_annularLog δ L ^ (2*(m+2)+5)) * ‖z‖) := by
  obtain ⟨δ, hδ, C, hC, hGraph⟩ := response_large_annular_quadratic_graph_at a S hf
  let τ := -1 / c.hbar
  have hτ : 0 < |τ| := abs_pos.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  refine ⟨δ, hδ, C m * |τ|, mul_pos (hC m) hτ, ?_⟩
  intro L hL B v z hz
  rw [mul_right_comm (C m) |τ|]
  exact hGraph m hL B τ hz

/-- Pull the actual physical probe output back through the first kick.
    The outgoing column has exactly the same shifted center and pure
    quadratic action as the incoming column. The retained initial column
    is the vacuum probe graph image plus the signed Weyl scalar. -/
theorem response_large_first_kick_outgoing_factor {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L : ℝ} (hL : 0 < L) {f probe : Amp}
    (hf : Amplitude f) (hp : Amplitude probe) {b₀ : x.H.E}
    (hb₀ : Graph (generators a S B (dilate L probe)).1.operator S.vac b₀) :
    let F := responseLargeKickCenterLabel a hL f
    let Q := responseLargeKickQuadratic a hL f
    let α := 2 * (pairAmp (dilate L (L • f)) (dilate L probe)).im
    let v := (S.scaling L).symm b₀ + (α : ℂ) • S.vac
    ∃ (b : x.H.E) (ζ : ℂ), ‖ζ‖ = 1 ∧
      Graph (w.Φ (dilate L probe)).operator (w.W (dilate L (L • f)) (x.J S.vac)) b ∧
      x.J.symm b = ζ • S.scaling L (S.displacement (L • F) (Q.action S B (-1 / c.hbar) v)) := by
  let g := dilate L (L • f)
  let p := dilate L probe
  let α := 2 * (pairAmp g p).im
  let v := (S.scaling L).symm b₀ + (α : ℂ) • S.vac
  let b := a.W S B g (b₀ + (α : ℂ) • S.vac)
  have hg : Amplitude g := dilate_valid hL (line_valid hf L)
  have hp' : Amplitude p := dilate_valid hL hp
  have hb : Graph (generators a S B p).1.operator (a.W S B g S.vac) b :=
    weyl_graph (a.W_mul S B) (a.W_zero S B) (generators_spec a S B hp').1 hp' hg hb₀
  have hbOut := (field_graph x a S B hx w hp' freqMeas _ _).mp hb
  rw [← field_action x a S B hx w hg] at hbOut
  obtain ⟨_, ζ, hζ, hEq⟩ := response_large_kick_displaced_center a S B hL hf
  have hv : S.scaling L v = b₀ + (α : ℂ) • S.vac := by
    simp only [v, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, S.scaling_vac hL]
  refine ⟨x.J b, ζ, hζ, hbOut, ?_⟩
  rw [x.J.symm_apply_apply]
  simpa only [hv] using hEq v

/-- Transfer a signed residual's shifted-energy graph price to the actual
    outgoing Stone column at the same center. -/
theorem response_large_annular_first_kick_outgoing_moment_of_graph {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f probe : Amp}
    (hf : Annular f) (hp : Amplitude probe) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : ℝ → ℝ) (hK : ∀ {L : ℝ}, 0 < L → 0 ≤ K L)
    (hQ : ∀ {L : ℝ} (hL : 0 < L) {v z : x.H.E},
      Graph ((S.fock c.hbar).energy.power (2*N : ℕ)) v z →
      (S.fock c.hbar).energy.graphBound (2*N : ℕ)
        ((responseLargeKickQuadratic a hL f).action S B (-1 / c.hbar) v) (K L * ‖z‖)) :
    ∃ D > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {b₀ y₀ : x.H.E},
      Graph (generators a S B (dilate L probe)).1.operator S.vac b₀ →
      Graph ((S.fock c.hbar).energy.power (2*N : ℕ)) ((S.scaling L).symm b₀) y₀ →
      let α := 2 * (pairAmp (dilate L (L • f)) (dilate L probe)).im
      let F := responseLargeKickCenterLabel a hL f
      ∃ b z, Graph (w.Φ (dilate L probe)).operator (w.W (dilate L (L • f)) (x.J S.vac)) b ∧
        Graph (responseSquareMoment S (responseCoherentSquareCenter F) N) (x.J.symm b) z ∧
        ‖z‖ ≤ (K L * (‖y₀‖ + |α|)) *
          (((L^2)⁻¹ * (c.hbar^2)⁻¹) + D * L^(ε-1))^N := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨D, hD, hMoment⟩ := response_large_annular_kick_square_moment w a S B hx hf N hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [hMoment] with L hMomentL
  intro hL b₀ y₀ hb₀ hy₀
  let α := 2 * (pairAmp (dilate L (L • f)) (dilate L probe)).im
  let v := (S.scaling L).symm b₀ + (α : ℂ) • S.vac
  let P := responseLargeKickQuadratic a hL f
  let A := K L * (‖y₀‖ + |α|)
  have hA : 0 ≤ A := by dsimp [A]; positivity [hK hL]
  have hv : Graph (E.power (2*N : ℕ)) v (y₀ + (α : ℂ) • S.vac) :=
    graphMem.mpr ((E.power (2*N : ℕ)).graph.add_mem (graphMem.mp hy₀)
      ((E.power (2*N : ℕ)).graph.smul_mem (α : ℂ)
        (graphMem.mp (response_vacuum_shifted_graph (c := c) S ((2*N : ℕ) : ℝ)))))
  obtain ⟨u, hu, hun⟩ := hQ hL hv
  have hn : ‖u‖ ≤ A := by
    have hα : ‖(α : ℂ) • S.vac‖ = |α| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, S.vac_norm, mul_one]
    exact hun.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
      (congrArg (‖y₀‖ + ·) hα)) (hK hL))
  have hRes (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ))) :
      E.graphBound p (P.action S B (-1 / c.hbar) v) (A * (1 : ℝ)^p) := by
    have hpm : p ≤ ((2*N : ℕ) : ℝ) := by exact_mod_cast hp.2
    obtain ⟨y, hy, hyn⟩ := powerMono hE hpm hu
    exact ⟨y, hy, by simpa only [Real.one_rpow, mul_one] using hyn.trans hn⟩
  obtain ⟨b, ζ, hζ, hb, hEq⟩ := response_large_first_kick_outgoing_factor w a S B hx hL hf.1 hp hb₀
  obtain ⟨z, hz, hzn⟩ := hMomentL hL (R := 1) (A := A) le_rfl hA v hRes
  obtain ⟨_, ζ', hζ', hKick⟩ := response_large_first_kick_displaced_center w a S B hx hL hf.1
  let σ := ζ / ζ'
  have hσ : ‖σ‖ = 1 := by simp only [σ, norm_div, hζ, hζ', div_one]
  have hσ' : σ * ζ' = ζ := div_mul_cancel₀ _ (by intro h; simp [h] at hζ')
  refine ⟨b, σ • z, hb, ?_, ?_⟩
  · have hOut : x.J.symm b = σ • x.J.symm (w.W (dilate L (L • f)) (x.J (S.scaling L v))) := by
      rw [hEq, hKick v, smul_smul, hσ']
    rw [hOut]
    exact graphMem.mpr ((responseSquareMoment S _ N).graph.smul_mem σ (graphMem.mp hz))
  · simpa only [norm_smul, hσ, one_mul, one_pow, mul_one, Real.one_rpow] using hzn

/-- The unplaced outgoing probe moment with the exponential residual price. -/
theorem response_large_annular_first_kick_outgoing_moment {x : Realized c}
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
        ‖z‖ ≤ (Real.exp (C * rareReturn_annularLog δ L ^ (2*(2*N+2)+5)) * (‖y₀‖ + |α|)) *
          (((L^2)⁻¹ * (c.hbar^2)⁻¹) + D * L^(ε-1))^N := by
  obtain ⟨δ, hδ, C, hC, hQ⟩ := response_large_annular_quadratic_graph a S hf (2*N)
  refine ⟨δ, hδ, C, hC, response_large_annular_first_kick_outgoing_moment_of_graph
    w a S B hx hf hp N hε _ (fun _ => Real.exp_nonneg _) (fun hL => hQ hL B)⟩

end QG.Scalar.Fields

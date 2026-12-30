import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFitAfterOuter
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPrefixReplacement

/-! Rapid removal of the outer regular action in the ordinary energy graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Canonical Scattering QG.Spectral
open private energy_bounded_wave from QG.Boson.JointFlight
open private outgoing_prefix_replacement from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingPrefixReplacement
open private upper_tail_cut_weight from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1050000 in
/-- The inner colour rotation of the soft first kick, projected onto
ordinary energy at most `c.mass * L^(1/32)`, is bounded ultrasoft at the
same radius. The outer action therefore fixes the projected column. -/
private theorem outgoing_outer_fixes_inner_cut {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → O z = z) :
    ∀ᶠ L : ℝ in atTop, ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, 1/L^(1/4 : ℝ) < ‖k i‖) → S.wave n v k = 0) →
      let J := x.F.energy.P (Iic (c.mass*L^(1/32 : ℝ)))
      O (J (Z v)) = J (Z v) := by
  let b (L : ℝ) := c.length*L^(-(1/16) : ℝ)
  have hLim : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/16 by norm_num)).const_mul c.length
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually
      (rareReturn_outgoing_colour_support C ramp windows hd S Z hZ
        (κ := 1/4) (by norm_num) (by norm_num)),
    hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with L hL hSoft hSmall
  intro v hv J
  let a := L^(1/32 : ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  apply hOuter (a := a) (Real.one_le_rpow hL (by norm_num))
  intro n
  have hWave := energy_bounded_wave S (h := c.hbar)
    (indBB (measurableSet_Iic (a := c.mass*a))) n (Z v)
  rw [boundedInd _ measurableSet_Iic, ← hF] at hWave
  filter_upwards [hWave, hSoft v hv n] with k hk hs hne
  have hE : (freeTotal c.hbar k).1 ∈ Iic (c.mass*a) := by
    by_contra h
    exact hne (by rw [hk, ind, indicator_of_notMem h, zero_smul])
  refine ⟨hE, fun i => ?_⟩
  have hw : S.wave n (Z v) k ≠ 0 := fun h => hne (by rw [hk, h, smul_zero])
  have hLeg : ‖k i‖ ≤ L^(-(3/16) : ℝ) := by
    by_contra! h
    apply hw (hs ⟨i, ?_⟩)
    rwa [← Real.rpow_mul hL₀.le,
      show (1/4 : ℝ)*(-1+(1/4 : ℝ)) = -(3/16 : ℝ) by norm_num]
  have hWidth : (a^4)⁻¹ = L^(-(1/8) : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_neg hL₀.le]
    norm_num
  rw [frequency, hWidth]
  calc
    _ ≤ c.length*L^(-(3/16) : ℝ) := mul_le_mul_of_nonneg_left hLeg (Real.sqrt_nonneg _)
    _ = b L * L^(-(1/8) : ℝ) := by dsimp only [b]; rw [mul_assoc, ← Real.rpow_add hL₀]; norm_num
    _ < _ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hSmall (Real.rpow_pos_of_pos hL₀ (-(1/8) : ℝ))

set_option maxHeartbeats 950000 in
/-- The outer action is rapidly small relative to the inner regular
rotation on the entire ordinary graph. Testing the high ordinary tail
at order `q + 32j` suffices for the `j`th inverse power at output order `p`. -/
theorem rareReturn_outgoing_outer_graph_replacement {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hO : GraphControl x.F.energy O)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ z : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → O z = z)
    {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    ∃ q K : ℝ, 0 ≤ q ∧ 0 ≤ K ∧ ∀ᶠ L : ℝ in atTop, ∀ {v z : x.H.E},
      (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, 1/L^(1/4 : ℝ) < ‖k i‖) → S.wave n v k = 0) →
      Graph (x.F.energy.power (q+32*j)) (Z v) z →
      x.F.energy.graphBound p (O (Z v) - Z v) (K * L^(-(j : ℝ)) * ‖z‖) := by
  let E := x.F.energy
  let I := LinearIsometryEquiv.refl ℂ x.H.E
  have hId : GraphControl E I := fun m hm => ⟨m, 1, hm, one_pos,
    fun v => ⟨(E.power m) v, ⟨v.property, rfl⟩, by rw [one_mul]⟩⟩
  obtain ⟨q,K,hq,hK,hReplace⟩ := outgoing_prefix_replacement O I hO hId hp
  refine ⟨q,K*c.mass^(-(32*j : ℝ)),hq,mul_nonneg hK (Real.rpow_nonneg (planck_pos c).le _),?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    outgoing_outer_fixes_inner_cut C ramp windows hd S hF Z O hZ hOuter] with L hL hFix
  intro v z hv hz
  have hCut : 0 ≤ c.mass*L^(1/32 : ℝ) := by positivity [planck_pos c]
  have hm : 0 ≤ (32*j : ℝ) := by positivity
  obtain ⟨y, hy, hyNorm⟩ := hReplace hCut hm hz (hFix v hv)
  refine ⟨y,hy,hyNorm.trans ?_⟩
  calc
    _ ≤ K*(c.mass^(-(32*j : ℝ))*L^(-(j : ℝ)))*‖z‖ := by
      gcongr
      exact upper_tail_cut_weight c j hL
    _ = _ := by ring

end QG.Scalar.Fields

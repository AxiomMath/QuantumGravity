import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! The vacuum first variation of each phase-corrected impulse. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private first_kick_annular_price from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickGraph
open private innerPulseImpulseEdge_support from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulsePrices
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
open private idealVacuumSource_vacuum_power from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

private theorem idealVacuumImpulse_control (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℕ → ℝ → ℝ, (∀ m L, 0 ≤ C m L) ∧ (∀ m, subpower atTop id (C m) 0) ∧
      ∀ {L : ℝ} (hL : 0 < L) {g : Amp}, Amplitude g →
      (∀ q, ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L) → g q = 0) → ‖shift g‖ ≤ L*N →
      ∃ kg : ℕ → ℝ, (idealImpulseQuadratic A hL g).GraphControl S B (S.fock c.hbar).energy kg ∧
        ∀ m, kg m ≤ C m L := by
  let τ : ℝ := -1 / c.hbar
  obtain ⟨K,hK,hControl⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  let hlog L := rareReturn_annularLog δ L
  let r L := δ / (2 * hlog L)
  let R L := 2 * (1 + M) * hlog L
  let cost L (m : ℕ) := K m * ((1 + R L) ^ (m+1) * (1 + (r L)^(-1/2 : ℝ))) ^ 2 *
    Real.sqrt ((4 * Real.pi / 3) * (R L + 1)^3) * R L / Real.sqrt ((r L)^3)
  let C (m : ℕ) (L : ℝ) := cost L m * (|τ| * N)
  have hCost (L : ℝ) (m : ℕ) : 0 ≤ cost L m := by
    have hLog : 0 < hlog L := zero_lt_one.trans_le (le_max_left _ _)
    dsimp only [cost, r, R]
    positivity [hLog, hK m]
  refine ⟨C, (fun m L => mul_nonneg (hCost L m) (mul_nonneg (abs_nonneg _) hN)),
    (fun m => first_kick_annular_price K m hδ hM (|τ| * N)), ?_⟩
  intro L hL g hg hEdge hSize
  let kg (m : ℕ) := cost L m / L * ‖shift ((τ : ℂ) • g)‖
  have hSupp : ∀ᵐ q ∂volume, ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L) →
      frameRep (shift (τ • g)) q = 0 := by
    apply shift_support (line_valid hg τ)
    intro q hq
    simp only [Pi.smul_apply, hEdge q hq, smul_zero]
  refine ⟨kg, ?_, ?_⟩
  · have hCosts : kg = fun m => K m * ((1 + R L) ^ (m+1) * (1 + (r L)^(-1/2 : ℝ))) ^ 2 *
          Real.sqrt ((4 * Real.pi / 3) * (R L+1)^3) * R L / (L * Real.sqrt ((r L)^3)) *
          ‖shift ((τ : ℂ) • g)‖ := by
      funext m
      dsimp only [kg, cost]
      rw [div_div, mul_comm (Real.sqrt ((r L)^3)) L]
    rw [hCosts]
    exact hControl hL (shift (τ • g)) B hSupp
  · intro m
    dsimp only [kg, C]
    rw [shift_smul τ hg, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ cost L m / L * (|τ| * (L * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize (abs_nonneg _))
          (div_nonneg (hCost L m) hL.le)
      _ = _ := by field_simp

private theorem idealVacuumImpulse_norm_zero_graph {E : Spectrum x.H} {y : x.H.E} {D : ℝ}
    (h : E.graphBound (↑(0 : ℕ)) y D) : ‖y‖ ≤ D := by
  obtain ⟨z,hz,hN⟩ := h
  rw [Nat.cast_zero, powerZero] at hz
  rwa [hz]

/-- The exact comoving generator gives the same vacuum variation at every
strength and for every choice of the incident and outgoing frame. -/
theorem innerPulseImpulse_vacuum_variation (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (T : ℝ) {a : Amp} (ha : Annular a) (k : ℕ) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {j : ℕ}, j = 2 ∨ j = 8 → ∃ Y : x.H.E, ⟪S.vac,Y⟫_ℂ = 0 ∧
        ‖Y‖ ≤ |K L| ∧ x.F.energy.graphBound k Y (|K L|) ∧
        ∀ (V : Fin 2 → ℝ → Unitary x.H x.H) (b : ℝ) (g : Amp) (f : PulseFrames A T a L b g),
          ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j S.vac -
            S.vac - b • Y‖ ≤ |K L| * b^2 := by
  obtain ⟨δ,M,hδ,hδM,hSupp⟩ := ha.2.2
  obtain ⟨C,hC,hGrowth,hControl⟩ := idealVacuumImpulse_control A S B hδ (hδ.trans hδM).le
    (show 0 ≤ 2 * normAmp a by unfold normAmp; positivity)
  let K (L : ℝ) := C 0 L + C k L + C 0 L * C 1 L
  refine ⟨K, freePrice_add (freePrice_add (hGrowth 0) (hGrowth k))
    (radialSubpower_mul (hGrowth 0) (hGrowth 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  intro j hj
  have hL₀ := zero_lt_one.trans_le hL
  let e := innerPulseImpulseEdge T a L j
  let P := idealImpulseQuadratic A hL₀ e
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨heS,heN⟩ := innerPulseImpulseEdge_support (T := T) hL₀ ha.1 hSupp hj
  obtain ⟨kg,hQ,hkg⟩ := hControl hL₀ (innerPulseImpulseEdge_valid (T := T) hL₀ ha.1 hj) heS heN
  change P.GraphControl S B E kg at hQ
  obtain ⟨y,hy,hSymbol,_⟩ := quadratic_vacuum_graph_two S B P rfl rfl
  obtain ⟨z₁,hz₁,hz₁N⟩ := hQ.insert_bound hE 1 (idealVacuumSource_vacuum_power S c.hbar _) hy
  obtain ⟨Q,_,_,_,_,_,hQGraph,_,_⟩ := hQ 0
  let z := Q z₁
  have hz : Graph (P.stoneSpectrum S B).operator y z :=
    ((Removal.graphInverse_iff hE 1 y z₁).mp hz₁) ▸ hQGraph z₁
  have hyN : ‖y‖ ≤ C 0 L := by
    apply idealVacuumImpulse_norm_zero_graph
    obtain ⟨u,hu,huN⟩ := hQ.insert_bound hE 0 (idealVacuumSource_vacuum_power S c.hbar _) hy
    refine ⟨u,hu,?_⟩
    simpa only [S.vac_norm,mul_one] using huN.trans (mul_le_mul_of_nonneg_right (hkg 0) (norm_nonneg _))
  have hzN : ‖z‖ ≤ C 0 L * C 1 L := by
    have hn := idealVacuumImpulse_norm_zero_graph (hQ.insert_bound hE 0 hz₁ hz)
    have h₁ : ‖z₁‖ ≤ C 1 L := by
      simpa only [S.vac_norm,mul_one] using hz₁N.trans (mul_le_mul_of_nonneg_right (hkg 1) (norm_nonneg _))
    exact hn.trans (mul_le_mul (hkg 0) h₁ (norm_nonneg _) (hC 0 L))
  let Y := Complex.I • y
  have h0 : C 0 L ≤ |K L| := (show C 0 L ≤ K L by
    dsimp only [K]; linarith [hC k L, mul_nonneg (hC 0 L) (hC 1 L)]).trans (le_abs_self _)
  have hk : C k L ≤ |K L| := (show C k L ≤ K L by
    dsimp only [K]; linarith [hC 0 L, mul_nonneg (hC 0 L) (hC 1 L)]).trans (le_abs_self _)
  have hZ : C 0 L * C 1 L ≤ |K L| := (show C 0 L * C 1 L ≤ K L by
    dsimp only [K]; linarith [hC 0 L, hC k L]).trans (le_abs_self _)
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · have hVac : S.expVec (configuration 0) = S.vac :=
      S.expVec_congr (config_valid 0) zero_amplitude config_zero
    have hyOrth : ⟪S.vac,y⟫_ℂ = 0 := by simpa [hVac] using hSymbol 0
    change ⟪S.vac, Complex.I • y⟫_ℂ = 0
    rw [inner_smul_right, hyOrth, mul_zero]
  · simpa only [Y, norm_smul, Complex.norm_I, one_mul] using hyN.trans h0
  · rw [hF]
    obtain ⟨u,hu,huN⟩ := hQ.insert_bound hE k (idealVacuumSource_vacuum_power S c.hbar _) hy
    refine ⟨Complex.I • u, graphMem.mpr ((E.power k).graph.smul_mem Complex.I (graphMem.mp hu)), ?_⟩
    rw [norm_smul, Complex.norm_I, one_mul]
    exact huN.trans ((by simpa only [S.vac_norm,mul_one] using
      mul_le_mul_of_nonneg_right (hkg k) (norm_nonneg (S.vac)) : kg k * ‖S.vac‖ ≤ C k L).trans hk)
  · intro V b g f
    let v := Function.update f.labels (j+1) (idealImpulseExit A L (f.labels j) ((b : ℂ) • e))
    obtain ⟨hIn,hOut,hFrame⟩ := f.impulse_label S hL ha.1 hj
    change v j = f.labels j at hIn
    change v (j+1) = idealImpulseExit A L (f.labels j) ((b : ℂ) • e) at hOut
    have hValid : Amplitude (v j) := hIn.symm ▸ f.valid j (by omega)
    have hExit : v (j+1) = idealImpulseExit A L (v j) ((b : ℂ) • e) := by
      rwa [hIn]
    have hAngle : f.angle j = idealImpulseAngle A L (v j) ((b : ℂ) • e) := by
      rw [hIn]
      exact (f.impulse hL j hj).2
    have hExact : idealMovingLetter S (innerPulseLetter x A S B V T a L b) f.labels f.angle j S.vac =
        P.action S B b S.vac := by
      rw [hFrame]
      exact innerPulseImpulse_exact A S B hF V T ha.1 hL₀ b v f.angle hj hValid S.vac hExit hAngle
    rw [hExact]
    have hTaylor := rareReturn_stone_taylor (P.stone_action S B) hy hz b
    have hFactor : b • Y = ((b : ℂ)*Complex.I) • y := by
      change b • (Complex.I • y) = _
      rw [← Complex.coe_smul b (Complex.I • y), smul_smul]
    rw [hFactor]
    calc
      _ ≤ b^2 / 2 * ‖z‖ := hTaylor
      _ ≤ b^2 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg b]) (norm_nonneg _)
      _ ≤ |K L| * b^2 := by rw [mul_comm (b^2)]; exact mul_le_mul_of_nonneg_right (hzN.trans hZ) (sq_nonneg _)

end QG.Scalar.Dynamics.Radiation

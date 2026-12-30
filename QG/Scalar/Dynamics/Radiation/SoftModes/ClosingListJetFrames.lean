import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetPowerRun
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetTrack

/-! The impulse and wait frames of the signed power-small pulse paths. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private idealImpulseLabDrift idealImpulseTranslated from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ} {x : Realized c}

/-- Comoving labels of the same path, including its actual incident label. -/
def powerLabel (L : ℝ) (X : ℕ → Amp) (j : ℕ) : Amp := dilate L⁻¹ (X j)

theorem PulsePowerRun.powerFrames {w : SplittingWindows N c} {S : Sectors H}
    {B₀ : ℕ → Op H} {A : Shear c} {T L b G : ℝ} {a Y v : Amp} {q d : ℕ}
    {X : ℕ → Amp} {θ : ℕ → ℝ} (h : PulsePowerRun w S B₀ A T a L b G q d 11 Y v X θ)
    (hL : 1 ≤ L) (_ha : Annular a) :
    (∀ j ≤ 11, Amplitude (powerLabel L X j)) ∧
    (∀ j, j = 2 ∨ j = 8 →
      let e := (b : ℂ) • innerPulseImpulseEdge T a L j
      powerLabel L X (j+1) =ᵐ[volume] idealImpulseExit A L (powerLabel L X j) e ∧
        θ j = idealImpulseAngle A L (powerLabel L X j) e) ∧
    (powerLabel L X 6 = freeFlight T (powerLabel L X 5) ∧ θ 5 = 0) := by
  have hl := zero_lt_one.trans_le hL
  refine ⟨fun j hj => dilate_valid (inv_pos.mpr hl) (h.jet j hj).valid,?_,?_⟩
  · intro j hj e
    obtain ⟨he,hθ⟩ := (h.path j (by omega)).impulse hj
    refine ⟨?_,hθ⟩
    unfold powerLabel idealImpulseExit idealImpulseLabDrift idealImpulseTranslated
    rw [dilate_inverse hl]
    exact dilate_congr_amp (inv_pos.mpr hl) he
  · obtain ⟨he,hθ⟩ := (h.path 5 (by decide)).wait rfl
    refine ⟨?_,hθ⟩
    unfold powerLabel
    rw [he, ← flight_dilate (inv_pos.mpr hl), inv_mul_cancel_left₀ hl.ne']

set_option maxHeartbeats 1300000 in
/-- The translated impulses at their actual power-small labels have one
subpower graph price, independent of the incident pulse jet and its depth. -/
theorem powerImpulse_prices (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (T : ℝ) {a : Amp} (ha : Annular a)
    (d : ℕ) (hd : 32 ≤ d) (k : ℕ) :
    ∃ G : ℝ → ℝ, (∀ L, 1 ≤ G L) ∧ subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) →
        ∀ (V : Fin 2 → ℝ → Unitary x.H x.H) {N : ℕ} {w : SplittingWindows N c}
          {B₀ : ℕ → Op x.H} {q : ℕ} {Y v : Amp} {G₀ : ℝ} {X : ℕ → Amp} {θ : ℕ → ℝ},
        PulsePowerRun w S B₀ A T a L b G₀ q d 11 Y v X θ →
        ∀ {j : ℕ}, (j = 2 ∨ j = 8) → ∀ {u : x.H.E} {R D : ℝ},
        (∀ m ≤ max 1 k, x.F.energy.graphBound m u (R^m*D)) →
        let z := idealMovingLetter S (innerPulseLetter x A S B V T a L b) (powerLabel L X) θ j u
        z = (idealImpulseQuadratic A (zero_lt_one.trans_le hL) (innerPulseImpulseEdge T a L j)).action S B b u ∧
          ‖z - innerPulseLetter x A S B V T a L 0 j u‖ ≤ G L * |b| * R * D ∧
          ∀ m ≤ k, x.F.energy.graphBound m z (G L * R^m * D) := by
  obtain ⟨δ,M,hδ,hδM,hSupp⟩ := ha.2.2
  obtain ⟨C,G,hC,hG,hCG,hGG,hPrice⟩ :=
    innerPulseImpulse_prices A S B hF ha.1 hδ (hδ.trans hδM).le hSupp k
  refine ⟨G,hG,hGG,?_⟩
  filter_upwards [pulse_subpower_power d (by omega) hCG] with L hSmall
  intro hL b hb V N w B₀ q Y v G₀ X θ hRun j hj u R D hGraph
  have hl := zero_lt_one.trans_le hL
  have hTiny : C L * |b| ≤ 1 := by
    rw [← abs_of_nonneg (hC L)]
    exact (hSmall hb).trans (Real.rpow_le_one_of_one_le_of_nonpos hL
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)))
  obtain ⟨hValid,hImpulse,-⟩ := hRun.powerFrames hL ha
  let e := (b : ℂ) • innerPulseImpulseEdge T a L j
  let f := idealImpulseExit A L (powerLabel L X j) e
  let labels := Function.update (powerLabel L X) (j+1) f
  have he : Amplitude e := amplitude_smul _ (innerPulseImpulseEdge_valid hl ha.1 hj)
  have hf : Amplitude f := idealImpulseExit_valid A hl (hValid j (by omega)) he
  have hDisp := S.displacement_congr (hValid (j+1) (by omega)) hf (hImpulse j hj).1
  have hIn : labels j = powerLabel L X j := Function.update_of_ne (by omega) _ _
  have hOut : labels (j+1) = f := Function.update_self _ _ _
  have hFrame : idealMovingLetter S (innerPulseLetter x A S B V T a L b) (powerLabel L X) θ j u =
      idealMovingLetter S (innerPulseLetter x A S B V T a L b) labels θ j u := by
    rw [idealMovingLetter,idealMovingLetter,hIn,hOut,hDisp]
  dsimp only
  rw [hFrame]
  exact hPrice V T hl b hTiny labels θ hj (by rw [hIn]; exact hValid j (by omega))
    (by rw [hOut,hIn]) (by rw [hIn]; exact (hImpulse j hj).2) hGraph

end QG.Scalar.Dynamics.Radiation

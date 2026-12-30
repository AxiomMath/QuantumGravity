import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPairRate
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

/-! The mixed and square terms of high first variations on the joint core. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private broad_regular_add broad_regular_mono
  from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous
open private broad_real_smul_symmetric broad_anticommutator_symmetric
  from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}

local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

private theorem jet_line_broad {f g : Amp} {t : Amp → ℝ} {U : EndJ} {C : ℝ}
    (h : NewtonJetLine completedSectors f t g U C) : BroadLine c g U := by
  obtain ⟨X, hX⟩ := ordinaryStone_exists completedSectors h.valid
  exact ⟨h.valid, h.weighted, ⟨X, hX, h.stone X hX⟩⟩

variable (c) in
private theorem high_line_pair_rate (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ G : Spectrum completedHilbert, G = J ∨ G = E → BroadPairRate c G p K := by
  obtain ⟨KJ, hKJ, hJoint⟩ := broad_pair_rate c J p (Or.inl rfl)
  obtain ⟨KE, _, hFree⟩ := broad_pair_rate c E p (Or.inr rfl)
  refine ⟨max KJ KE, hKJ.trans (le_max_left _ _), ?_⟩
  intro G hG
  rcases hG with rfl | rfl
  · intro f g A B hA hB
    exact (hJoint hA hB).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro f g A B hA hB
    exact (hFree hA hB).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
  {T S : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}

attribute [local irreducible] BroadRegular

private theorem high_line_scaled_pair {B Q W D : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (h : HighExpansion c I L y T t B Q) (h' : HighExpansion c I L y S u W D) (a : ℝ) :
    (∀ᶠ n in atTop, BroadHamiltonian J I (fun s => (a : ℂ) • (B n s * W n s + W n s * B n s))) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
        BroadImaginary J G p ((a : ℂ) • (B n s * W n s + W n s * B n s)) (C n)) := by
  obtain ⟨CB, hCB, hLineB⟩ := h.line
  obtain ⟨CW, hCW, hLineW⟩ := h'.line
  have hLines : ∀ᶠ n in atTop, ∀ s ∈ I, ∃ f g : Amp,
      BroadLine c f (B n s) ∧ BroadLine c g (W n s) ∧
      (∀ p, normAmp (weightAmp (labelWeight p) f) ≤ |CB n p|) ∧
      (∀ p, normAmp (weightAmp (labelWeight p) g) ≤ |CW n p|) := by
    filter_upwards [hLineB, hLineW] with n hB hW
    intro s hs
    obtain ⟨f, hf, hfBound⟩ := hB s hs
    obtain ⟨g, hg, hgBound⟩ := hW s hs
    exact ⟨f, g, jet_line_broad hf, jet_line_broad hg,
      fun p => (hfBound p).trans (le_abs_self _), fun p => (hgBound p).trans (le_abs_self _)⟩
  constructor
  · have hJ : (J).nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
    filter_upwards [h.regular, h'.regular, hLines] with n hB hW hLine
    have hBW : BroadRegular J I 2 (fun s => B n s * W n s) :=
      @high_regular_mul completedHilbert J I hJ 1 1 (B n) (W n) hB hW
    have hWB : BroadRegular J I 2 (fun s => W n s * B n s) :=
      @high_regular_mul completedHilbert J I hJ 1 1 (W n) (B n) hW hB
    have hReg : BroadRegular J I 3 (fun s => B n s * W n s + W n s * B n s) :=
      broad_regular_mono hJ (by decide : 2 ≤ 3) (broad_regular_add hBW hWB)
    unfold BroadRegular at hReg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨_, _, hf, hg, _, _⟩ := hLine s hs
      obtain ⟨_, _, hfGraph⟩ := hf.action
      obtain ⟨_, _, hgGraph⟩ := hg.action
      exact broad_real_smul_symmetric a
        (broad_anticommutator_symmetric (broad_graph_symmetric hfGraph) (broad_graph_symmetric hgGraph))
    · intro v
      change ContinuousOn (fun s => (a : ℂ) • ((B n s * W n s + W n s * B n s) v).val) I
      have hConst : ContinuousOn (fun _ : ℝ => (a : ℂ)) I := continuousOn_const
      exact hConst.smul (hReg.1 v)
    · intro m
      obtain ⟨C, hC, hBound⟩ := hReg.2 m
      exact ⟨‖(a : ℂ)‖ * C, mul_nonneg (norm_nonneg _) hC,
        fun s hs => movingCoreBound_smul (a : ℂ) (hBound s hs)⟩
    · intro p _
      obtain ⟨K, hK, hRate⟩ := broad_pair_rate c J p (Or.inl rfl)
      refine ⟨|a| * (K * |CB n (p+1)| * |CW n (p+1)|), by positivity, ?_⟩
      intro s hs
      obtain ⟨_, _, hf, hg, hfBound, hgBound⟩ := hLine s hs
      exact (hRate.mixed hK hf hg (hfBound (p+1)) (hgBound (p+1))).smul a
  · intro p _
    obtain ⟨K, hK, hRate⟩ := high_line_pair_rate c p
    have hLog : Tendsto (Real.log ∘ L) atTop atTop := Real.tendsto_log_atTop.comp hL
    have hConst (b : ℝ) : subpower atTop (Real.log ∘ L) (fun _ => b) 0 :=
      outgoing_subpower_of_comp hLog (radialSubpower_const b)
    have hAbsB : subpower atTop (Real.log ∘ L) (fun n => |CB n (p+1)|) 0 := by
      simpa only [subpower, abs_abs] using hCB (p+1)
    have hAbsW : subpower atTop (Real.log ∘ L) (fun n => |CW n (p+1)|) 0 := by
      simpa only [subpower, abs_abs] using hCW (p+1)
    refine ⟨fun n => |a| * (K * |CB n (p+1)| * |CW n (p+1)|), ?_, ?_⟩
    · exact closing_pair_subpower_mul hLog (hConst |a|)
        (closing_pair_subpower_mul hLog (closing_pair_subpower_mul hLog (hConst K) hAbsB) hAbsW)
    · filter_upwards [hLines] with n hLine
      intro s hs G hG
      obtain ⟨_, _, hf, hg, hfBound, hgBound⟩ := hLine s hs
      exact (BroadPairRate.mixed (hRate G hG) hK hf hg (hfBound (p+1)) (hgBound (p+1))).smul a

/-- Two first variations have a symmetric mixed term with a single log-subpower
form price for both spectra at each order, uniformly over the time set. -/
theorem high_line_pair {B Q W D : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (h : HighExpansion c I L y T t B Q) (h' : HighExpansion c I L y S u W D) :
    (∀ᶠ n in atTop, BroadHamiltonian J I (fun s => B n s * W n s + W n s * B n s)) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
        BroadImaginary J G p (B n s * W n s + W n s * B n s) (C n)) := by
  simpa only [Complex.ofReal_one, one_smul] using high_line_scaled_pair hL h h' 1

/-- The square of a first variation has the same controls on the joint core. -/
theorem high_line_square {B Q : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (h : HighExpansion c I L y T t B Q) :
    (∀ᶠ n in atTop, BroadHamiltonian J I (fun s => B n s * B n s)) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
        BroadImaginary J G p (B n s * B n s) (C n)) := by
  have hHalf (A : EndJ) : ((1 / 2 : ℝ) : ℂ) • (A + A) = A := by
    rw [← two_smul ℂ A, smul_smul]
    norm_num
  simpa only [hHalf] using high_line_scaled_pair hL h h (1/2)

end QG.Scalar.Fields

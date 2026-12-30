import QG.Scalar.Fields.Newton.Readings.HighScalar
import QG.Scalar.Fields.Newton.Spin.HighLinePair

/-! The real time-dependent coefficients of the ordered products
preserve the two form estimates of the quadratic generator. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private broad_regular_smul from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- The two quadratic clauses of HighExpansion, also used on products
of first variations inside a single physical copy. -/
def HighQuadratic (c : Constants) (I : Set ℝ) (L : ℕ → ℝ)
    (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))) : Prop :=
  (∀ᶠ n in atTop, BroadHamiltonian (completedSectors.jointEnergy c.hbar 1) I (A n)) ∧
    ∀ p : ℕ, 1 ≤ p → ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∀ G : Spectrum completedHilbert,
        G = completedSectors.jointEnergy c.hbar 1 ∨ G = (completedSectors.fock c.hbar).energy →
        BroadImaginary (completedSectors.jointEnergy c.hbar 1) G p (A n s) (C n)

theorem HighExpansion.forms (h : HighExpansion c I L y T t B D) :
    HighQuadratic c I L D := ⟨h.quadratic,h.form⟩

namespace HighQuadratic

theorem add (h : HighQuadratic c I L D) (g : HighQuadratic c I L Q)
    (hL : Tendsto L atTop atTop) : HighQuadratic c I L (fun n s => D n s + Q n s) := by
  refine ⟨(h.1.and g.1).mono fun _ H => H.1.add H.2,?_⟩
  intro p hp
  obtain ⟨C,hC,hc⟩ := h.2 p hp
  obtain ⟨A,hA,ha⟩ := g.2 p hp
  refine ⟨_,high_subpower_add (Real.tendsto_log_atTop.comp hL) hC hA,?_⟩
  filter_upwards [hc,ha] with n hd hq
  exact fun s hs G hG => (hd s hs G hG).add (hq s hs G hG)

theorem smul (h : HighQuadratic c I L D) {a : ℕ → ℝ → ℝ} (ha : HighScalar I L a)
    (hL : Tendsto L atTop atTop) (hI : IsCompact I) :
    HighQuadratic c I L (fun n s => (a n s:ℂ) • D n s) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  constructor
  · filter_upwards [h.1,ha.continuous,hc] with n hn hCont hPrice
    have hr : BroadRegular J I 3 (D n) := ⟨hn.continuous,hn.graph⟩
    have hReg := broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hCont) hr
    refine ⟨fun s hs => (hn.symmetric s hs).smul (Complex.conj_ofReal _),hReg.1,hReg.2,?_⟩
    intro p hp
    obtain ⟨K,hK,hf⟩ := hn.paired p hp
    refine ⟨|C n| * K,by positivity,fun s hs => ((hf s hs).smul (a n s)).mono ?_⟩
    exact mul_le_mul_of_nonneg_right ((hPrice s hs).trans (le_abs_self _)) hK
  · intro p hp
    obtain ⟨F,hF,hf⟩ := h.2 p hp
    refine ⟨_,closing_pair_subpower_mul (Real.tendsto_log_atTop.comp hL) hC
      (high_subpower_abs hF),?_⟩
    filter_upwards [hc,hf] with n hn hForm
    intro s hs G hG
    refine ((hForm s hs G hG).smul (a n s)).mono ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hn s hs) (abs_nonneg _))

end HighQuadratic

/-- In the ordered product PTP both mixed orders are present. -/
theorem high_sandwich_quadratic (hL : Tendsto L atTop atTop) (hI : IsCompact I)
    (h : HighExpansion c I L y T t B D) (g : HighExpansion c I L y U u W Q) :
    HighQuadratic c I L (fun n s =>
      newtonCubicSecond (t n (toAmp c (y n s))) (u n (toAmp c (y n s)))
        (B n s) (D n s) (W n s) (Q n s)) := by
  have hp : HighQuadratic c I L (fun n s => B n s * W n s + W n s * B n s) :=
    high_line_pair hL h g
  have hs : HighQuadratic c I L (fun n s => B n s * B n s) := high_line_square hL h
  have two : HighScalar I L (fun _ _ => 2) :=
    HighScalar.constant (high_subpower_const (Real.tendsto_log_atTop.comp hL) 2)
  have h₁ := (g.forms.smul (h.value.square hL) hL hI).add (hp.smul h.value hL hI) hL
  have h₂ := hs.add (h.forms.smul (two.mul h.value hL) hL hI) hL
  exact h₁.add (h₂.smul g.value hL hI) hL

end QG.Scalar.Fields

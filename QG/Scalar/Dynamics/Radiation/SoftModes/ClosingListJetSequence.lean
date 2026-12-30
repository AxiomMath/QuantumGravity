import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetPowerRun
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficient
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! Composition data for the quadratic jets of closing pulses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private PulsePowerLetterPath.mono pulsePowerJet_second_congr from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetPowerRun
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ}

/-- The second coefficient at a pulse exit, with its original support and
the incoming coefficient carried through the signed wait. -/
def powerHistoryNext (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L : ℝ) (v : Amp) : Amp :=
  (pulseRegion L (pulseDepth 11)).indicator (pulseSecond w S B A T a L 11) +
    freeFlight (L*T) v

/-- Peel successive closing pulses from the history and retain each
letter path, including its phase and its actual incident displacement. -/
def PowerHistory (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H) (A : Shear c)
    (L b G : ℝ) (q d : ℕ) (Y v : Amp) (h : History) (Z V : Amp) : Prop :=
  match h with
  | [] => Z = Y ∧ V = v
  | [(z,T)] =>
    ∃ X θ, PulsePowerRun w S B A T (amplitude c.hbar z) L b G q d 11 Y v X θ ∧
      Z = X 11 ∧ V = powerHistoryNext w S B A T (amplitude c.hbar z) L v
  | (z,T) :: (u,t) :: tail =>
    ∃ hz : Annular (amplitude c.hbar z), ∃ X θ,
      PulsePowerRun w S B A T (amplitude c.hbar z) L b G q d 11 Y v X θ ∧
      PowerHistory w S B A L b G (q+d*11) d (X 11)
        (powerHistoryNext w S B A T (amplitude c.hbar z) L v) (closingRest c T z hz u t tail) Z V
termination_by h.length
decreasing_by simp [closingRest]

theorem PulsePowerRun.mono {w : SplittingWindows N c} {S : Sectors H}
    {B : ℕ → Op H} {A : Shear c} {T L b G K : ℝ} {a Y v : Amp} {q d p : ℕ}
    {X : ℕ → Amp} {θ : ℕ → ℝ} (h : PulsePowerRun w S B A T a L b G q d p Y v X θ)
    (hL : 0 ≤ L) (hG : G ≤ K) : PulsePowerRun w S B A T a L b K q d p Y v X θ :=
  ⟨h.start, fun j hj => (h.jet j hj).mono hL hG,
    fun j hj => PulsePowerLetterPath.mono (h.path j hj) hL hG⟩

theorem PowerHistory.mono {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    {A : Shear c} {L b G K : ℝ} {q d : ℕ} {Y v Z V : Amp} {h : History}
    (hHistory : PowerHistory w S B A L b G q d Y v h Z V) (hL : 0 ≤ L) (hG : G ≤ K) :
    PowerHistory w S B A L b K q d Y v h Z V := by
  match h with
  | [] => simpa only [PowerHistory] using hHistory
  | [(z,T)] =>
    rw [PowerHistory] at hHistory ⊢
    obtain ⟨X,θ,hX,hZ,hV⟩ := hHistory
    exact ⟨X,θ,hX.mono hL hG,hZ,hV⟩
  | (z,T) :: (u,t) :: tail =>
    rw [PowerHistory] at hHistory ⊢
    obtain ⟨hz,X,θ,hX,hRest⟩ := hHistory
    exact ⟨hz,X,θ,hX.mono hL hG,hRest.mono hL hG⟩
termination_by h.length
decreasing_by simp [closingRest]

private theorem powerHistoryEnergy_add (c : Constants) (L : ℝ) (f g : Amp) :
    pulseEnergy c L (f + g) = pulseEnergy c L f + pulseEnergy c L g := by
  rw [pulseEnergy,dilate_add_amp,smul_add,toEnergy_add,pulseEnergy,pulseEnergy]

private theorem powerHistoryEnergy_flight (c : Constants) {L : ℝ} (hL : 0 < L) (T : ℝ) (v : Amp) :
    pulseEnergy c L (freeFlight (L*T) v) = freeFlight T (pulseEnergy c L v) := by
  have h := flight_dilate (inv_pos.mpr hL) (L*T) v
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h
  unfold pulseEnergy
  rw [← h, ← toEnergy_flight]
  congr 1
  funext k i
  simp only [freeFlight,Pi.smul_apply,Complex.real_smul]
  ring

theorem powerHistoryNext_energy (w : SplittingWindows N c) (S : Sectors H)
    (B : ℕ → Op H) (A : Shear c) (T : ℝ) (a : Amp) {L : ℝ} (hL : 0 < L) (v : Amp) :
    pulseEnergy c L (powerHistoryNext w S B A T a L v) =
      pulseCoefficient w S B A T a L + freeFlight T (pulseEnergy c L v) := by
  rw [powerHistoryNext,powerHistoryEnergy_add,powerHistoryEnergy_flight c hL,pulseCoefficient]

/-- At large scales the cutoff used for the next input changes the
local second coefficient only on a Lebesgue null set. -/
theorem pulsePowerRun_exit (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H) (hB : PulseContacts P R ρ w S B)
    (A : Shear c) (T : ℝ) {a : Amp} (ha : Annular a) (q : ℕ) (hq : 2 ≤ q)
    (d : ℕ) (hd : 32 ≤ d) :
    ∀ᶠ L : ℝ in atTop, ∀ {b G : ℝ} {Y v : Amp} {X : ℕ → Amp} {θ : ℕ → ℝ},
      PulsePowerRun w S B A T a L b G q d 11 Y v X θ →
      (∀ k ∉ pulseRegion L q, v k = 0) →
      PulseJet L b G (q+d*11) 0 (powerHistoryNext w S B A T a L v) (X 11) ∧
      (∀ k ∉ pulseRegion L (q+d*11), powerHistoryNext w S B A T a L v k = 0) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), idealPulsePrimitive_coefficient P R hρ hρ₀ hρ₁ w S B hB A T ha]
    with L hL hPrimitive
  intro b G Y v X θ hX hv
  obtain ⟨_,hPrimitive⟩ := hPrimitive.exists
  have hCut : pulseSecond w S B A T a L 11 =ᵐ[volume]
      (pulseRegion L (pulseDepth 11)).indicator (pulseSecond w S B A T a L 11) := by
    filter_upwards [hPrimitive.2.1,hPrimitive.2.2.1] with k hSupp hEq
    by_cases hk : k ∈ pulseRegion L (pulseDepth 11)
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk, ← hEq, hSupp hk]
  have hJet : PulseJet L b G (q+d*11) 0
      (pulseSecond w S B A T a L 11 + freeFlight (L*T) v) (X 11) := by
    simpa only [show pulseLeading T a 11 = 0 from rfl,pulseLab_zero,
      ite_eq_right (by decide : ¬ (11:ℕ) ≤ 5)] using hX.jet 11 le_rfl
  refine ⟨pulsePowerJet_second_congr hJet (hCut.add EventuallyEq.rfl), ?_⟩
  intro k hk
  have hSmall : pulseDepth 11 ≤ q+d*11 := by unfold pulseDepth; omega
  have hLarge : q ≤ q+d*11 := by omega
  have hk' := mt (@pulseRegion_mono L hL _ _ hSmall k) hk
  have hv' := hv k (mt (@pulseRegion_mono L hL _ _ hLarge k) hk)
  rw [powerHistoryNext,Pi.add_apply,indicator_of_notMem hk',zero_add]
  funext i
  simp [freeFlight,hv']

end QG.Scalar.Dynamics.Radiation

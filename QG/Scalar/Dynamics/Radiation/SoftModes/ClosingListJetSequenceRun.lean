import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-! Uniform quadratic paths for every fixed freely closing history. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ}

private theorem powerHistory_step (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (B : ℕ → Op H) (hB : PulseContacts P R ρ w S B) (T : ℝ) {a : Amp} (ha : Annular a)
    (q : ℕ) (hq : 2 ≤ q) (d : ℕ) (hd : 32 ≤ d) {G₀ : ℝ → ℝ} (hG₀ : subpower atTop id G₀ 0) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L : ℝ in atTop,
      1 ≤ G L ∧ ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) → ∀ {Y v : Amp},
        PulseJet L b (G₀ L) q 0 v Y → (∀ k ∉ pulseRegion L q, v k = 0) →
        ∃ X θ, PulsePowerRun w S B A T a L b (G L) q d 11 Y v X θ ∧
          PulseJet L b (G L) (q+d*11) 0 (powerHistoryNext w S B A T a L v) (X 11) ∧
          (∀ k ∉ pulseRegion L (q+d*11), powerHistoryNext w S B A T a L v k = 0) := by
  obtain ⟨G,hG,hRun⟩ := pulsePowerRun_exists P R hρ hρ₀ hρ₁ w S A B₀ T ha q hq d
    (by omega) hG₀ 11 le_rfl
  refine ⟨G,hG,?_⟩
  filter_upwards [hRun,pulsePowerRun_exit P R hρ hρ₀ hρ₁ w S B hB A T ha q hq d hd]
    with L hRun hExit
  refine ⟨hRun.1,?_⟩
  intro b hb Y v hY hv
  obtain ⟨X,θ,hX⟩ := hRun.2 hB hb hY
  exact ⟨X,θ,hX,hExit hX hv⟩

set_option maxHeartbeats 2200000 in
/-- Follow the actual incident jet through the freely closing history.
The final energy coefficient includes the incoming coefficient flown over
the duration of the entire history. -/
theorem powerHistory_exists (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (B : ℕ → Op H) (hB : PulseContacts P R ρ w S B)
    (q : ℕ) (hq : 2 ≤ q) (d : ℕ) (hd : 32 ≤ d) (h : History) (hh : closing c h)
    {G₀ : ℝ → ℝ} (hG₀ : subpower atTop id G₀ 0) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L : ℝ in atTop,
      1 ≤ G L ∧ ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) → ∀ {Y v : Amp},
        PulseJet L b (G₀ L) q 0 v Y → (∀ k ∉ pulseRegion L q, v k = 0) →
        ∃ Z V, PowerHistory w S B A L b (G L) q d Y v h Z V ∧
          PulseJet L b (G L) (q+d*11*h.length) 0 V Z ∧
          (∀ k ∉ pulseRegion L (q+d*11*h.length), V k = 0) ∧
          pulseEnergy c L V = freeFlight (duration h) (pulseEnergy c L v) +
            closingListCoefficient c w S B A L 0 h := by
  match h with
  | [] =>
    have hAbs : subpower atTop id (fun L => |G₀ L|) 0 := by
      intro ε hε
      simpa only [abs_abs] using hG₀ ε hε
    let G (L : ℝ) := 1 + |G₀ L|
    refine ⟨G,freePrice_add (radialSubpower_const 1) hAbs,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    refine ⟨le_add_of_nonneg_right (abs_nonneg _),?_⟩
    intro b hb Y v hY hv
    have hCost : G₀ L ≤ G L := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨Y,v,?_,?_,?_,?_⟩
    · rw [PowerHistory]
      exact ⟨rfl,rfl⟩
    · simpa using hY.mono hL hCost
    · simpa using hv
    · simp [duration,closingListCoefficient,freeFlight_zero]
  | [(z,T)] =>
    have hz := hh.1 (z,T) (by simp)
    obtain ⟨G,hG,hStep⟩ := powerHistory_step P R hρ hρ₀ hρ₁ w S A B₀ B hB T hz q hq d hd hG₀
    refine ⟨G,hG,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),hStep] with L hL hStep
    refine ⟨hStep.1,?_⟩
    intro b hb Y v hY hv
    obtain ⟨X,θ,hX,hExit,hSupp⟩ := hStep.2 hb hY hv
    refine ⟨X 11,powerHistoryNext w S B A T (amplitude c.hbar z) L v,?_,?_,?_,?_⟩
    · rw [PowerHistory]
      exact ⟨X,θ,hX,rfl,rfl⟩
    · simpa using hExit
    · simpa using hSupp
    · rw [powerHistoryNext_energy w S B A T (amplitude c.hbar z) hL v]
      simp [duration,closingListCoefficient,freeFlight_zero,add_comm]
  | (z,T) :: (u,t) :: tail =>
    have hz := hh.1 (z,T) (by simp)
    let rest := closingRest c T z hz u t tail
    have hRest : closing c rest := closingRest_closing hz hh
    obtain ⟨G,hG,hStep⟩ := powerHistory_step P R hρ hρ₀ hρ₁ w S A B₀ B hB T hz q hq d hd hG₀
    obtain ⟨K,hK,hTail⟩ := powerHistory_exists P R hρ hρ₀ hρ₁ w S A B₀ B hB
      (q+d*11) (by omega) d hd rest hRest hG
    refine ⟨fun L => G L + K L,freePrice_add hG hK,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),hStep,hTail] with L hL hStep hTail
    have hGK : G L ≤ G L + K L := le_add_of_nonneg_right (zero_le_one.trans hTail.1)
    have hKG : K L ≤ G L + K L := le_add_of_nonneg_left (zero_le_one.trans hStep.1)
    refine ⟨hStep.1.trans hGK,?_⟩
    intro b hb Y v hY hv
    obtain ⟨X,θ,hX,hExit,hSupp⟩ := hStep.2 hb hY hv
    obtain ⟨Z,V,hHistory,hJet,hVS,hEnergy⟩ := hTail.2 hb hExit hSupp
    have hLength : ((z,T) :: (u,t) :: tail).length = rest.length + 1 := by simp [rest,closingRest]
    have hDepth : (q+d*11) + d*11*rest.length = q+d*11*((z,T) :: (u,t) :: tail).length := by
      rw [hLength,Nat.mul_add,Nat.mul_one]
      ac_rfl
    refine ⟨Z,V,?_,?_,?_,?_⟩
    · rw [PowerHistory]
      exact ⟨hz,X,θ,hX.mono hL.le hGK,hHistory.mono hL.le hKG⟩
    · rw [← hDepth]
      exact hJet.mono hL.le hKG
    · rwa [← hDepth]
    · rw [hEnergy,powerHistoryNext_energy w S B A T (amplitude c.hbar z) hL v,
        freeFlight_add_amp, ← freeFlight_add_time]
      have hDuration : T + duration rest = duration ((z,T) :: (u,t) :: tail) := rfl
      rw [hDuration]
      have hCoeff : closingListCoefficient c w S B A L 0 ((z,T) :: (u,t) :: tail) =
          freeFlight (duration rest) (pulseCoefficient w S B A T (amplitude c.hbar z) L) +
            closingListCoefficient c w S B A L 0 rest := by
        simp only [rest,closingRest,closingListCoefficient,zero_add,amplitude_sub_label,
          cancelPulse_amplitude,sub_neg_eq_add,add_comm (amplitude c.hbar u),duration,
          List.map_cons,List.sum_cons]
      rw [hCoeff]
      abel
termination_by h.length
decreasing_by simp [closingRest]

end QG.Scalar.Dynamics.Radiation

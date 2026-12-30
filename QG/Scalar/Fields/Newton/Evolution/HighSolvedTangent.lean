import QG.Scalar.Fields.Newton.Evolution.HighSolvedScreen
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! The fixed-date fluctuation of the physical signed Hamiltonian.
The covariance holds for every joint-flow realization, on the same
quadratic coefficient as the expansion of the installed bank. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry (AmpCore amplitudePoint TangentBound)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n))

include ha hWide hAngular hL hb hx hFloor hLive

/-- A physical arc for either sign of the wait along the entire
shrinking family. There is no choice of subsequence here. -/
theorem high_selected_arcs (t : ℝ) :
    ∃ (y z : ℕ → ℝ → Amp) (grad : ℕ → Amp → Amp),
      (∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s)))) ∧
      ∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n) := by
  classical
  obtain ⟨δ,hδ,hSolve⟩ := high_selected_solution S trial ha hWide hAngular
  have hSmall := ((high_live_energy_tendsto c hx.input hb 6).const_mul
    (1+(|t|+1))).eventually_le_const (by simpa only [mul_zero] using hδ : (1+(|t|+1))*0 < δ)
  have hGood : ∀ᶠ n in atTop, ∃ (y z : ℝ → Amp) (grad : Amp → Amp) (hl : 0 < L n),
      HighSolvedArc S trial hl (B n) (x n) |t| y z grad := by
    filter_upwards [hL.eventually hSolve,hL.eventually_gt_atTop 0,hSmall,hFloor,hLive]
      with n hN hl hs hf hB
    obtain ⟨y,z,g,h⟩ := hN hl (abs_nonneg t) (hx.input.valid n) (hx.input.weighted n) hs hf.2 hB
    exact ⟨y,z,g,hl,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGood
  choose! y z g h using hN
  refine ⟨y,fun n => if N ≤ n then z n else 0,g,?_,?_⟩
  · intro n s
    dsimp only
    by_cases hn : N ≤ n
    · rw [ite_eq_left hn]
      obtain ⟨_,H⟩ := h n hn
      exact ⟨(H.labels s).2,H.weighted s⟩
    · have hZero : toAmp c 0 = 0 := by
        funext k
        simp [toAmp,weightedAmp]
      rw [ite_eq_right hn,Pi.zero_apply,hZero]
      exact ⟨zero_amplitude,(broad_input_zero b).weighted n⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_left hn]
    exact h n hn

include hArc windows hRate hW

/-- On the moving entries of this solution the full fitted tangent
and the signed equation use the same dates and the same bank. -/
theorem high_solved_tangent
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (z n (s n)))) :
    BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t ∧
    BroadTrialTangent S trial L B z t := by
  classical
  have arc : BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t := by
    refine ⟨hEntry,?_,?_,?_,?_⟩
    · filter_upwards [hArc] with n hn s
      obtain ⟨_,h⟩ := hn
      exact ⟨(h.labels s).1,(h.labels s).2,h.collar s⟩
    · filter_upwards [hArc] with n hn
      obtain ⟨_,h⟩ := hn
      exact h.continuous
    · filter_upwards [hArc] with n hn
      obtain ⟨_,h⟩ := hn
      exact h.start
    · filter_upwards [hArc] with n hn s hs
      obtain ⟨_,h⟩ := hn
      have hSub := uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans (abs_nonneg t)))
        (abs_le.mp (le_refl |t|))
      exact h.equation s (abs_le.mpr (hSub hs))
  obtain ⟨U,Q,hVar,hSecond,hExpansion⟩ := high_live_path S trial windows hRate hW hL hb hx
    hFloor hLive (I := uIcc 0 t) isCompact_uIcc nonempty_uIcc hEntry arc.path arc.continuous
  refine ⟨arc,U,Q,hExpansion,?_⟩
  intro V hV
  let Screen n := HighScreenFlow c t (fun r => highFreeEnergy c + Q n r) (V n 0 t)
  let W (n : ℕ) := if h : Nonempty (Screen n) then (Classical.choice h).tangent else Geometry.tangentId
  have hScreen : ∀ᶠ n in atTop, ∃ H : Screen n, W n = H.tangent := by
    filter_upwards [high_screen_flow hVar hV] with n hn
    have hN : Nonempty (Screen n) := hn _ right_mem_uIcc
    exact ⟨Classical.choice hN,dite_eq_left hN⟩
  have h := high_solved_convergence S trial ha hWide hAngular hL
    (high_live_energy_tendsto c hx.input hb 6) (hFloor.mono fun _ hn => hn.2)
    hLive hArc (s := fun _ => t) (.of_forall fun _ => le_rfl)
    hSecond (V := fun n => V n 0 t) (W := W) hScreen
  exact h.2.2 tendsto_const_nhds

end QG.Scalar.Fields

import QG.Scalar.Fields.Newton.Activation.HighSelectedRow
import QG.Scalar.Fields.Newton.Activation.HighJetSum
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

/-! The normalized signed interaction on the common incident bank of at most two dyads. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {I : Set ℝ} {L : ℕ → ℝ} {b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {y : ℕ → ℝ → Amp}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))

include trial in
/-- The incident centre chooses a single bank independently of the path,
the date, the ball radius and the order of the expansion. -/
theorem high_live_bank (L : ℕ → ℝ) (x : ℕ → Amp) :
    ∃ B : ℕ → Finset ℕ, ∀ n, 0 < L n*xNorm 0 (toEnergy c (x n))^2 →
      HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n) := by
  classical
  let d n := L n*xNorm 0 (toEnergy c (x n))^2
  refine ⟨fun n => if h : 0 < d n then (high_live_exists S trial h).choose else ∅,?_⟩
  intro n hn
  change 0 < d n at hn
  simp only [dite_eq_left hn]
  exact (high_live_exists S trial hn).choose_spec

include windows hRate hW hL hFloor hLive

private theorem high_live_jet (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hI : IsCompact I) (hNonempty : I.Nonempty)
    (hShell : ∀ i : ℕ → ℕ, (∀ᶠ n in atTop, i n ∈ B n) →
      HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y ∧
      (∀ᶠ n in atTop, ∀ s ∈ I, L n^(99/100:ℝ)/4 ≤ L n*xNorm 0 (y n s)^2) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
        BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n)))) :
    HighJet c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
      (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) := by
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL).eventually_ge_atTop
    (2*(c.mass*S.blocks.a))
  refine high_jet_sum (T := fun _ i => trial.stages.rows S.design i)
    (t := fun n i f => newtonSignedValue S.design trial.stages f (L n) i)
    hL hI (show 0 < c.mass*S.blocks.a from trial.bounds.scale_pos)
    (d₀ := fun n => L n*xNorm 0 (toEnergy c (x n))^2)
    ((hLarge.and (hFloor.and hLive)).mono fun _ h => ⟨h.1.trans h.2.1.2,h.2.2⟩) ?_
  intro i hi
  obtain ⟨hCurve,hClock,hInterval⟩ := hShell i hi
  have hNear := (high_orbit_scale S hW hL hFloor (hLive.and hi) hCap).mono fun _ h => h.1
  exact high_selected_row S trial windows hRate hL hNear hI hNonempty hCurve hClock hInterval

/-- The ordered bank and all its displacement coefficients on a bounded
orbit. The incoming strength is allowed to be identically one. -/
theorem high_orbit_path
    (hBound : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, ∀ s, xNorm 2 (y n s) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hI : IsCompact I) (hNonempty : I.Nonempty)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))) :
    HighJet c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
      (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) :=
  high_live_jet S trial windows hRate hW hL hFloor hLive hCap hI hNonempty fun _ hi =>
    high_orbit_curve S hW hL hFloor (hLive.and hi) hBound hCap hSmall hEntry hPath hContinuous

/-- The same expansion at a bounded incident label, with the exact
time insertion taken before evolving the column. -/
theorem high_orbit_incident
    (hBound : ∀ᶠ n in atTop, |b n| ≤ 1) (hx : BroadEntry c L b x)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n)) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hI : IsCompact I) (hNonempty : I.Nonempty) :
    let y (n : ℕ) (_ : ℝ) := toEnergy c (x n)
    HighJet c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
      (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) := by
  intro y
  refine high_orbit_path S trial windows hRate hW hL hFloor hLive (y := y)
    hBound hCap (hSmall.mono fun _ hn _ => hn) hI hNonempty
    (fun _ => QG.Scalar.Dynamics.Einstein.orbit_entry_energy hx) ?_
    (by dsimp [y]; exact .of_forall fun _ => ⟨continuous_const,fun _ => continuous_const⟩)
  have hy := (QG.Scalar.Dynamics.Einstein.orbit_entry_labels S.design.windows hL (high_orbit_entry hBound hx)).2.1
  filter_upwards [hy.smooth,hL.eventually_ge_atTop 0] with n hs hl s
  have hd : 0 ≤ L n*xNorm 0 (toEnergy c (x n))^2 := mul_nonneg hl (sq_nonneg _)
  exact ⟨hs.1,hs.2,by constructor <;> linarith only [hd]⟩

include hb hx

/-- The signed interaction on the actual moving centre, extended
constantly outside the segment when necessary. -/
theorem high_live_path (hI : IsCompact I) (hNonempty : I.Nonempty)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))) :
    HighJet c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
      (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) :=
  high_live_jet S trial windows hRate hW hL hFloor hLive (high_live_cap hb hx) hI hNonempty fun _ hi =>
    high_live_curve S hW hL hb hx hFloor (hLive.and hi) hEntry hPath hContinuous

/-- At the incident centre, BroadEntry and the two high floors alone
supply the curve, its weighted amplitudes and both exclusions. -/
theorem high_live_incident (hI : IsCompact I) (hNonempty : I.Nonempty) :
    let y (n : ℕ) (_ : ℝ) := toEnergy c (x n)
    ∃ U Q, HighExpansion c I L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
      (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U Q := by
  intro y
  apply HighJet.expansion
  refine high_live_jet S trial windows hRate hW hL hFloor hLive (high_live_cap hb hx) hI hNonempty ?_
  intro i hi
  refine ⟨high_live_constant S hW hL hb hx hFloor (hLive.and hi) I,?_,
    fun _ hφ _ _ => (hx.labels hL hb S.design.windows).2.comp hφ⟩
  filter_upwards [hFloor,hL.eventually_ge_atTop 0] with n hn hl s _
  exact (div_le_self (Real.rpow_nonneg hl _) (by norm_num : (1:ℝ) ≤ 4)).trans hn.2

end QG.Scalar.Fields

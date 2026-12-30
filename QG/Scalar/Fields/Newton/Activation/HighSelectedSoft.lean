import QG.Scalar.Fields.Newton.Activation.HighSelectedCopy
import QG.Scalar.Fields.Newton.Activation.HighInnerProfiles
import QG.Scalar.Fields.Newton.Activation.NewtonGramDyad

/-! The signed correction and the installed two-edge middle on one moving dyad. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open private high_near_radius_top from QG.Scalar.Fields.Newton.Spin.HighRawSelected
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}

/-- The scalar signed middle, using precisely the word selected by the dyad. -/
def highSelectedSoftValue (i : ℕ) (f : Amp) (L : ℝ) : ℝ :=
  if hi : S.blocks.trialPower ≤ i then
    let j := ⟨S.design.windows.stage (scale i), (trial.stages.onset i hi).choose⟩
    newtonGramSoftValue (trial.stages.words j) f L (scale i)
      (newtonDyadWick S.design S.blocks.a (fun k => bits k) ℓ f L i)
  else 0

theorem high_selected_late (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n)) :
    ∀ᶠ n in atTop, S.blocks.trialPower ≤ i n := by
  filter_upwards [(high_near_radius_top hL hNear).eventually_ge_atTop
    (scale S.blocks.trialPower)] with n hn
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hn

/-- Both copies are evaluated at the same stage. The first sine surrounds their difference,
with the sign and coefficient of `sp:II:qu:ordered`. -/
theorem high_selected_soft
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I) (hNonempty : I.Nonempty)
    (curve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y) :
    HighJet c I L y (fun n => newtonGramMiddle S.design trial.stages (i n))
      (fun n f => highSelectedSoftValue S trial (i n) f (L n)) := by
  have edge (q : ℝ) := high_selected_copy S trial windows hRate hL hNear
    hI hNonempty curve (q := q)
  obtain ⟨first,sine⟩ := edge 1 (.inl rfl) le_rfl
  have second := (edge 2 (.inr rfl) (by norm_num)).1
  apply (high_jet_soft hL hI sine first second).congr
  filter_upwards [high_selected_late S hL hNear,high_raw_selected_valid S trial hL hNear]
    with n hi hn
  have hv : validStage (fun k => bits k) ℓ (S.design.windows.stage (scale (i n))) ∧
      1 ≤ scale (i n) :=
    ⟨⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩,hn.2.2.2.2⟩
  let P := trial.stages
  let F := S.fit.region.profiles
  have hF : F = highInnerTrialProfiles F :=
    high_inner_trial_profiles F (congrArg Profiles.step P.profiles)
      (congrArg Profiles.turn P.profiles) (congrArg Profiles.lambda P.profiles)
  let r := scale (i n)
  let j := S.design.windows.stage r
  have hj : trial.stages.first ≤ S.design.windows.stage (scale (i n)) :=
    (trial.stages.onset (i n) hi).choose
  let W := P.words ⟨j, hj⟩
  constructor
  · erw [newtonGramMiddle, trialOrderedGramDyadic, dite_eq_left hi]
    simp only [highSelectedCopy, highEdgeOps, dite_eq_left hv,
      highSelectedPolynomials, dite_eq_left hj]
    let gram (G : Profiles) :=
      trialOrderedGramSoft S.core.fullSignedRealization G j (P.start.trans hj) S.blocks.a_pos
        hv.2 (P.lower j hj) (P.upper j hj) W.saturation W.slack (ℓ j) (P.widths j hj)
        (trialOrderedEinsteinTerms c j)
    change gram trialProfiles = gram F
    calc
      gram trialProfiles = gram (highInnerTrialProfiles F) := rfl
      _ = gram F := congrArg gram hF.symm
  · intro f
    have hCenter (q : ℝ) :
        newtonOrderedCenter c S.fit.region.profiles (S.design.windows.stage (scale (i n)))
            q (scale (i n)) (trialOrderedHeight (bits (S.design.windows.stage (scale (i n))))) f (L n) =
          newtonOrderedCenter c trialProfiles j q r (trialOrderedHeight (bits j)) f (L n) := by
      change newtonOrderedCenter c F j q r (trialOrderedHeight (bits j)) f (L n) = _
      rw [hF]
      rfl
    simp only [highSelectedPolynomials, dite_eq_left hj, highSelectedSoftValue,
      dite_eq_left hi, newtonGramSoftValue, hCenter]
    rfl

end QG.Scalar.Fields

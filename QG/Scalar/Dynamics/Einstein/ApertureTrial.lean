import QG.Scalar.Fields.Newton.Angular.HighAngularStages
import QG.Scalar.Integration.Propagation.RegisteredConeFit
import QG.Scalar.Dynamics.Einstein.ApertureFamily

/-! `sp:II:qu:cone`, `sp:II:actual-trial`. The angular tolerance is read off the installed
active region. The weak C³ estimate tests the polynomials used by both spectral decisions.
-/

noncomputable section
open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition Scattering Fields Canonical Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- A paid ordered trial on the actual fit. Keep the radial tapers,
the two polynomials, the inverse aperture price and the joint resolution
together so the two decisions can be used after selecting the delays. -/
def ApertureTrial {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ} {d : Design c M}
    (fit : UpperClock.Fit d V) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) (C₀ : ℝ) : Prop :=
  let A := fit.region
  let F := A.profiles
  let a := V.blocks.a
  let m := V.blocks.trialPower
  F.step = trialProfiles.step ∧ F.turn = trialProfiles.turn ∧
    F.lambda = trialProfiles.lambda ∧ F.epsilon ≤ trialProfiles.epsilon ∧
  ∃ b₀ > (0:ℝ), ∃ (J : ℕ) (hJ : 3 ≤ J)
    (hb : ∀ j ≥ J, 0 < (b j : ℝ)) (hbj : ∀ j ≥ J, (b j : ℝ) ≤ (j : ℝ)^18)
    (hℓ : ∀ j ≥ J, 0 < ℓ j)
    (T : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x F A.a_pos C₀ b₀ (c.mass/4800) (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hℓ j j.property) (trialOrderedEinsteinTerms c j)),
    (∀ j, (T j).controls ∧ HighAngularPrice c a (hJ.trans j.property)
      (hb j j.property) (hbj j j.property) (hℓ j j.property) (T j).saturation (F.epsilon j)) ∧
    (∀ r ≥ scale m, ∃ hj : J ≤ d.windows.stage r,
      let j := ⟨d.windows.stage r, hj⟩
      (T j).onset ≤ r ∧ trialOrderedGramCutWidth c j 1
        (T j).saturation (T j).slack (j.val^4) ≤ r ∧
      Real.exp ((j.val:ℝ)^4) ≤ r ∧ coneWidthPrice F j ≤ r) ∧
    ∃ onset : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
        (T ⟨d.windows.stage (scale i),hj⟩).onset ≤ scale i,
      let rows := fun i => if m ≤ i then
        trialOrderedGramShell x (trialOrderedExteriorTaper_measurable d.windows i) d A i
          (trialOrderedGramDyadic x d A (fun j => b j) ℓ (trialOrderedEinsteinTerms c)
            hJ hb hbj hℓ T onset i)
        else 0
      ∃ (G : TrialShellBounds x.F.energy rows (c.mass*a) (24*(c.mass/4800)/c.mass))
        (R : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A G), fit.flat = R.joint

/-- Recover the schedule used to price the exteriors before deciding
the two clocks. This reads the inverse width on the entire radial tail. -/
theorem ApertureTrial.schedule {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ} {d : Design c M}
    {fit : UpperClock.Fit d V} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    (h : ApertureTrial fit b ℓ C)
    (chosen : fit.region.profiles = selectedAperture c V.blocks.a (fun j => b j) ℓ C) :
    ApertureSchedule c V.blocks.a (fun j => b j) ℓ C
      d.windows V.blocks.trialPower fit.region.profiles := by
  obtain ⟨step,turn,lam,_,_,_,_,_,_,_,_,_,_,paid,_⟩ := h
  refine ⟨step,turn,lam,.inr ⟨chosen,?_⟩⟩
  intro r hr
  obtain ⟨_,_,_,_,width⟩ := paid r hr
  exact width

end QG.Scalar.Dynamics.Einstein

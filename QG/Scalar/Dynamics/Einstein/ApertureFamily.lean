import QG.Scalar.Dynamics.Einstein.ApertureBound
import QG.Scalar.Dynamics.Einstein.ApertureComparison
import QG.Scalar.Integration.Propagation.RegisteredConeMesh

/-! The choice of angular profile depends on the free data, widths
and polynomials. It precedes the laboratory comparison and all costs
used to select the physical mesh. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Scattering Fields Canonical.CellRegion Canonical.RadialDelay
open Scattering.RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice cone_taper_subpower)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Admissibility on all sufficiently late controlled polynomials.
The first stage and the onsets are chosen before the windows. -/
def ApertureFamily {c : Constants} (x : Realized c) (a : ℝ) (b ℓ : ℕ → ℝ)
    (C : ℝ) (F : Profiles) : Prop :=
  F.step = trialProfiles.step ∧ F.turn = trialProfiles.turn ∧
  F.lambda = trialProfiles.lambda ∧ F.epsilon ≤ trialProfiles.epsilon ∧
  ∃ (ha : 0 < a) (b₀ : ℝ) (_ : 0 < b₀) (J : ℕ) (hJ : 3 ≤ J)
    (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
    (hℓ : ∀ j ≥ J, 0 < ℓ j)
    (T : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x F ha C b₀ (c.mass/4800) (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hℓ j j.property) (trialOrderedEinsteinTerms c j)),
    ∀ j, (T j).controls ∧ ApertureBound c a (hJ.trans j.property)
      (hb j j.property) (hbj j j.property) (hℓ j j.property) (T j).saturation (F.epsilon j)

/-- A single choice on the common free realization, so each exterior
price may be specified before the spectrum and the two decisions. -/
def selectedAperture (c : Constants) (a : ℝ) (b ℓ : ℕ → ℝ) (C : ℝ) : Profiles :=
  if h : ∃ F, ApertureFamily (base c) a b ℓ C F then h.choose else trialProfiles

variable {c : Constants} {a C : ℝ} {b ℓ : ℕ → ℝ} {F : Profiles}

/-- Every comparison has the same selected aperture. -/
theorem aperture_family_before (σ : Comparison completedHilbert)
    (h : ∃ G, ApertureFamily (base c) a b ℓ C G) :
    ApertureFamily (before c σ) a b ℓ C (selectedAperture c a b ℓ C) := by
  rw [selectedAperture,dite_eq_left h]
  obtain ⟨step,turn,lam,eps,ha,b₀,hb₀,J,hJ,hb,hbj,hℓ,T,jets⟩ := h.choose_spec
  exact ⟨step,turn,lam,eps,ha,b₀,hb₀,J,hJ,hb,hbj,hℓ,fun j => apertureComparison σ (T j),
    fun j => ⟨apertureComparison_controls σ (T j) (jets j).1,(jets j).2⟩⟩

/-- The original profile and the selected angular tolerance have the
same three radial tapers. The paid branch carries its inverse width. -/
structure ApertureSchedule (c : Constants) (a : ℝ) (b ℓ : ℕ → ℝ) (C : ℝ)
    (W : Windows) (m : ℕ) (F : Profiles) : Prop where
  step : F.step = trialProfiles.step
  turn : F.turn = trialProfiles.turn
  lambda : F.lambda = trialProfiles.lambda
  price : F = trialProfiles ∨ (F = selectedAperture c a b ℓ C ∧
    ∀ r ≥ scale m, coneWidthPrice F (W.stage r) ≤ r)

namespace ApertureSchedule

variable {W : Windows} {m : ℕ}

theorem original (h : F = trialProfiles) : ApertureSchedule c a b ℓ C W m F := by
  subst F
  exact ⟨rfl,rfl,rfl,.inl rfl⟩

/-- Take both prices before selecting a design or a compact set of
incident data. The stage index is unchanged. -/
theorem bound (h : ApertureSchedule c a b ℓ C W m F) (cost : Profiles → ℝ) :
    cost F ≤ max (cost trialProfiles) (cost (selectedAperture c a b ℓ C)) := by
  rcases h.price with h | ⟨h,_⟩
  · rw [h]
    exact le_max_left _ _
  · rw [h]
    exact le_max_right _ _

/-- Uniform on the whole measured radial interval under the same
exponential stage bound as on the original trial. -/
theorem taper (h : ApertureSchedule c a b ℓ C W m F) {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ r ≥ scale m, r ≤ B*L → Real.exp ((W.stage r : ℝ)^4) ≤ r →
      1 + (F.epsilon (W.stage r))⁻¹ ≤ L^δ := by
  rcases h.price with h | ⟨_,paid⟩
  · subst F
    filter_upwards [newton_taper_subpower hB hδ] with L price r _ hr hExp
    exact (price _ (hExp.trans hr)).2
  · filter_upwards [cone_taper_subpower F hB hδ] with L price r hm hr hExp
    exact (price _ (hExp.trans hr) ((paid r hm).trans hr)).2

end ApertureSchedule

end QG.Scalar.Dynamics.Einstein

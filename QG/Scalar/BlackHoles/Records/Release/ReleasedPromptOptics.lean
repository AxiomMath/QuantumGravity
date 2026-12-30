import QG.Scalar.BlackHoles.Records.Release.ReleasedInstalledAge
import QG.Scalar.BlackHoles.Records.Release.ReleasedInstalledTransfer
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptTransmission

/-! Construct the explicit released optics on the given travel solution
and bound the time displacement on the entire physical shutter. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Optics lightSource lossless)
open QG.Canonical.ReleasedColumn (opticalSquare)
open QG.Scalar.Barriers
open QG.Scalar.Evaporation.ClockJoinStoppedPromptTransmission (explicit_shutter_transport_fit)

namespace QG.Scalar.Records

variable {F : Barrier} {c : Constants} {x : Realized c} {w : ScalarModel.Field x}
variable {J : ℝ} {f : Factors x} {B : QG.Canonical.BH.System w f J F}

/-- This single lower dyad suffices for the travel ODE, the aperture
comparison and the full half-dyad time buffer. -/
def releasePromptFloor (E : Family F) : ℕ :=
  max (aperture_rate_ready_at_schedule_floor E).choose
    (explicit_shutter_transport_fit (E := E)).choose

variable (hFloor : releasePromptFloor B.designs ≤ B.clock.s.floor)
variable {l : Tag} (hl : QG.Canonical.BH.valid B.clock.s l)

include hFloor hl in
private theorem release_light_source :
    let g := lightSource B.travel (total l) (prompt l)
    (∀ v, 0 ≤ g v) ∧ Integrable g ∧ (∫ v, g v) ≤ total l / M l - 0.97 := by
  have hr := (aperture_rate_ready_at_schedule_floor B.designs).choose_spec B.clock.s
    ((le_max_left _ _).trans hFloor) l.1 hl.1 (total l) hl.2.1
  have hd := apertureTravel_density_mem_of_rate_ready B.travel hl.1 hl.2.1 hr.1 hr.2
  obtain ⟨hn, hi, hm, _⟩ := travel_light B.travel hl hd
  exact ⟨hn, hi, hm⟩

/-- Choose the shutter, stage and switch of the optical proof on
the given system, including labels at the bottom of the schedule. -/
def releasePromptOptics (h : releasePromptFloor B.designs ≤ B.clock.s.floor)
    (a : Tag) (ha : QG.Canonical.BH.valid B.clock.s a) : Optics B.travel a := by
  have he := (label_factors ha).1
  have hm := (label_factors ha).2.2.1
  have hk := (label_factors ha).2.2.2
  have ht := release_light_source (B := B) h ha
  exact apertureOptics hk hm fun U v hv =>
    (aperture_path_slope (b := B.travel) he hm ht.2.1 ht.1
      (ht.2.2.trans (by linarith)) ((by positivity : 0 < K a / 4).trans hv.1)).2

theorem releasePromptOptics_windows :
    InstalledWindowEquations (B := B) (releasePromptOptics (B := B) hFloor) :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

include hFloor hl in
/-- The displacement bound applies on the whole real line, in particular
at an opening later than the powered working-age interval. -/
theorem releasePromptOptics_fit (y : Optics B.travel l) (hy : y.shut = apertureShut l)
    (U v : ℝ) :
    0 < deriv (y.coordinate U) v ∧ |y.coordinate U v - v| ≤ r l.1 / 2 := by
  have ht := release_light_source (B := B) hFloor hl
  exact (explicit_shutter_transport_fit (E := B.designs)).choose_spec
    ((le_max_right _ _).trans hFloor) hl ht.1 ht.2.1 ht.2.2 y hy U v

/-- The installed two-output flight and every physical square test
are on the same travel and use the same switch. -/
theorem releasePromptOptics_lossless :
    lossless (releasePromptOptics (B := B) hFloor l hl) ∧
      ∀ u, opticalSquare (releasePromptOptics (B := B) hFloor l hl) u := by
  let y := releasePromptOptics (B := B) hFloor l hl
  have hp (U v : ℝ) : 0 < deriv (y.coordinate U) v :=
    (releasePromptOptics_fit (B := B) hFloor hl y rfl U v).1
  exact ⟨aperture_lossless_of_positive y fun U _ => hp U,
    fun u => aperture_opticalSquare y (hp (u / M l))⟩

end QG.Scalar.Records

import QG.Scalar.BlackHoles.Barriers.RadialWaves.LateMask
import QG.Canonical.BlackHoles.Relative

/-! Assemble the late profiles with the common static design and supplied material
and response data. The stage may be chosen independently of the radius schedule. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.Late (Profile calibrated exhausts)
open QG.Scalar.Records (degreeLines degreeLines_complete)

namespace QG.Scalar.Barriers

/-- A collar strictly between the larger inward bound and the Schwarzschild radius. -/
def lateCollar (d : Taper) : ℝ := (max 1.98 d.collar + 2) / 2

theorem lateCollar_spec (d : Taper) :
    max 1.98 d.collar < lateCollar d ∧ lateCollar d < 2 := by
  have hd : max (1.98 : ℝ) d.collar < 2 := max_lt_iff.mpr ⟨by norm_num, d.limits.2.2⟩
  constructor <;> unfold lateCollar <;> linarith only [hd]

/-- Package one supplied static stage and its calibrated response. The controls,
taper, interpolation and response are the supplied data. -/
def lateProfileAt {F : Barrier} (E : Exhaustion F) (n : ℕ)
    (material : QG.Canonical.MaterialDomain.Controls)
    (taper β : ℝ → ℝ) (htaper : step taper 1 2) (hβ : step β 3 5)
    (Q : ModeIndex → ℝ → ℝ → Plane)
    (hQ : ∀ i ∈ degreeLines n, ∀ k > 0,
      calibrated F i k (lateCollar (E.design n)) (E.static n).b β (Q i k)) :
    QG.Canonical.BH.Late.Profile F where
  material := material
  stage := n
  design := E.design n
  S := E.static n
  collar := lateCollar (E.design n)
  range := lateCollar_spec (E.design n)
  X := 2 * (E.design n).D + 1
  edge := lt_add_of_pos_right _ zero_lt_one
  taper := taper
  outer := htaper
  β := β
  interpolation := hβ
  mask := lateMask n
  list := degreeLines n
  complete := degreeLines_complete n
  smooth := fun i => ⟨lateMask_positiveBand n i, lateMask_off_list n i, lateMask_bounds n i⟩
  Q := Q
  relative := hQ

/-- A default stage on the whole radius line. Slower cofinal stages can also be
supplied to the exhaustion theorem. -/
def lateStage (R : ℝ) : ℕ := ⌊R⌋₊

theorem lateStage_tendsto : Tendsto lateStage atTop atTop :=
  tendsto_nat_floor_atTop

/-- The common static equality holds at every radius, and any cofinal stage
choice eventually passes each compact positive band exactly. -/
theorem lateProfileAt_exhausts {F : Barrier} (E : Exhaustion F)
    {stage : ℝ → ℕ} (hstage : Tendsto stage atTop atTop)
    (material : ℝ → QG.Canonical.MaterialDomain.Controls)
    (taper β : ℝ → ℝ) (htaper : step taper 1 2) (hβ : step β 3 5)
    (Q : ℝ → ModeIndex → ℝ → ℝ → Plane)
    (hQ : ∀ R, ∀ i ∈ degreeLines (stage R), ∀ k > 0,
      calibrated F i k (lateCollar (E.design (stage R))) (E.static (stage R)).b β (Q R i k)) :
    exhausts E (fun R => lateProfileAt E (stage R) (material R) taper β htaper hβ (Q R) (hQ R)) := by
  refine ⟨hstage, Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), ?_⟩
  intro i a b ha _
  exact hstage.eventually (lateMask_eventually_one i (b := b) ha)

end QG.Scalar.Barriers

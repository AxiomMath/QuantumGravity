import QG.Scalar.Laboratory.Communication.Offers.StageController
import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Dials.LabCircleWeight

/-! Choose the speed cutoff, pulse and common Fourier rank before
the width, mesh, aperture, calendar or support is selected. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.Timing

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c}

/-- The squared pilot tail on this stage. -/
def pilotTail (k : ℕ) : ℝ := 90 / (linkCount k : ℝ) ^ 28

theorem pilotTail_pos (k : ℕ) : 0 < pilotTail k := by
  unfold pilotTail linkCount
  positivity

/-- A stage fixes all its controller choices on the unit geometry.
The weight allowance is common to the main and supplementary presets. -/
structure StageDesign (w : Field x) (k : ℕ) where
  H : SparePlan x (linkCount k)
  E : Equipment w 1 (linkCount k)
  F : Canonical.Spares.Frame E.D H.m
  hq : F.q = H.Q.q
  hp : F.p = H.Q.p
  L₀ : ℝ
  hL : 0 < L₀
  rate : ∀ s u, u ∈ Icc (-1 : ℝ) 4 →
    ∑ i ∈ StageLayout.pilotModes (linkCount k),
      |deriv (PresetTable.means E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset F) s i) u| ≤ L₀
  M : ℝ
  κ : ℝ
  η : ℝ
  hM : 0 < M
  hκ : 0 < κ
  hη : 0 < η
  half : η ≤ 1 / 2
  small : 2 * η ^ 2 < tolerance k ^ 2
  tail : η ≤ pilotTail k
  error : L₀ * (3 / M) * 5 + κ ≤ Real.sqrt (pilotTail k)
  P : UnitTable E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset F) F (tolerance k) M 1 κ (tolerance k)
  use : ∀ s, uses (P s).circle (StageParity.drive E.D 1)
  r : ℕ
  weight : ∀ s, 1 - η ≤ (P s).circle.weight r
  K : UnitController E (fun _ => QG.Scalar.Laboratory.labSpareVacuumReset F) F P 1 η r

variable {w : Field x} {k : ℕ}

def StageDesign.encoding (A : StageDesign w k) :=
  AlignedReset.occupationEnumeration (StageIndex (linkCount k)) A.H.m A.r

/-- Use the pilot rate of this equipment. A larger Fourier rank can then
pay for any positive common deficit, even when the circle tolerance is larger. -/
theorem exists_stageDesign (w : Field x) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (k : ℕ) :
    ∃ A : StageDesign w k, A.E.a = a ∧ A.E.B = S ∧ A.E.b = b := by
  obtain ⟨H,E,F,ha,hS,hb,hq,hp,hSelect⟩ := exists_stageController w a S b hx k
  let install : Program → State x.H := fun _ => QG.Scalar.Laboratory.labSpareVacuumReset F
  obtain ⟨L₀,hL,hRate⟩ := PresetTable.exists_uniform_pilot_rate E install
  let γ := Real.sqrt (pilotTail k)
  have hγ : 0 < γ := Real.sqrt_pos.mpr (pilotTail_pos k)
  let M := 30 * L₀ / γ
  let κ := γ / 2
  let η := min (pilotTail k) (min (1 / 2) (tolerance k / 4))
  have hM : 0 < M := by unfold M; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  have hδ : 0 < tolerance k := by unfold tolerance linkCount; positivity
  have hη : 0 < η := lt_min (pilotTail_pos k) (lt_min (by norm_num) (by positivity))
  have hHalf : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hSmall : 2 * η ^ 2 < tolerance k ^ 2 := by
    have hu : η ≤ tolerance k / 4 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [pow_le_pow_left₀ hη.le hu 2, sq_pos_of_pos hδ]
  have hError : L₀ * (3 / M) * 5 + κ ≤ γ := by
    apply le_of_eq
    unfold M κ
    field_simp
    ring
  obtain ⟨P,hUse,_,hStock⟩ := hSelect M hM 1 zero_lt_one κ hκ (tolerance k) hδ
  let _ : Finite Preset := Fields.preset_finite
  have hw : ∀ᶠ r : ℕ in atTop, ∀ s, 1 - η < (P s).circle.weight r :=
    eventually_all.mpr fun s =>
      (QG.Scalar.Laboratory.labCircle_weight_tendsto (P s).circle).eventually_const_lt (by linarith)
  obtain ⟨r,hRank,hWeight⟩ := ((hStock η hη).and hw).exists
  obtain ⟨K⟩ := hRank 1 zero_lt_one
  exact ⟨⟨H,E,F,hq,hp,L₀,hL,hRate E install,M,κ,η,hM,hκ,hη,hHalf,hSmall,
    min_le_left _ _,hError,P,hUse,r,fun s => (hWeight s).le,K⟩,ha,hS,hb⟩

end QG.Scalar.Measurements.Laboratory

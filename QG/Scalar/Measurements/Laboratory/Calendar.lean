import QG.Scalar.Laboratory.Controls.LabRegisteredCalendar
import QG.Scalar.Integration.Operations.ScheduledCarrier
import QG.Scalar.Measurements.Survey.Apparatus.PilotTrigger

/-! A single preplacement stage for the two timetables and their local trials. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

def linkCount (k : ℕ) := 4 * (k + 1)
def graphOrder (k : ℕ) := k + 5
def tolerance (k : ℕ) := 2002 / (linkCount k : ℝ)

/-- These bounds are fixed with the design, before choosing a dyad or a placement.
The radius and dimension may overestimate the eventual physical aperture. -/
structure Budget (k : ℕ) where
  width : ℝ
  pos : 0 < width
  narrow : width ≤ tolerance k
  steps : ℕ
  mesh : linkCount k ^ 6 ≤ steps
  resolves : 1 ≤ steps * width
  radius : ℝ
  dimension : ℕ

namespace Budget

variable {k : ℕ} (b : Budget k)

def ready (j : ℕ) : Prop :=
  2 ≤ j ∧ (j : ℝ)⁻¹ ≤ b.width ∧
    (b.radius + b.dimension + b.steps) ^ graphOrder k ≤ (j : ℝ)

theorem eventually_ready : ∀ᶠ j in atTop, b.ready j := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop 2).and
    (((tendsto_inv_atTop_zero.comp hj).eventually_le_const b.pos).and
      (hj.eventually_ge_atTop _))

theorem priced {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (h : b.ready j) (Z : Aperture w j d) (hr : Z.R ≤ b.radius) (hd : d ≤ b.dimension) :
    pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width := by
  refine ⟨b.mesh, b.resolves, le_trans ?_ h.2.2⟩
  have hR : 0 ≤ Z.R := zero_le_one.trans Z.finite.1
  exact pow_le_pow_left₀ (by positivity) (by gcongr) _

end Budget

/-- The calendar retains the original stage indices. -/
structure Calendar where
  raw : QG.Scalar.Integration.LabCalendar
  level : raw.level = id
  links_top : Tendsto raw.links atTop atTop
  quarter_top : Tendsto raw.quarter atTop atTop
  slow : subpower atTop physicalS (fun j => (raw.links j : ℝ)) 0

namespace Calendar

variable (D : Calendar)

def stage (j : ℕ) := D.raw.quarter j - 1
def q (j : ℕ) := graphOrder (D.stage j)
def δ (j : ℕ) := tolerance (D.stage j)

theorem stage_succ (j : ℕ) : D.stage j + 1 = D.raw.quarter j :=
  Nat.sub_add_cancel (D.raw.quarter_pos j)

theorem links (j : ℕ) : linkCount (D.stage j) = D.raw.links j := by
  rw [linkCount, stage_succ, QG.Scalar.Integration.LabCalendar.links]

theorem span (j : ℕ) : D.raw.span j = physicalS j := by
  rw [QG.Scalar.Integration.LabCalendar.span, D.level]
  rfl

theorem divisible (j : ℕ) : 4 ∣ D.raw.links j := ⟨_, rfl⟩

theorem stage_top : Tendsto D.stage atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [D.quarter_top.eventually_ge_atTop (a + 1)] with j hj
  exact Nat.le_sub_one_of_lt hj

theorem q_top : Tendsto D.q atTop atTop :=
  (tendsto_add_atTop_nat 5).comp D.stage_top

theorem tolerance_eq (j : ℕ) : D.δ j = 2002 / (D.raw.links j : ℝ) := by
  rw [δ, tolerance, links]

theorem positive (j : ℕ) : 0 < D.δ j := by
  rw [tolerance_eq]
  have hn : 0 < D.raw.links j := (by decide : 0 < 4).trans_le (D.raw.links_ge j)
  positivity

theorem tolerance_zero : Tendsto D.δ atTop (𝓝[>] 0) := by
  have hn : Tendsto (fun j => (D.raw.links j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp D.links_top
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(hn.const_div_atTop 2002).congr (fun j => (D.tolerance_eq j).symm),
      .of_forall D.positive⟩

open private labStage_width from QG.Scalar.Laboratory.Controls.LabRegisteredCalendar

/-- Both pulse brackets and the counted terminal stamp use the selected tolerance. -/
theorem clock_windows :
    ∀ᶠ j in atTop, D.δ j ≤ 1 ∧
      2 * physicalS j / (D.raw.links j : ℝ)^4 <
        D.δ j * window (physicalS j) (D.raw.links j) ∧
      physicalS j * resolution (D.raw.links j) 7 ≤
        D.δ j * window (physicalS j) (D.raw.links j) := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp D.tolerance_zero).1.eventually_le_const zero_lt_one,
    D.stage_top.eventually_ge_atTop 1] with j hj hk
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hn : 1 ≤ D.raw.links j := (by decide : 1 ≤ 4).trans (D.raw.links_ge j)
  have hmin : 2001 / (D.raw.links j : ℝ) ≤ D.δ j := by
    rw [tolerance_eq]
    gcongr
    norm_num
  refine ⟨hj, labStage_width hS hn hmin, ?_⟩
  rw [← links]
  refine (QG.Scalar.Laboratory.staged_clock_resolution hS hk).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [δ, tolerance, linkCount, Nat.cast_mul, Nat.cast_ofNat]
    have hp : 0 < ((D.stage j + 1 : ℕ) : ℝ) := by positivity
    field_simp
    norm_num
  · unfold window cell link
    positivity

theorem adjacent {A : QG.Scalar.Integration.ScheduleInputs} (S : QG.Scalar.Integration.StageSchedule A) {test : ℕ → ℕ → Prop}
    (h : ∀ᶠ j in atTop, test j (D.stage j)) :
    ∀ᶠ r in atTop, test (S.index r) (D.stage (S.index r)) ∧
      test (S.index r + 1) (D.stage (S.index r + 1)) :=
  D.raw.readyAtAdjacentStages S h

end Calendar

/-- At each sufficiently large fixed stage announce all compact-list, dial and
placement tests together. The budget test is paid before selecting the stage.
The same stage survives at the dyad used for the installation. -/
theorem exists_calendar (b : ∀ k, Budget k) (test : ℕ → ℕ → Prop)
    (h : ∀ᶠ k in atTop, ∀ᶠ j in atTop, test j k) :
    ∃ D : Calendar, ∀ᶠ j in atTop, (b (D.stage j)).ready j ∧ test j (D.stage j) := by
  obtain ⟨k₀, hk⟩ := eventually_atTop.mp h
  let ready := fun j k => (b k).ready j ∧ (k₀ ≤ k → test j k)
  have hready (k : ℕ) : ∀ᶠ j in atTop, ready j k := by
    by_cases he : k₀ ≤ k
    · exact (b k).eventually_ready.and ((hk k he).mono fun _ hj _ => hj)
    · exact (b k).eventually_ready.and (.of_forall fun _ hle => (he hle).elim)
  obtain ⟨C, hS, hn, hq, hslow, _, hready⟩ := QG.Scalar.Laboratory.exists_labRegisteredCalendar ready hready
  have hlevel : C.level = id := by
    funext j
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (hS j)
  let D : Calendar := ⟨C, hlevel, hn, hq, hslow⟩
  refine ⟨D, ?_⟩
  filter_upwards [hready, D.stage_top.eventually_ge_atTop k₀] with j hj hlarge
  exact ⟨hj.1, hj.2 hlarge⟩

end QG.Scalar.Measurements.Laboratory

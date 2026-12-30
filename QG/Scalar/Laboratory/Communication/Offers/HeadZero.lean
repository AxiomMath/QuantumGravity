import QG.Scalar.Laboratory.Communication.Offers.CircleProfiles
import QG.Scalar.Laboratory.Controls.LabSpareVacuumReset

/-! The complete circle profile family stays in the supplied zero-clock range. -/

noncomputable section

open AddCircle Set
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step pilotShift)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ} {ε : ℝ}
  {y : Means ι} {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {C : Circle O 1 ε y g dates}

abbrev spareShiftedColumns (F : Canonical.Spares.Frame O m) (y : Means ι) (i : ℕ) : x.H.E :=
  pilotShift A y ((labSpareVacuumReset F).vec i)

theorem spareShiftedColumns_hasSum (F : Canonical.Spares.Frame O m) (y : Means ι) :
    HasSum (fun i => ‖spareShiftedColumns F y i‖ ^ 2) 1 :=
  (labSpareVacuumReset F).trace_one.congr_fun fun i => by rw [spareShiftedColumns, (pilotShift A y).norm_map]

/-- The original continuous profiles, including their zero extension at
the seam, take values in the same zero-clock multiplicity space. -/
theorem circleHeadProfiles_mem_zeroClock (P : Trajectory C)
    (T : Columns x.H (Clock r → ℕ)) (I : Finset ℕ) (V : Set (Op x.H)) (v : ℕ → x.H.E)
    (hSeed : ∀ i, v i ∈ range (T.V 0))
    (hDrive : ∀ z, Commute (projector (T.V 0)) (C.B z))
    (hRow : ∀ R ∈ V, Commute (projector (T.V 0)) R)
    (z : CircleProfileIndex x I V) (p : AddCircle (16 : ℝ)) :
    circleHeadProfiles P I V v z p ∈ range (T.V 0) := by
  rcases z with ⟨i, a⟩ | ⟨⟨⟨i, R⟩, t⟩, a⟩
  · exact labCircleProfileMap_mem_zeroClock P one_pos (v := fun _ => v i) continuous_const
      (fun _ _ => hSeed i) (fun z _ => hDrive z) a p
  · apply labCircleProfileMap_mem_zeroClock P one_pos
      (circleOpenedSeed_continuous P t R (v i)) _ (fun z _ => hDrive z) a p
    intro θ hθ
    exact labCircle_reachedBranch_mem_zeroClock P t.property hθ R (hRow R R.property)
      (fun z _ => hDrive (z / 1 + θ)) (hSeed i)

variable {y : Preset → Means ι} {g : Preset → List (Step ι)} {dates : Preset → List (ℝ × ℝ)}
  {C : ∀ s, Circle O 1 ε (y s) (g s) (dates s)}

abbrev PresetProfileIndex (x : Realized c) (I : Preset → Finset ℕ) (V : Set (Op x.H)) :=
  Σ s : Preset, CircleProfileIndex x (I s) V

theorem presetProfileIndex_compact (I : Preset → Finset ℕ) {V : Set (Op x.H)} (hV : IsCompact V) :
    CompactSpace (PresetProfileIndex x I V) := by
  let _ : Finite Preset := Fields.preset_finite
  let _ (s : Preset) : CompactSpace (CircleProfileIndex x (I s) V) := circleProfileIndex_compact (I s) hV
  infer_instance

/-- Disjoint union over the preset labels of the same finite-head
families. There is no dependence on the later bank or energy cutoff. -/
def presetHeadProfiles (P : ∀ s, Trajectory (C s)) (I : Preset → Finset ℕ)
    (V : Set (Op x.H)) (v : Preset → ℕ → x.H.E) (z : PresetProfileIndex x I V) :
    C(AddCircle (16 : ℝ), x.H.E) :=
  circleHeadProfiles (P z.1) (I z.1) V (v z.1) z.2

theorem presetHeadProfiles_continuous (P : ∀ s, Trajectory (C s)) (I : Preset → Finset ℕ)
    (V : Set (Op x.H)) (v : Preset → ℕ → x.H.E) :
    Continuous (presetHeadProfiles P I V v) :=
  continuous_sigma fun s => circleHeadProfiles_continuous (P s) (I s) V (v s)

theorem presetHeadProfiles_mem_zeroClock (P : ∀ s, Trajectory (C s))
    (T : Columns x.H (Clock r → ℕ)) (I : Preset → Finset ℕ)
    (V : Set (Op x.H)) (v : Preset → ℕ → x.H.E)
    (hSeed : ∀ s i, v s i ∈ range (T.V 0))
    (hDrive : ∀ s z, Commute (projector (T.V 0)) ((C s).B z))
    (hRow : ∀ R ∈ V, Commute (projector (T.V 0)) R)
    (z : PresetProfileIndex x I V) (p : AddCircle (16 : ℝ)) :
    presetHeadProfiles P I V v z p ∈ range (T.V 0) :=
  circleHeadProfiles_mem_zeroClock (P z.1) T (I z.1) V (v z.1) (hSeed z.1) (hDrive z.1) hRow z.2 p

end QG.Scalar.Measurements.Laboratory

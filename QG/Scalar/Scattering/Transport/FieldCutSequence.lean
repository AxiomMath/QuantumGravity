import QG.Scalar.Scattering.Transport.FieldCutBose
import QG.Scalar.Scattering.Transport.FieldSectorPhase

/-! Stability of the scalar tests under bounded changes of input and
finite sums of physical outputs. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c} {u v : ℕ → x.H.E} {A B : Op x.H}

/-- All occupation and spin tests on a moving physical sequence. -/
def FieldCutSequence (x : Realized c) (v : ℕ → x.H.E) : Prop :=
  ∀ (g k : ℕ) (s : Spins k), FieldCutTest c g (fun j q => x.F.wave k (v j) q s)

/-- All bounded sequences of inputs give the scalar tests on this output. -/
def FieldCutAction (x : Realized c) (A : Op x.H) : Prop :=
  ∀ v : ℕ → x.H.E, (∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) → FieldCutSequence x (fun j => A (v j))

theorem fieldCut_bound_op (A : Op x.H) (h : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) :
    ∃ C : ℝ, ∀ j, ‖A (v j)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  exact ⟨‖A‖ * C, fun j => (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC j)
    (norm_nonneg _))⟩

theorem FieldCutSequence.zero : FieldCutSequence x 0 := by
  intro g k s
  refine FieldCutTest.zero.congr fun _ => ?_
  filter_upwards [wave_zero (fieldSectorCoordinates x) k] with q hq
  change x.F.wave k 0 q = 0 at hq
  simp [hq]

theorem FieldCutSequence.add (hu : FieldCutSequence x u) (hv : FieldCutSequence x v) :
    FieldCutSequence x (u + v) := by
  intro g k s
  refine ((hu g k s).add (hv g k s)).congr fun j => ?_
  filter_upwards [(fieldSectorCoordinates x).wave_add k (u j) (v j)] with q hq
  exact (congrFun hq s).symm

theorem FieldCutSequence.smul (hv : FieldCutSequence x v) (a : ℂ) :
    FieldCutSequence x (a • v) := by
  intro g k s
  refine ((hv g k s).mul (measurable_const (a := a)) (fun _ => le_rfl)).congr fun j => ?_
  filter_upwards [(fieldSectorCoordinates x).wave_smul k a (v j)] with q hq
  exact (congrFun hq s).symm

theorem FieldCutSequence.sub (hu : FieldCutSequence x u) (hv : FieldCutSequence x v) :
    FieldCutSequence x (u - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem FieldCutSequence.energyCut (hv : FieldCutSequence x v)
    {E : Set ℝ} (hE : MeasurableSet E) :
    FieldCutSequence x (fun j => x.F.energy.P E (v j)) := by
  intro g k s
  let D := (fun q : Shell k => (freeTotal c.hbar q).1) ⁻¹' E
  have hD : MeasurableSet D :=
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable k)) hE
  refine ((hv g k s).indicator hD).congr fun j => ?_
  filter_upwards [energy_wave x hE k (v j)] with q hq
  by_cases h : q ∈ D
  · change (freeTotal c.hbar q).1 ∈ E at h
    simp [hq, D, h]
  · change (freeTotal c.hbar q).1 ∉ E at h
    simp [hq, D, h]

theorem FieldCutAction.add (hA : FieldCutAction x A) (hB : FieldCutAction x B) :
    FieldCutAction x (A + B) :=
  fun v hv => (hA v hv).add (hB v hv)

theorem FieldCutAction.sub (hA : FieldCutAction x A) (hB : FieldCutAction x B) :
    FieldCutAction x (A - B) :=
  fun v hv => (hA v hv).sub (hB v hv)

theorem FieldCutAction.mul (hA : FieldCutAction x A) (B : Op x.H) :
    FieldCutAction x (A * B) :=
  fun v hv => hA (fun j => B (v j)) (fieldCut_bound_op B hv)

theorem FieldCutEscape.of_displacement {U : Unitary x.H x.H}
    (h : FieldCutAction x (unitaryOp U - 1)) : FieldCutEscape x U := by
  apply FieldCutEscape.of_range
  intro n _ L _ w _ _ hw k _ s
  exact (h w hw).energyCut (measurableSet_Iic (a := L)) n k s

end QG.Scalar.Scattering

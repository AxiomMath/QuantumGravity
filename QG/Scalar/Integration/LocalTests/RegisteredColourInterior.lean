import QG.Scalar.Integration.Splitting.RegisteredColourGuards
import QG.Scalar.Integration.LocalTests.RegisteredColourSeries

/-! Local inputs for the two colours in `sp:I:qu:outer`. The hidden sum is read on finite
counts. Only the difference between the two middle guards needs a bounded representative at
a fixed dyad. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The one hidden sum of a given colour, shared between the two fields.
The first argument of K is the input count bound. -/
structure Hidden (c : Constants) (visible : ℕ) (K : ℕ → ℕ → Op completedHilbert)
    (C : ℝ) : Prop where
  symmetric : ∀ j ≥ visible, ∀ n m (u v : completedHilbert.E),
    finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪K n j u, v⟫_ℂ = ⟪u, K m j v⟫_ℂ
  step : ∀ j ≥ visible, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    finiteCount (base c) (n + 1) (K n j v) ∧ ‖K n j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖
  vacuum : ∀ j ≥ visible, ∀ n (v : completedHilbert.E),
    ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
        (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) v = v →
      K n j v = 0
  motion : ∀ j ≥ visible, ∀ n (M : RadialMotion),
    Function.Commute (Complex.I • K n j : Op completedHilbert) (M.act (base c))

/-- The same sixteen-leg test acts on both sides of every subtraction. -/
structure Position (c : Constants) (first : ℕ) (near : ℕ → Op completedHilbert) : Prop where
  self : ∀ j ≥ first, IsSelfAdjoint (near j)
  count : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    finiteCount (base c) n (near j v)
  contract : ∀ j ≥ first, ∀ v : completedHilbert.E, ‖near j v‖ ≤ ‖v‖
  motion : ∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (near j) (M.act (base c))

/-- The middle compression of Kᵃ_{c,B} − T_c, for one field and one colour. -/
def difference (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (T : ℕ → Op completedHilbert)
    (j : ℕ) : Op completedHilbert :=
  middle c visible stage j * T j * middle c visible stage j

structure Difference (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (T : ℕ → Op completedHilbert) (C : ℝ) : Prop where
  self : ∀ j ≥ first, IsSelfAdjoint (difference c visible stage T j)
  step : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
    finiteCount (base c) (n + 1) (difference c visible stage T j v) ∧
      ‖difference c visible stage T j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖
  motion : ∀ j ≥ first, ∀ M : RadialMotion,
    Function.Commute (Complex.I • T j : Op completedHilbert) (M.act (base c))

private def guard (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) : Op completedHilbert :=
  outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ))

private theorem guard_count (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) n (guard c visible stage j v) := by
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ))
  refine (finiteCount_iff (x := base c) n _).mpr fun m hm => ?_
  have hz := (finiteCount_iff (x := base c) n v).mp hv m hm
  change completedSectors.wave m v =ᵐ[volume] 0 at hz
  change completedSectors.wave m ((A.spectral completedSectors).P {1} v) =ᵐ[volume] 0
  filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) m v,
    hz] with k hk hzero
  change completedSectors.wave m v k = (0 : Spins m → ℂ) at hzero
  rw [hk, hzero, ite_self]
  rfl

/-- The actual Jᵃ_{c,B} between the two energy windows. -/
def interior (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (near T : ℕ → Op completedHilbert) (j : ℕ) : Op completedHilbert :=
  let P := guard c visible stage j
  P * near j * difference c visible stage T j * near j * P

variable {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
variable {near T : ℕ → Op completedHilbert} {C : ℝ}

theorem interior_self (hNear : Position c first near) (hT : Difference c visible first stage T C)
    {j : ℕ} (hj : first ≤ j) : IsSelfAdjoint (interior c visible stage near T j) := by
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ))
  have hP : IsSelfAdjoint (guard c visible stage j) :=
    (A.spectral completedSectors).symm _ (measurableSet_singleton 1)
  simp only [IsSelfAdjoint, interior, star_mul, hP.star_eq, (hNear.self j hj).star_eq,
    (hT.self j hj).star_eq, mul_assoc]

theorem interior_step (hC : 0 ≤ C) (hNear : Position c first near)
    (hT : Difference c visible first stage T C) {j : ℕ} (hj : first ≤ j)
    (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
    finiteCount (base c) (n + 1) (interior c visible stage near T j v) ∧
      ‖interior c visible stage near T j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖ := by
  let P := guard c visible stage j
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ))
  have hP (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
    (fromSpectral (A.spectral completedSectors)).contract (measurableSet_singleton 1) u
  obtain ⟨hn, hbound⟩ := hT.step j hj n _ (hNear.count j hj n _ (guard_count c visible stage j hv))
  exact ⟨guard_count c visible stage j (hNear.count j hj _ _ hn),
    (hP _).trans ((hNear.contract j hj _).trans (hbound.trans
      (mul_le_mul_of_nonneg_left ((hNear.contract j hj _).trans (hP v)) (by positivity))))⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries

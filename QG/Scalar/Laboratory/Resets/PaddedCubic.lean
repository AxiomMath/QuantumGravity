import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows
import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberBound
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin

/-! The variance-one field cubic and its contracted kernels on joined coordinates. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator
open private phaseAt from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {n m : ℕ}

/-- The cubic with the original coefficients on field indices and zero on
every entry involving a memory index. -/
def padCoordinateCubic (m : ℕ) (B : CoordinateCubic n) : CoordinateCubic (n + m) :=
  Fin.addCases (fun i => Fin.addCases (fun j => Fin.addCases (B i j) 0) 0) 0

@[simp] theorem padCoordinateCubic_field (B : CoordinateCubic n) (i j k : Fin n) :
    padCoordinateCubic m B (Fin.castAdd m i) (Fin.castAdd m j) (Fin.castAdd m k) = B i j k := by
  simp [padCoordinateCubic]

@[simp] theorem padCoordinateCubic_memory₁ (B : CoordinateCubic n) (i : Fin m)
    (j k : Fin (n + m)) :
    padCoordinateCubic m B (Fin.natAdd n i) j k = 0 := by
  simp [padCoordinateCubic]

@[simp] theorem padCoordinateCubic_memory₂ (B : CoordinateCubic n) (i k : Fin (n + m))
    (j : Fin m) :
    padCoordinateCubic m B i (Fin.natAdd n j) k = 0 := by
  refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [padCoordinateCubic]

@[simp] theorem padCoordinateCubic_memory₃ (B : CoordinateCubic n) (i j : Fin (n + m))
    (k : Fin m) :
    padCoordinateCubic m B i j (Fin.natAdd n k) = 0 := by
  refine Fin.addCases ?_ ?_ i
  · intro a
    refine Fin.addCases ?_ ?_ j <;> intro b <;> simp [padCoordinateCubic]
  · intro a
    exact padCoordinateCubic_memory₁ B a j _

theorem padCoordinateCubic_symmetric (B : CoordinateCubic n) (hB : CubicSymmetric B) :
    CubicSymmetric (padCoordinateCubic m B) := by
  constructor <;> simp only [Fin.forall_fin_add] <;> simp [hB.1, hB.2]

/-- Restrict a joined coordinate vector to its field block. -/
def joinedFieldCoord (x : Coord (n + m)) : Coord n :=
  WithLp.toLp 2 (fun i => x (Fin.castAdd m i))

theorem wickCubic_padCoordinateCubic (B : CoordinateCubic n) (x : Fin (n + m) → ℝ) :
    wickCubic (padCoordinateCubic m B) x =
      wickCubic B (fun i => x (Fin.castAdd m i)) := by
  simp [wickCubic, Fin.sum_univ_add, wickCubicEntry]

theorem padCoordinateCubic_phaseAt (B : CoordinateCubic n) (t : ℝ) (x : Coord (n + m)) :
    phaseAt (padCoordinateCubic m B) t x = phaseAt B t (joinedFieldCoord x) := by
  rw [phaseAt, wickCubic_padCoordinateCubic, phaseAt]
  rfl

private theorem cubicArgument_measurable (B : CoordinateCubic n) (t : ℝ) :
    Measurable (fun x : Coord n => t * wickCubic B (stdRead n x)) :=
  measurable_const.mul ((wickCubic_measurable B).comp (stdRead n).continuous.measurable)

/-- The original field cubic as a unitary multiplier on Lebesgue L². -/
def coordinateCubicMultiplier (B : CoordinateCubic n) (t : ℝ) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  modulation (fun x => t * wickCubic B (stdRead n x)) (cubicArgument_measurable B t)

theorem coordinateCubicMultiplier_apply_ae (B : CoordinateCubic n) (t : ℝ) (f : Osc n) :
    ∀ᵐ x ∂volume, coordinateCubicMultiplier B t f x = phaseAt B t x * f x := by
  filter_upwards [modulation_apply _ (cubicArgument_measurable B t) f] with x h
  change modulation _ (cubicArgument_measurable B t) f x = _
  rw [h, phaseAt, Recognition.wave, Complex.ofReal_mul]

/-- Evaluating the unitary on the normalized vacuum gives the established
coordinate phase vector. -/
theorem coordinateCubicMultiplier_vacuum (B : CoordinateCubic n) (t : ℝ) :
    coordinateCubicMultiplier B t (coordinateVacuum n) = coordinateCubicPhase B t := by
  apply Lp.ext
  filter_upwards [coordinateCubicMultiplier_apply_ae B t (coordinateVacuum n),
    coordinateCubicPhase_ae B t] with x h₁ h₂
  exact h₁.trans h₂.symm

theorem cubicPhaseSchwartz_toLp (B : CoordinateCubic n) (t : ℝ)
    (f : SchwartzMap (Coord n) ℂ) :
    (cubicPhaseSchwartz B t f).toLp 2 volume = coordinateCubicMultiplier B t (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(cubicPhaseSchwartz B t f).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume,
    coordinateCubicMultiplier_apply_ae B t (f.toLp 2 volume)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂, cubicPhaseSchwartz_apply]

/-- The squared counting-measure norm of the coefficient array is unchanged. -/
theorem padCoordinateCubic_coefficientSq (B : CoordinateCubic n) :
    cubicCoefficientSq (padCoordinateCubic m B) = cubicCoefficientSq B := by
  simp [cubicCoefficientSq_eq, Fin.sum_univ_add]

/-- Extend a complex derivative row by zero in its memory coordinates. -/
def padCubicDerivativeRow (m : ℕ) (C : Fin n → ℂ) : Fin (n + m) → ℂ :=
  Fin.addCases C 0

@[simp] theorem padCubicDerivativeRow_field (C : Fin n → ℂ) (i : Fin n) :
    padCubicDerivativeRow m C (Fin.castAdd m i) = C i :=
  Fin.addCases_left i

@[simp] theorem padCubicDerivativeRow_memory (C : Fin n → ℂ) (i : Fin m) :
    padCubicDerivativeRow m C (Fin.natAdd n i) = 0 :=
  Fin.addCases_right i

/-- The padded cubic sees just the field entries of any joined row. -/
theorem padCoordinateCubic_derivativeKernel_field (B : CoordinateCubic n) (t : ℝ)
    (C : Fin (n + m) → ℂ) (a d : Fin n) :
    cubicDerivativeKernel (padCoordinateCubic m B) t C (Fin.castAdd m a, Fin.castAdd m d) =
      cubicDerivativeKernel B t (fun i => C (Fin.castAdd m i)) (a, d) := by
  simp [cubicDerivativeKernel, Fin.sum_univ_add]

@[simp] theorem padCoordinateCubic_derivativeKernel_memory₁ (B : CoordinateCubic n) (t : ℝ)
    (C : Fin (n + m) → ℂ) (a : Fin m) (d : Fin (n + m)) :
    cubicDerivativeKernel (padCoordinateCubic m B) t C (Fin.natAdd n a, d) = 0 := by
  simp [cubicDerivativeKernel]

@[simp] theorem padCoordinateCubic_derivativeKernel_memory₂ (B : CoordinateCubic n) (t : ℝ)
    (C : Fin (n + m) → ℂ) (a : Fin (n + m)) (d : Fin m) :
    cubicDerivativeKernel (padCoordinateCubic m B) t C (a, Fin.natAdd n d) = 0 := by
  simp [cubicDerivativeKernel]

/-- The squared Hilbert norm of the contracted kernel depends only on the
field block, even if the joined row has nonzero memory entries. -/
theorem padCoordinateCubic_derivativeKernelSq (B : CoordinateCubic n) (t : ℝ)
    (C : Fin (n + m) → ℂ) :
    wickKernelSq (cubicDerivativeKernel (padCoordinateCubic m B) t C) =
      wickKernelSq (cubicDerivativeKernel B t (fun i => C (Fin.castAdd m i))) := by
  simp [wickKernelSq, Fintype.sum_prod_type, Fin.sum_univ_add,
    padCoordinateCubic_derivativeKernel_field]

theorem padCoordinateCubic_derivativeRowsSq {ι : Type*} [Fintype ι]
    (B : CoordinateCubic n) (t : ℝ) (C : ι → Fin n → ℂ) :
    (∑ j, wickKernelSq (cubicDerivativeKernel (padCoordinateCubic m B) t
      (padCubicDerivativeRow m (C j)))) =
      ∑ j, wickKernelSq (cubicDerivativeKernel B t (C j)) := by
  simp [padCoordinateCubic_derivativeKernelSq]

end QG.Scalar.Laboratory

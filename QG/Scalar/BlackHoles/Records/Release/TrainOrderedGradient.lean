import QG.Scalar.BlackHoles.Records.Release.TrainJointPhase
import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

/-! The two weighted gradient contributions on the actual finite phase circuit. -/

noncomputable section

open MeasureTheory
open scoped Classical BigOperators
open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Oscillator QG.Approximation
open QG.Canonical.TrainTransfer

namespace QG.Scalar.Records.RetainedTrain

open QG.Scalar.Binding.ReceiptCubicSquare (difference_swap₁ difference_swap₂)
open private coordL2 numberAction from QG.Scalar.Laboratory.Resets.ResetNumber

set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {m n : ℕ} {packet : Fin m → Amp}

/-- Read one weighted covector of the coordinate annihilation array. -/
def trainLowerRow (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ) : Osc n :=
  ∑ i, C i • coordL2 (coordinateLowerSchwartz i g)

private theorem cubicLowerRow_eq (D : CoordinateCubic n) (t : ℝ) (C : Fin n → ℂ)
    (g : SchwartzMap (Coord n) ℂ) :
    cubicLowerRow D t C g = trainLowerRow C (cubicPhaseSchwartz D t g) -
      ∑ i, C i • coordL2 (cubicPhaseSchwartz D t (coordinateLowerSchwartz i g)) := by
  have hSub (i : Fin n) : coordL2 (cubicLowerDifference D t i g) =
      coordL2 (coordinateLowerSchwartz i (cubicPhaseSchwartz D t g)) -
        coordL2 (cubicPhaseSchwartz D t (coordinateLowerSchwartz i g)) := by
    unfold cubicLowerDifference
    exact (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume).map_sub _ _
  simp only [cubicLowerRow, trainLowerRow, hSub, smul_sub, Finset.sum_sub_distrib]

/-- The finite incoming and reached gradient arrays are controlled in the
same selected weighted rows. The reached column here is the actual finite
exchange applied after the inverse train phase. The supplied chart transports
both phases, and the passive covariance premise is on that same column. -/
theorem resetFinish_trainPrefix_weighted_gradient
    {ι : Type} [Fintype ι] (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (reset : Reset x packet) (v : x.H.E)
    (chart : Osc n →ₗᵢ[ℂ] reset.carrier.E)
    (incoming reached : SchwartzMap (Coord n) ℂ)
    (beforeRows afterRows : ι → Fin n → ℂ) :
    let D : CoordinateCubic n := fun i j k => trainCubicCoeff A packet b i.val j.val k.val
    let t := -1 / c.hbar
    let U := trainPhaseCylinder x A packet S b n
    let start := reset.split.pair v (reset.basis 0)
    let before := cubicPhaseSchwartz D (-t) incoming
    (chart (coordL2 incoming) = start) →
    (∀ g, chart (coordL2 (cubicPhaseSchwartz D (-t) g)) =
      fieldPhase reset.split U.symm (chart (coordL2 g))) →
    (∀ g, chart (coordL2 (cubicPhaseSchwartz D t g)) =
      fieldPhase reset.split U (chart (coordL2 g))) →
    (chart (coordL2 reached) = reset.exchange (chart (coordL2 before))) →
    (∀ a, chart (trainLowerRow (afterRows a) reached) =
      reset.exchange (chart (trainLowerRow (beforeRows a) before))) →
    chart (coordL2 (cubicPhaseSchwartz D t reached)) = resetFinish_trainPrefix A S b reset v n ∧
    (∑ a, ‖chart (trainLowerRow (afterRows a) (cubicPhaseSchwartz D t reached)) -
      fieldPhase reset.split U (reset.exchange
        (fieldPhase reset.split U.symm (chart (trainLowerRow (beforeRows a) incoming))))‖ ^ 2) ≤
      2 * (36 * (∑ a, wickKernelSq (cubicDerivativeKernel D (-t) (beforeRows a))) *
          ‖coordL2 incoming + coordL2 (numberAction incoming)‖ ^ 2 +
        36 * (∑ a, wickKernelSq (cubicDerivativeKernel D t (afterRows a))) *
          ‖coordL2 reached + coordL2 (numberAction reached)‖ ^ 2) := by
  intro D t U start before hStart hNeg hPos hReached hPassive
  refine ⟨?_, ?_⟩
  · have hc : chart (coordL2 before) = fieldPhase reset.split U.symm start :=
      (hNeg incoming).trans (congrArg (fieldPhase reset.split U.symm) hStart)
    rw [hPos, hReached, hc, fieldPhase_pair]
    rfl
  have hSym : CubicSymmetric D :=
    ⟨fun _ _ _ => difference_swap₁ A _ _ _ _, fun _ _ _ => difference_swap₂ A _ _ _ _⟩
  let phaseForward := fieldPhase reset.split U
  let phaseInverse := fieldPhase reset.split U.symm
  have hrow (r : ι) (g : SchwartzMap (Coord n) ℂ) (C : ι → Fin n → ℂ)
      (s : ℝ) (L : Unitary reset.carrier reset.carrier)
      (hPhase : ∀ g, chart (coordL2 (cubicPhaseSchwartz D s g)) = L (chart (coordL2 g))) :
      chart (cubicLowerRow D s (C r) g) =
        chart (trainLowerRow (C r) (cubicPhaseSchwartz D s g)) - L (chart (trainLowerRow (C r) g)) := by
    rw [cubicLowerRow_eq, map_sub]
    congr 1
    rw [trainLowerRow, map_sum, map_sum]
    simp only [map_sum, map_smul, hPhase]
  have hDiff (a : ι) :
      chart (trainLowerRow (afterRows a) (cubicPhaseSchwartz D t reached)) -
          phaseForward (reset.exchange (phaseInverse (chart (trainLowerRow (beforeRows a) incoming)))) =
        chart (cubicLowerRow D t (afterRows a) reached) +
          phaseForward (reset.exchange (chart (cubicLowerRow D (-t) (beforeRows a) incoming))) := by
    rw [hrow a reached afterRows t phaseForward hPos, hrow a incoming beforeRows (-t) phaseInverse hNeg,
      hPassive a, map_sub, map_sub]
    abel
  calc
    _ = ∑ a, ‖chart (cubicLowerRow D t (afterRows a) reached) +
      phaseForward (reset.exchange (chart (cubicLowerRow D (-t) (beforeRows a) incoming)))‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => congrArg (fun z : reset.carrier.E => ‖z‖ ^ 2) (hDiff a)
    _ ≤ ∑ a, 2 * (‖cubicLowerRow D (-t) (beforeRows a) incoming‖ ^ 2 +
        ‖cubicLowerRow D t (afterRows a) reached‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      have h := norm_add_le (chart (cubicLowerRow D t (afterRows a) reached))
        (phaseForward (reset.exchange (chart (cubicLowerRow D (-t) (beforeRows a) incoming))))
      rw [chart.norm_map, phaseForward.norm_map, reset.exchange.norm_map, chart.norm_map] at h
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
      nlinarith only [hs, sq_nonneg (‖cubicLowerRow D (-t) (beforeRows a) incoming‖ -
        ‖cubicLowerRow D t (afterRows a) reached‖)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (cubicLowerRows_bound D hSym (-t) beforeRows incoming)
          (cubicLowerRows_bound D hSym t afterRows reached)) (by norm_num)

end QG.Scalar.Records.RetainedTrain

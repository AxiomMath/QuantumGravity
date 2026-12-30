import QG.Scalar.Fields.Flight.Columns.FlightFrameAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlipStar

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)

theorem flight_frame_act_ext {A B : Block} (h : ∀ u : Slots, flightFrameAct A u = flightFrameAct B u) :
    A = B := by
  classical
  apply Matrix.ext
  intro i j
  apply ContinuousLinearMap.ext
  intro x
  simpa [flightFrameAct, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j x)) i

theorem flight_frame_act_dual (A B : Block) :
    let T := fun v : Slots => flightFrameAct A v + flightFrameAct B (fun i => flightFrameJ (v i))
    (∀ u v : Slots, (∑ i, ⟪u i,T v i⟫_ℂ).im = (∑ i, ⟪v i,T u i⟫_ℂ).im) ↔
      Aᴴ = -A ∧ Bᴴ.map flightFrameFlip = B := by
  classical
  intro T
  let J (v : Slots) : Slots := fun i => flightFrameJ (v i)
  let P (M : Block) (u v : Slots) : ℂ := ∑ i, ⟪u i, flightFrameAct M v i⟫_ℂ
  have hJ (z : ℂ) (v : Slots) : J (z • v) = conj z • J v := by
    funext i
    simp only [J, Pi.smul_apply, flight_frame_J.2]
  have hJJ (v : Slots) : J (J v) = v := by
    funext i
    exact flight_frame_J.1.2.2.1 (v i)
  have hLeft (M : Block) (z : ℂ) (u v : Slots) :
      P M (z • u) v = conj z * P M u v := by
    simp only [P, Pi.smul_apply, inner_smul_left, Finset.mul_sum]
  have hRight (M : Block) (z : ℂ) (u v : Slots) :
      P M u (z • v) = z * P M u v := by
    simp only [P, (flight_frame_act_linear M v v z).2, Pi.smul_apply, inner_smul_right,
      Finset.mul_sum]
  have hNeg (M : Block) (u v : Slots) : P (-M) u v = -P M u v := by
    simp only [P, flightFrameAct, Matrix.neg_apply, neg_apply, Finset.sum_neg_distrib,
      inner_neg_right]
  have hAdjoint (M : Block) (u v : Slots) : P Mᴴ u v = conj (P M v u) := by
    simp only [P, flightFrameAct, inner_sum, Matrix.conjTranspose_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  have hFlip (M : Block) (u v : Slots) :
      P (M.map flightFrameFlip) u (J v) = conj (P M (J u) v) := by
    simp only [P, flightFrameAct, inner_sum, Matrix.map_apply, map_sum, flight_frame_flip_apply,
      J, flight_frame_J.1.2.2.1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simpa only [flight_frame_J.1.2.2.1] using
      flight_frame_J_inner (flightFrameJ (u i)) (M i j (v j))
  have hReflected (M : Block) (u v : Slots) :
      P (Mᴴ.map flightFrameFlip) u (J v) = P M v (J u) := by
    rw [hFlip, hAdjoint, starRingEnd_self_apply]
  have hInject {M N : Block} (h : ∀ u v : Slots, P M u v = P N u v) : M = N := by
    apply flight_frame_act_ext
    intro v
    funext i
    apply ext_inner_left ℂ
    intro x
    have hSingle (K : Block) : P K (Pi.single i x) v = ⟪x, flightFrameAct K v i⟫_ℂ := by
      change (∑ j, ⟪(Pi.single i x : Slots) j, flightFrameAct K v j⟫_ℂ) = _
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, inner_zero_left]
      · simp
    simpa only [hSingle] using h (Pi.single i x) v
  have hT (u v : Slots) :
      (∑ i, ⟪u i, T v i⟫_ℂ) = P A u v + P B u (J v) := by
    simp only [T, Pi.add_apply, inner_add_right, Finset.sum_add_distrib, P, J]
  constructor
  · intro h
    have hCompare (u v : Slots) :
        (P A u v + P B u (J v)).im = (P A v u + P B v (J u)).im := by
      simpa only [hT] using h u v
    have hPhase (z : ℂ) : conj Complex.I * (Complex.I * z) = z := by
      rw [← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hPhaseJ (z : ℂ) : conj Complex.I * (conj Complex.I * z) = -z := by
      rw [← mul_assoc, Complex.conj_I, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
    have hSeparate (u v : Slots) :
        (P A u v).im = (P A v u).im ∧ (P B u (J v)).im = (P B v (J u)).im := by
      have hSum := hCompare u v
      have hDifference := hCompare (Complex.I • u) (Complex.I • v)
      simp only [Complex.add_im] at hSum
      simp only [hJ, hLeft, hRight, hPhase, hPhaseJ, Complex.add_im, Complex.neg_im] at hDifference
      constructor <;> linarith only [hSum, hDifference]
    have hA (u v : Slots) : conj (P A v u) = -P A u v := by
      apply Complex.ext
      · have hReal := (hSeparate u (Complex.I • v)).1
        simp only [hLeft, hRight, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im]
          at hReal
        simp only [Complex.conj_re, Complex.neg_re]
        linarith only [hReal]
      · simpa only [Complex.conj_im, Complex.neg_im, neg_inj] using (hSeparate u v).1.symm
    have hB (u v : Slots) : P B u (J v) = P B v (J u) := by
      apply Complex.ext
      · simpa only [hJ, hRight, hLeft, Complex.conj_I, neg_mul, Complex.neg_im,
          Complex.I_mul_im, neg_inj] using (hSeparate u (Complex.I • v)).2
      · exact (hSeparate u v).2
    constructor
    · apply hInject
      intro u v
      rw [hAdjoint, hNeg, hA u v]
    · apply hInject
      intro u v
      have he : P (Bᴴ.map flightFrameFlip) u (J (J v)) = P B u (J (J v)) := by
        rw [hReflected, hB (J v) u]
      simpa only [hJJ] using he
  · rintro ⟨hA, hB⟩ u v
    have hDirect : conj (P A v u) = -P A u v := by
      rw [← hAdjoint, hA, hNeg]
    have hDirectIm : (P A u v).im = (P A v u).im := by
      simpa only [Complex.conj_im, Complex.neg_im, neg_inj] using
        (congrArg Complex.im hDirect).symm
    have hReflection : P B u (J v) = P B v (J u) := by
      rw [← hReflected, hB]
    rw [hT, hT, Complex.add_im, Complex.add_im, hDirectIm, hReflection]

end QG.Scalar.Fields

import QG.Scalar.Fields.Occupation.OccupiedCreationPhase
import QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalCanonical
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The three-creation coefficient of the canonical dyadic white primitive. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson TensorTests QG.Scalar.Scattering
open private weightTerm radialTerm radius scale weightTerm_bounds rho_mem
  from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private trialEinsteinCubicCoefficient_measurable trialEinsteinCubicCoefficient_bound
  trialEinsteinCubicBound trialEinsteinCubicBound_pos
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private shellSymbol from QG.Boson.Symbol
open private cubicCoefficient_mate planeTriple_neg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear

/-- One shell of the original restricted real primitive, in laboratory
white coordinates. The index is the actual absolute dyadic index. -/
def cubicLabWhiteShell (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3) (a : Spins 3) : ℂ :=
  if cut.first ≤ j then
    ((weightTerm cut k (j-cut.first) * legScale c k : ℝ) : ℂ) * trialEinsteinCubicCoefficient c k a
  else 0

theorem cubicLabWhiteShell_measurable (c : Constants) (cut : ShearCut) (j : ℕ) (a : Spins 3) :
    Measurable (fun k => cubicLabWhiteShell c cut j k a) := by
  by_cases hj : cut.first ≤ j
  · have hρ := (cut.smooth 0).1.continuous
    have hμ := (cut.smooth 0).2.continuous
    have hr : Continuous radius := by
      unfold radius
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
    have hwt : Continuous (fun k : Shell 3 => weightTerm cut k (j-cut.first)) := by
      unfold weightTerm radialTerm
      refine (hρ.comp (continuous_const.mul hr)).mul (continuous_finsetProd _ fun i _ => ?_)
      exact hμ.comp (continuous_const.mul (continuous_apply i).norm)
    have hleg : Measurable (legScale c) := Finset.measurable_fun_prod _ fun l _ =>
      Measurable.sqrt ((measurable_const.mul (measurable_norm.comp (measurable_pi_apply l))).div_const 2)
    simpa only [cubicLabWhiteShell, ite_eq_left hj] using
      ((hwt.measurable.fun_mul hleg).complex_ofReal.fun_mul
        (trialEinsteinCubicCoefficient_measurable c a))
  · simpa only [cubicLabWhiteShell, ite_eq_right hj] using
      (measurable_const : Measurable (fun _ : Shell 3 => (0 : ℂ)))

theorem cubicLabWhiteShell_mate (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hk : ∀ l, k l ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    cubicLabWhiteShell c cut j (-k) a = conj (cubicLabWhiteShell c cut j k a) := by
  by_cases hj : cut.first ≤ j
  · rw [cubicLabWhiteShell, ite_eq_left hj, cubicLabWhiteShell, ite_eq_left hj, map_mul,
      Complex.conj_ofReal, cubicCoefficient_mate c k hk hi]
    simp [weightTerm, radialTerm, radius, legScale]
  · simp [cubicLabWhiteShell, hj]

/-- Orthogonal compression to the three output screens. -/
def cubicProjectSpins (C : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  ∑ b : Spins 3, C k b * ∏ l, screenCoordinate (b l) (k l) (a l)

private theorem cubicScreenCoordinate_real (a b : Component) (k : Space3) :
    conj (screenCoordinate a k b) = screenCoordinate a k b := by
  cases a <;> cases b <;> simp [screenCoordinate]
  split_ifs <;> simp

theorem cubicProjectSpins_pair (C : Shell 3 → Spins 3 → ℂ) (k : Shell 3)
    (hk : ∀ l, k l ≠ 0) (v : Fin 3 → Fibre) (hv : ∀ l, Screen (k l) (v l)) :
    (∑ a : Spins 3, cubicProjectSpins C k a * ∏ l, v l (a l)) =
      ∑ b : Spins 3, C k b * ∏ l, v l (b l) := by
  simp only [cubicProjectSpins, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l a => screenCoordinate (b l) (k l) a * v l a)]
  apply Finset.prod_congr rfl
  intro l _
  exact (by simpa only [cubicScreenCoordinate_real] using
    screenCoordinate_pair (hk l) (hv l) (b l))

def cubicLabCreationRaw (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3) (a : Spins 3) : ℂ :=
  cubicLabWhiteShell c cut j (-k) a * ∏ l, cubicCreationPhase (a l)

/-- The physical coefficient before replacing the conserving-plane
delta by a defect bump and an occupied shift. -/
def cubicLabCreation (c : Constants) (cut : ShearCut) (j : ℕ) : Shell 3 → Spins 3 → ℂ :=
  cubicProjectSpins (cubicLabCreationRaw c cut j)

theorem cubicLabCreation_pair (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hk : ∀ l, k l ≠ 0) (v : Fin 3 → Fibre) (hv : ∀ l, Screen (k l) (v l)) :
    (∑ a : Spins 3, cubicLabCreation c cut j k a * ∏ l, v l (a l)) =
      ∑ b : Spins 3, cubicLabWhiteShell c cut j (-k) b *
        ∏ l, (cubicCreationPhase (b l) * v l (b l)) := by
  rw [cubicLabCreation, cubicProjectSpins_pair _ _ hk v hv]
  simp only [cubicLabCreationRaw, Finset.prod_mul_distrib, mul_assoc]

/-- On distinct nonzero physical momenta this is the selected symmetric
canonical polynomial at the reflected triad with the creation factors
inserted before evaluating each slot. -/
theorem cubicLabCreation_selected (c : Constants) (cut : ShearCut) (j : ℕ)
    (hj : cut.first ≤ j) (k : Shell 3) (hk : ∀ l, k l ≠ 0)
    (hi : Function.Injective k) (v : Fin 3 → Fibre) (hv : ∀ l, Screen (k l) (v l)) :
    (∑ a : Spins 3, cubicLabCreation c cut j k a * ∏ l, v l (a l)) =
      ((weightTerm cut (-k) (j-cut.first) * legScale c (-k) : ℝ) : ℂ) *
        ((1/6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), shellSymbol c ((-k) ∘ σ)
          ((fun (l : Fin 3) a => cubicCreationPhase a * v l a) ∘ σ)) := by
  rw [cubicLabCreation_pair c cut j k hk v hv]
  simp only [cubicLabWhiteShell, ite_eq_left hj, mul_assoc, ← Finset.mul_sum]
  congr 1
  exact movingOrderedWait_principalCubic_selected c (-k)
    (fun l => neg_ne_zero.mpr (hk l)) (fun l m h => hi (neg_injective h))
    (fun l a => cubicCreationPhase a * v l a)

theorem cubicLabCreation_measurable (c : Constants) (cut : ShearCut) (j : ℕ) (a : Spins 3) :
    Measurable (fun k => cubicLabCreation c cut j k a) := by
  unfold cubicLabCreation cubicProjectSpins cubicLabCreationRaw
  exact Finset.univ.measurable_sum fun b _ =>
    (((cubicLabWhiteShell_measurable c cut j b).comp measurable_neg).mul measurable_const).mul
      (Finset.measurable_fun_prod _ fun l _ =>
        (measurable_screenCoordinate (b l) (a l)).comp (measurable_pi_apply l))

/-- The dimensionless coefficient supplied to the anchor assembly.
Its additional factor of sigma is supplied by cubicRegularized. -/
def cubicDimensionlessCreation (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3) (a : Spins 3) : ℂ :=
  let σ := anchorShellScale j
  ((σ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cubicLabCreation c cut j (σ • k) a

theorem cubicDimensionlessCreation_scale (c : Constants) (cut : ShearCut) (j : ℕ)
    (k : Shell 3) (a : Spins 3) :
    (anchorShellScale j : ℂ) * cubicDimensionlessCreation c cut j k a =
      (((anchorShellScale j) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        cubicLabCreation c cut j (anchorShellScale j • k) a := by
  unfold cubicDimensionlessCreation
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have h := Real.rpow_add (anchorShellScale_pos j) 1 (1 / 2 : ℝ)
  norm_num only [Real.rpow_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  rw [← h]

end QG.Scalar.Fields.OccupiedSandwich

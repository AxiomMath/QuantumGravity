import QG.Scalar.Integration.Splitting.RegisteredConversionRow
import QG.Scalar.Integration.Splitting.RegisteredSplittingPhases
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

/-! Physical motion of the signed conversion rows and their bounded energy compressions. -/

noncomputable section

open MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredConversionRow

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open RegisteredConversionGate RegisteredConversionWindow
open Scattering.RadialRegistration (base)
open private action_scalar from QG.Scalar.Integration.Splitting.RegisteredSplittingPhases
open private exp_commute_real from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

set_option autoImplicit false

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

variable {c : Constants}

private theorem energy_multiplier_motion (M : RadialMotion) {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (hReal : ∀ e, ((f e).re : ℂ) = f e) :
    Function.Commute ((base c).F.energy.bounded f) (M.act (base c)) := by
  have hEvents (D : Set ℝ) (hD : MeasurableSet D) :
      Function.Commute ((base c).F.energy.P D) (M.realAction (base c)) := by
    intro v
    rw [M.realAction_apply, M.realAction_apply]
    exact M.energy_commute (x := base c) hD v
  have hFun : (fun e => ((f e).re : ℂ)) = f := funext hReal
  have hBorel : IsBoundedBorel (fun e => ((f e).re : ℂ)) := hFun.symm ▸ hf
  have hMotion := FittedRoundedSymmetry.bounded_real_commutes
    (M.realAction (base c)) (base c).F.energy hEvents hBorel
  intro v
  simpa only [hFun, M.realAction_apply] using hMotion v

/-- Both real energy windows preserve the signed motion inherited from the gate, position,
and generator. -/
theorem row_motion (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (M : RadialMotion)
    (hGate : Function.Commute (gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))) (M.act (base c)))
    (hL : Function.Commute L (M.act (base c)))
    (hK : Function.Commute (Complex.I • K : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • row c s stage j L K : Op completedHilbert) (M.act (base c)) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  let T := sandwich c stage j L K
  let Tᵢ : Op completedHilbert := Complex.I • T
  let R : completedHilbert.E → completedHilbert.E := M.act (base c)
  have hN : Function.Commute N R := by
    apply energy_multiplier_motion M (bbMul (narrow_borel c s j) (narrow_borel c s j))
    intro e
    change ((Complex.re ((s.χ j (e / c.mass) : ℂ) * (s.χ j (e / c.mass) : ℂ))) : ℂ) =
      (s.χ j (e / c.mass) : ℂ) * (s.χ j (e / c.mass) : ℂ)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hW : Function.Commute W R :=
    energy_multiplier_motion M (wide_borel c j) (fun e => by simp only [wide, Complex.ofReal_re])
  have hSigned (v : completedHilbert.E) :
      Tᵢ v = P (L ((Complex.I • K : Op completedHilbert) (L (P v)))) := by
    change Complex.I • P (L (K (L (P v)))) = P (L (Complex.I • K (L (P v))))
    rw [map_smul, map_smul]
  have hP : Function.Commute P R := hGate
  have hPosition : Function.Commute L R := hL
  have hGenerator : Function.Commute (Complex.I • K : Op completedHilbert) R := hK
  have hT : Function.Commute Tᵢ R := by
    intro v
    rw [hSigned (R v), hSigned v, hP v, hPosition (P v), hGenerator (L (P v)), hPosition _, hP _]
  have hApply (v : completedHilbert.E) :
      (Complex.I • row c s stage j L K : Op completedHilbert) v =
        (1 / 2 : ℂ) • (N (Tᵢ (W v)) + W (Tᵢ (N v))) := by
    change Complex.I • ((1 / 2 : ℂ) • (N (T (W v)) + W (T (N v)))) = _
    rw [smul_comm Complex.I (1 / 2 : ℂ), smul_add]
    simp only [Tᵢ, smul_apply, map_smul]
  have hHalf (v : completedHilbert.E) : R ((1 / 2 : ℂ) • v) = (1 / 2 : ℂ) • R v := by
    have hScalar : M.scalar (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simpa using M.scalar_real (1 / 2)
    exact (action_scalar (x := base c) M (1 / 2) v).trans (congrArg (· • R v) hScalar)
  have hAdd (v w : completedHilbert.E) : R (v + w) = R v + R w :=
    M.act_add (base c) v w
  change Function.Commute (Complex.I • row c s stage j L K : Op completedHilbert) R
  intro v
  rw [hApply (R v), hApply v, hHalf, hAdd, hW v, hN v, hT (W v), hT (N v), hN _, hW _]

private theorem signed_sum_motion (M : RadialMotion) (I : Finset ℕ) (T : ℕ → Op completedHilbert)
    (hT : ∀ j ∈ I, Function.Commute (Complex.I • T j : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • ∑ j ∈ I, T j : Op completedHilbert) (M.act (base c)) := by
  let A : ℕ → Op (base c).H := T
  change Function.Commute (Complex.I • ∑ j ∈ I, A j : Op (base c).H) (M.act (base c))
  intro v
  simp only [Finset.smul_sum, sum_apply, M.act_sum]
  exact Finset.sum_congr rfl (fun j hj => hT j hj v)

private theorem signed_compression_motion (M : RadialMotion) {A : Set ℝ}
    (hA : MeasurableSet A) (T : Op completedHilbert)
    (hT : Function.Commute (Complex.I • T : Op completedHilbert) (M.act (base c))) :
    let P : Op completedHilbert := (base c).F.energy.P A
    Function.Commute (Complex.I • (P * T * P) : Op completedHilbert) (M.act (base c)) := by
  let P : Op completedHilbert := (base c).F.energy.P A
  have hP : Function.Commute P (M.act (base c)) := M.energy_commute (x := base c) hA
  change Function.Commute (Complex.I • (P * T * P) : Op completedHilbert) (M.act (base c))
  rw [show Complex.I • (P * T * P) = P * (Complex.I • T) * P by
    rw [mul_smul_comm, smul_mul_assoc]]
  exact (hP.comp_left hT).comp_left hP

private theorem exp_signed_motion (M : RadialMotion) (T : Op completedHilbert)
    (hT : Function.Commute (Complex.I • T : Op completedHilbert) (M.act (base c))) (t : ℝ) :
    Function.Commute (exp (t • (Complex.I • T)) : Op completedHilbert) (M.act (base c)) := by
  let A : Op (base c).H := Complex.I • T
  let X : Op (base c).H := t • A
  have hA : Function.Commute A (M.act (base c)) := hT
  have hReal : Function.Commute X (M.realAction (base c)) := by
    intro v
    change t • A (M.realAction (base c) v) = M.realAction (base c) (t • A v)
    rw [map_smul, M.realAction_apply, M.realAction_apply, hA v]
  change Function.Commute (exp X : Op (base c).H) (M.act (base c))
  intro v
  simpa only [M.realAction_apply] using exp_commute_real X (M.realAction (base c)) hReal v

variable (s : Schedule) (stage : ℕ → ℕ) (I : Finset ℕ) (L K : ℕ → Op completedHilbert)
variable (M : RadialMotion)
variable (hGate : ∀ j ∈ I,
  Function.Commute (gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))) (M.act (base c)))
variable (hL : ∀ j ∈ I, Function.Commute (L j) (M.act (base c)))
variable (hK : ∀ j ∈ I, Function.Commute (Complex.I • K j : Op completedHilbert) (M.act (base c)))

include hGate hL hK

/-- The evolution of the finite conversion row sum compressed to any measurable energy set. -/
theorem exp_compression_motion {A : Set ℝ} (hA : MeasurableSet A) (t : ℝ) :
    let P : Op completedHilbert := (base c).F.energy.P A
    let T : Op completedHilbert := ∑ j ∈ I, row c s stage j (L j) (K j)
    Function.Commute (exp (t • (Complex.I • (P * T * P))) : Op completedHilbert) (M.act (base c)) :=
  exp_signed_motion M _ (signed_compression_motion M hA _
    (signed_sum_motion M I _ (fun j hj => row_motion s stage j (L j) (K j) M
      (hGate j hj) (hL j hj) (hK j hj)))) t

/-- The diagonal evolution sums the two compressions of the same finite row sum before
taking its exponential. -/
theorem exp_diagonal_motion {A₁ A₂ : Set ℝ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (t : ℝ) :
    let P₁ : Op completedHilbert := (base c).F.energy.P A₁
    let P₂ : Op completedHilbert := (base c).F.energy.P A₂
    let T : Op completedHilbert := ∑ j ∈ I, row c s stage j (L j) (K j)
    Function.Commute (exp (t • (Complex.I • (P₁ * T * P₁ + P₂ * T * P₂))) : Op completedHilbert)
      (M.act (base c)) := by
  let P₁ : Op completedHilbert := (base c).F.energy.P A₁
  let P₂ : Op completedHilbert := (base c).F.energy.P A₂
  let T : Op completedHilbert := ∑ j ∈ I, row c s stage j (L j) (K j)
  have hT := signed_sum_motion M I (fun j => row c s stage j (L j) (K j)) (fun j hj =>
    row_motion s stage j (L j) (K j) M (hGate j hj) (hL j hj) (hK j hj))
  have h₁ := signed_compression_motion M hA₁ T hT
  have h₂ := signed_compression_motion M hA₂ T hT
  refine exp_signed_motion M (P₁ * T * P₁ + P₂ * T * P₂) ?_ t
  let T₁ : Op (base c).H := P₁ * T * P₁
  let T₂ : Op (base c).H := P₂ * T * P₂
  change Function.Commute (Complex.I • (T₁ + T₂) : Op (base c).H) (M.act (base c))
  intro v
  simp only [smul_add, add_apply, M.act_add]
  exact congrArg₂ (· + ·) (h₁ v) (h₂ v)

end QG.Scalar.Integration.RegisteredConversionRow

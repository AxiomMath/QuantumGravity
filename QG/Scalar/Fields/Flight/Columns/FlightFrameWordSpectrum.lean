import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import QG.ScalarModel.ClassicalChart

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry

def flightFrameWordSpectrum (d : Space3 → ℂ) (j : ℕ) (v : Fin j → Axis) (k : Space3) : ℂ :=
  (∏ r, ((k (v r) : ℂ) * Complex.I)) * d k

theorem flight_frame_word_spectrum {d : Space3 → ℂ} (hd : Measurable d)
    {m : ℕ} (hi : Integrable (fun k : Space3 => (1+‖k‖)^m * ‖d k‖))
    {j : ℕ} (hj : j ≤ m) (v : Fin j → Axis) :
    Measurable (flightFrameWordSpectrum d j v) ∧ Integrable (flightFrameWordSpectrum d j v) ∧
    (∀ k, ‖flightFrameWordSpectrum d j v k‖ ≤ (1+‖k‖)^j * ‖d k‖) ∧
    ∀ {p : Function3}, ContDiff ℝ ∞ p → (∀ x, radialAngularInverse d x = (p x : ℂ)) →
      ∀ x, radialAngularInverse (flightFrameWordSpectrum d j v) x =
        (spatialDerivative p (List.ofFn v) x : ℂ) := by
  have hMeas {n : ℕ} (w : Fin n → Axis) : Measurable (flightFrameWordSpectrum d n w) := by
    have hProd : Continuous (fun k : Space3 => ∏ r, ((k (w r) : ℂ) * Complex.I)) :=
      continuous_finsetProd _ fun r _ => by fun_prop
    exact hProd.measurable.mul hd
  have hBound {n : ℕ} (w : Fin n → Axis) (k : Space3) :
      ‖flightFrameWordSpectrum d n w k‖ ≤ (1 + ‖k‖)^n * ‖d k‖ := by
    rw [flightFrameWordSpectrum, norm_mul, Complex.norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏ _ : Fin n, (1 + ‖k‖) := by
        refine Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) (fun r _ => ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        exact (PiLp.norm_apply_le k (w r)).trans (le_add_of_nonneg_left zero_le_one)
      _ = _ := by simp
  have hPower (k : Space3) {n : ℕ} (hn : n ≤ m) :
      (1 + ‖k‖)^n * ‖d k‖ ≤ (1 + ‖k‖)^m * ‖d k‖ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hn) (norm_nonneg _)
  have hInt {n : ℕ} (hn : n ≤ m) (w : Fin n → Axis) :
      Integrable (flightFrameWordSpectrum d n w) :=
    hi.mono' (hMeas w).aestronglyMeasurable (.of_forall fun k => (hBound w k).trans (hPower k hn))
  have hMoment {n : ℕ} (hn : n + 1 ≤ m) (w : Fin n → Axis) :
      Integrable (fun k => ‖k‖ * ‖flightFrameWordSpectrum d n w k‖) := by
    refine hi.mono' (continuous_norm.measurable.mul (hMeas w).norm).aestronglyMeasurable
      (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (1 + ‖k‖) * ((1 + ‖k‖)^n * ‖d k‖) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) (hBound w k) (norm_nonneg _) (by positivity)
      _ = (1 + ‖k‖)^(n + 1) * ‖d k‖ := by rw [pow_succ', mul_assoc]
      _ ≤ _ := hPower k hn
  refine ⟨hMeas v, hInt hj v, hBound v, ?_⟩
  intro p hp hInverse
  have hWord (n : ℕ) (hn : n ≤ m) (w : Fin n → Axis) (x : Space3) :
      radialAngularInverse (flightFrameWordSpectrum d n w) x =
        (spatialDerivative p (List.ofFn w) x : ℂ) := by
    induction n generalizing x with
    | zero =>
      have he : flightFrameWordSpectrum d 0 w = d := by
        funext k
        simp only [flightFrameWordSpectrum, Fin.prod_univ_zero, one_mul]
      rw [he]
      simpa only [List.ofFn_zero, spatialDerivative, List.foldr_nil] using hInverse x
    | succ n ih =>
      let tail : Fin n → Axis := fun r => w r.succ
      have hn' : n ≤ m := (Nat.le_succ n).trans hn
      have hTail := funext (ih hn' tail)
      have hDerivative := radialAngularInverse_derivWeight (hInt hn' tail) (hMoment hn tail) (w 0) x
      have hSpectrum : flightFrameWordSpectrum d (n + 1) w =
          derivWeight (w 0) (flightFrameWordSpectrum d n tail) := by
        funext k
        simp only [flightFrameWordSpectrum, Fin.prod_univ_succ, derivWeight, tail, mul_assoc]
      rw [hSpectrum, ← hDerivative, hTail, List.ofFn_succ]
      change fderiv ℝ (fun y => (spatialDerivative p (List.ofFn tail) y : ℂ)) x (axis (w 0)) =
        (partialD (spatialDerivative p (List.ofFn tail)) (w 0) x : ℂ)
      have hs := (QG.Geometry.spatial_smooth (fun r => hp.of_le (by simp)) (List.ofFn tail) 1)
        |>.differentiable one_ne_zero x
      exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hs.hasFDerivAt).fderiv (axis (w 0))
  exact hWord j hj v

end QG.Scalar.Fields

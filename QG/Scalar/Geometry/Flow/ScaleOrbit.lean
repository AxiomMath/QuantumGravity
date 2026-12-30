import QG.Scalar.Geometry.Flow.ScaleCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth parameter families in weighted Fourier coordinates and in
coordinates of their ordered spatial derivatives. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {y : E → Amp} {l : ℕ∞ω}

/-- All-coordinate smoothness controls each spatial word at every order. -/
theorem contDiffOn_spatialWord (hy : ∀ x ∈ U, SmoothEnergy (y x))
    (hd : ∀ m : ℕ, ContDiffOn ℝ l (coordinates m ∘ y) U)
    (m : ℕ) {n : ℕ} (a : Fin n → Axis) :
    ContDiffOn ℝ l (fun x => coordinates m (spatialWord a (y x))) U := by
  induction n generalizing m with
  | zero => simpa only [Function.comp_def, spatialWord_zero] using hd m
  | succ n ih =>
    have h := (scaleAxis (a 0)).contDiff.comp_contDiffOn (ih (m + 1) (Fin.tail a))
    apply h.congr
    intro x hx
    exact (coordinates_spatialAxis (spatialWord_bound (m + 1) _ (hy x hx (m + 1 + n))).1 (a 0))

/-- Smoothness of the order-two coordinates of all spatial words recovers
smoothness in all weighted Fourier coordinates. -/
theorem contDiffOn_coordinates_of_spatialWord (hy : ∀ x ∈ U, SmoothEnergy (y x))
    (hd : ∀ n (a : Fin n → Axis), ContDiffOn ℝ l (fun x => coordinates 2 (spatialWord a (y x))) U)
    (m : ℕ) : ContDiffOn ℝ l (coordinates m ∘ y) U := by
  have hw (q : ℕ) : ∀ n (a : Fin n → Axis),
      ContDiffOn ℝ l (fun x => coordinates q (spatialWord a (y x))) U := by
    induction q with
    | zero =>
      intro n a
      have h := scaleBase.contDiff.comp_contDiffOn (scaleBase.contDiff.comp_contDiffOn (hd n a))
      apply h.congr
      intro x hx
      have h₁ := (spatialWord_bound 1 a (hy x hx (1 + n))).1
      have h₂ := (spatialWord_bound 2 a (hy x hx (2 + n))).1
      exact (coordinates_lower (m := 0) h₁).trans (congrArg scaleBase (coordinates_lower (m := 1) h₂))
    | succ q ih =>
      intro n a
      have h₀ := scaleBase.contDiff.comp_contDiffOn (ih n a)
      have hⱼ (j : Axis) : ContDiffOn ℝ l
          (fun x => scaleAxisLift j (coordinates q (spatialAxis j (spatialWord a (y x))))) U := by
        simpa only [Function.comp_def, spatialWord_cons] using
          (scaleAxisLift j).contDiff.comp_contDiffOn (ih (n + 1) (Fin.cons j a))
      have hsum := ContDiffOn.sum (s := Finset.univ) (fun j _ => hⱼ j)
      apply (h₀.add hsum).congr
      intro x hx
      exact coordinates_succ (spatialWord_bound (q + 1) a (hy x hx (q + 1 + n))).1
  simpa only [Function.comp_def, spatialWord_zero] using hw m 0 Fin.elim0

end QG.Scalar.Geometry.Dirichlet

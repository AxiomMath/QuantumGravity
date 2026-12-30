import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianFlow

/-! The forced differential equation for the evaluated grazing envelopes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial Set QG.Scalar.Laboratory
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 400000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]

def pilotGrazingMomentum (j : ι) (g : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  -Complex.I * deriv (fun t : ℝ => g (x + t • Pi.single j 1)) 0

def pilotGrazingWeyl (A B C : Matrix ι ι ℂ) (g : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  (1/2 : ℂ) * (∑ i, ∑ j, A i j * ((x i:ℂ) * (x j:ℂ) * g x)) +
  (∑ i, ∑ j, B i j * ((x i:ℂ) * pilotGrazingMomentum j g x)) +
  (-Complex.I/2 * B.trace) * g x +
  (1/2 : ℂ) * ∑ i, ∑ j, C i j * pilotGrazingMomentum i (pilotGrazingMomentum j g) x

/-- The real-coordinate momentum commutes with evaluating the conjugated polynomial. -/
theorem pilotGrazingMomentum_eval {Z : Matrix ι ι ℂ} (hZ : Zᵀ = Z)
    (p : MvPolynomial ι ℂ) (j : ι) :
    pilotGrazingMomentum j (pilotGrazingEval Z p) = pilotGrazingEval Z (pilotGrazingD Z j p) := by
  funext x
  unfold pilotGrazingMomentum
  rw [(pilotGrazingEval_space Z hZ p x j).deriv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
    one_mul]

omit [DecidableEq ι] in
private def grazingEquationEval (Z : Matrix ι ι ℂ) (x : ι → ℝ) :
    MvPolynomial ι ℂ →ₗ[ℂ] ℂ where
  toFun p := pilotGrazingEval Z p x
  map_add' p q := by simp only [pilotGrazingEval, map_add, mul_add]
  map_smul' c p := by
    simp only [pilotGrazingEval, smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply, smul_eq_mul]
    ring

omit [DecidableEq ι] in
private theorem grazingEquationEval_apply (Z : Matrix ι ι ℂ) (x : ι → ℝ) (p : MvPolynomial ι ℂ) :
    grazingEquationEval Z x p = pilotGrazingEval Z p x := rfl

omit [DecidableEq ι] in
private theorem grazingEquationEval_X_mul (Z : Matrix ι ι ℂ) (x : ι → ℝ) (i : ι)
    (p : MvPolynomial ι ℂ) :
    grazingEquationEval Z x (X i * p) = (x i : ℂ) * grazingEquationEval Z x p := by
  simp only [grazingEquationEval_apply, pilotGrazingEval, map_mul, eval_X]
  ring

private theorem grazingEquationEval_weyl (A B C Z : Matrix ι ι ℂ) (hZ : Zᵀ = Z)
    (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    grazingEquationEval Z x (pilotGrazingH₂ A B C Z p) =
      pilotGrazingWeyl A B C (pilotGrazingEval Z p) x := by
  simp only [pilotGrazingWeyl, pilotGrazingMomentum_eval hZ, pilotGrazingH₂, pilotGrazingQuadratic,
    map_add, map_smul, map_sum, mul_assoc, grazingEquationEval_X_mul, smul_eq_mul]
  simp only [grazingEquationEval_apply]

/-- Evaluate the coupled coefficient evolution as the forced Weyl differential equation. -/
theorem pilotGrazingGaussianEquation {n : ℕ} {t : ℝ} {Z : ℝ → Matrix ι ι ℂ}
    {p : ℝ → τ → MvPolynomial ι ℂ} {A B C : Matrix ι ι ℂ} {d : Matrix τ τ ℂ}
    {f : τ → MvPolynomial ι ℂ} (hs : (Z t)ᵀ = Z t) (hp : ∀ s a, (p s a).totalDegree ≤ n)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate A B C (Z t) i j) t)
    (hd : ∀ a m, HasDerivAt (fun s => coeff m (p s a)) (coeff m ((-Complex.I) •
       (pilotGrazingH₂ A B C (Z t) (p t a) +
        pilotGrazingQuadratic (grazingGaussianRate A B C (Z t)) (p t a) +
        (∑ b, d a b • p t b) + f a))) t) (a : τ) (x : ι → ℝ) :
    let g := fun s j => pilotGrazingEval (Z s) (p s j)
    HasDerivAt (fun s => g s a x) (-Complex.I *
      (pilotGrazingWeyl A B C (g t a) x + (∑ b, d a b * g t b x) +
        pilotGrazingEval (Z t) (f a) x)) t := by
  let V := grazingGaussianRate A B C (Z t)
  let r := pilotGrazingH₂ A B C (Z t) (p t a) +
    (∑ b, d a b • p t b) + f a
  let q := (-Complex.I) • (pilotGrazingH₂ A B C (Z t) (p t a) +
    pilotGrazingQuadratic V (p t a) + (∑ b, d a b • p t b) + f a)
  have h := pilotGrazingEval_time (p := fun s => p s a) (q := q)
    (fun s => hp s a) hZ (hd a) x
  have hCancel : q + Complex.I • pilotGrazingQuadratic V (p t a) = (-Complex.I) • r := by
    simp only [q, r, smul_add, neg_smul]
    abel
  rw [hCancel] at h
  apply h.congr_deriv
  change grazingEquationEval (Z t) x ((-Complex.I) • r) = _
  simp only [r, map_add, map_sum, map_smul, grazingEquationEval_weyl A B C (Z t) hs,
    grazingEquationEval_apply, smul_eq_mul]

end QG.Scalar.Measurements.Stations

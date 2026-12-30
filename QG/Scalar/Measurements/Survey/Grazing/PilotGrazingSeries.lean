import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTruncation
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWaveTime

/-! The physical grazing packet and the error in the finite symbol expansion. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial Finset
open scoped Matrix InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

variable {τ κ : Type} [Fintype τ] [Fintype κ]

def pilotGrazingSeries (l : ℝ) (y p : Space3) (Z : Mat)
    (q : ℕ → τ → Poly) (k : ℕ) (a : τ) (z : Space3) : ℂ :=
  ∑ j ∈ range (k+1), ((l⁻¹:ℝ):ℂ)^j *
    pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (q j a)) z

/-- The symbol terms through order zero at the moving centre. Here
`v` is the ray velocity and `w` the derivative of the normalized momentum.
The constant matrix `d` includes the correction to Weyl order. -/
def pilotGrazingLeading (l : ℝ) (p v w X : Space3) (A B C : Mat)
    (d : Matrix τ τ ℂ) (g : τ → (Fin 3 → ℝ) → ℂ) (a : τ) : ℂ :=
  let x := fun i => X i
  (((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * g a x) +
    (l:ℂ) * (∑ i, (v i:ℂ) * pilotGrazingMomentum i (g a) x) +
    (pilotGrazingWeyl A B C (g a) x + ∑ b, d a b * g b x)

/-- On the exact hierarchy, the difference between the moving time
derivative and the finite left symbol is the first omitted power times
a single normalized wave. The tail has the degree, coefficient and
moment bounds of `pilotGrazingTail_bound`. -/
theorem pilotGrazingSeries_time {l t : ℝ} {y p : ℝ → Space3} {v w : Space3}
    (hy : HasDerivAt y v t) (hp : HasDerivAt p w t)
    {Z : ℝ → Mat} {A B C : Mat} {d : Matrix τ τ ℂ}
    {u v' : ℕ → κ → List (Fin 3)} {D : ℕ → κ → Matrix τ τ ℂ}
    {q : ℝ → ℕ → τ → Poly} {k n r : ℕ}
    (hs : (Z t)ᵀ = Z t) (hq : ∀ j ≤ k, ∀ s a, (q s j a).totalDegree ≤ n+j*r)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate A B C (Z t) i j) t)
    (hd : ∀ j ≤ k, ∀ a m, HasDerivAt (fun s => coeff m (q s j a)) (coeff m ((-Complex.I) •
      (pilotGrazingH₂ A B C (Z t) (q t j a) +
        pilotGrazingQuadratic (grazingGaussianRate A B C (Z t)) (q t j a) +
        (∑ b, d a b • q t j b) + pilotGrazingForcing (Z t) u v' D (q t) j a))) t)
    (a : τ) (z : Space3) :
    let X := l • (z-y t)
    let x := fun i => X i
    let ε := ((l⁻¹:ℝ):ℂ)
    let ξ := l^2 • p t
    let c := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase ξ (z-y t)
    let g := fun j b => pilotGrazingEval (Z t) (q t j b)
    let main := ∑ j ∈ range (k+1), ε^j * pilotGrazingLeading l (p t) v w X A B C d (g j) a
    let higher := ∑ i ∈ range k, ∑ j ∈ range (k+1), ε^(i+1+j) *
      ∑ h, ∑ b, D i h a b * ((u i h).map (fun m => (x m:ℂ))).prod *
        (v' i h).foldr pilotGrazingMomentum (g j b) x
    let tail := pilotGrazingTail (Z t) u v' D (q t) k l⁻¹ a
    HasDerivAt (fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z)
      (-Complex.I * (c * (main + higher) -
        ε^(k+1) * pilotGrazingWave l (y t) ξ (pilotGrazingEval (Z t) tail) z)) t := by
  intro X x ε ξ c g main higher tail
  let force j := pilotGrazingEval (Z t) (pilotGrazingForcing (Z t) u v' D (q t) j a) x
  let lead j := pilotGrazingLeading l (p t) v w X A B C d (g j) a
  have hj (j : ℕ) (hj : j ∈ range (k+1)) :
      HasDerivAt (fun s => ε^j *
        pilotGrazingWave l (y s) (l^2 • p s) (pilotGrazingEval (Z s) (q s j a)) z)
        ((-Complex.I * c) * (ε^j * lead j + ε^j * force j)) t := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    have hEq := pilotGrazingGaussianEquation (p := fun s => q s j)
      (d := d) (f := pilotGrazingForcing (Z t) u v' D (q t) j)
      hs (hq j hle) hZ (hd j hle) a x
    have hTime := pilotGrazingWave_time (l := l) hy hp hs (fun s => hq j hle s a)
      hZ (hd j hle a) z
    refine (hTime.const_mul (ε^j)).congr_deriv ?_
    dsimp only at hEq hTime
    rw [hEq.deriv, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    dsimp only [lead,force,pilotGrazingLeading,g,c,ξ,x,X]
    ring
  have hSum := HasDerivAt.fun_sum hj
  unfold pilotGrazingSeries
  refine hSum.congr_deriv ?_
  have hTail : higher = (∑ j ∈ range (k+1), ε^j * force j) +
      ε^(k+1) * pilotGrazingEval (Z t) tail x :=
    pilotGrazingTruncation_eval (Z t) hs u v' D (q t) k l⁻¹ a x
  have hWave : pilotGrazingWave l (y t) ξ (pilotGrazingEval (Z t) tail) z =
      c * pilotGrazingEval (Z t) tail x := rfl
  rw [← Finset.mul_sum, sum_add_distrib, hWave, hTail]
  change -Complex.I * c * (main + _) = _
  ring

end QG.Scalar.Measurements.Stations

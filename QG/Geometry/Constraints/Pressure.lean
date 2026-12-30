import QG.Geometry.Constraints.StressAlgebra
import QG.Geometry.Hamiltonian.KineticRay

/-! Variation of the two contractions in the kinetic density, including
the inverse metric in the spatial gradient term. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

def dyad (a b : Axis → ℝ) : Mat3 := Matrix.of fun i j => a i * b j

theorem dyad_pair (B : Mat3) (a b : Axis → ℝ) :
    dot3 B (dyad a b) = ∑ i, (∑ j, B i j * b j) * a i := by
  simp only [dyad, dot3, Matrix.of_apply, Finset.sum_mul, mul_assoc, mul_comm (b _) (a _)]

theorem dyad_swap {B : Mat3} (hs : B.IsSymm) (a b : Axis → ℝ) :
    dot3 B (dyad a b) = dot3 B (dyad b a) := by
  unfold dot3
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hs.apply i j]
    simp only [dyad, Matrix.of_apply, mul_comm (a _) (b _)]

theorem gradPair_eq (B : Mat3) (a : Axis → ℝ) :
    gradPair B a = dot3 B (dyad a a) := by
  simp only [gradPair, dot3, dyad, Matrix.of_apply, mul_assoc]

theorem raised_dyad (B : Mat3) (a : Axis → ℝ) (i j : Axis) :
    raised B (dyad a a) i j = (∑ k, B i k * a k) * (∑ l, B j l * a l) := by
  simp only [raised, dyad, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {h : ℝ → Mat3} {D : Mat3} {a : ℝ → Axis → ℝ} {b : Axis → ℝ}

theorem grad_deriv (hh : MatVariation h D) (hs : (h 0).IsSymm)
    (hu : 0 < (h 0).det) (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) 0) :
    HasDerivAt (fun t => gradPair (h t)⁻¹ (a t))
      (-dot3 (raised (h 0)⁻¹ (dyad (a 0) (a 0))) D +
        2 * ∑ i, (∑ j, (h 0)⁻¹ i j * a 0 j) * b i) 0 := by
  have hA : MatVariation (fun t => dyad (a t) (a t))
      (dyad b (a 0) + dyad (a 0) b) :=
    fun i j => (ha i).mul (ha j)
  have hd := (hh.inv hu).dot hA
  have neg (A B : Mat3) : dot3 (-A) B = -dot3 A B := by
    simp only [dot3, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  simp only [neg, raised_pair hs.inv, dot3_add_right,
    dyad_swap hs.inv (a 0) b, dyad_pair (h 0)⁻¹ b, ← two_mul] at hd
  simpa only [gradPair_eq] using hd

def pressure (γ : ℝ) (h P : Mat3) (w : ℝ) (a : Axis → ℝ) : Mat3 :=
  let v := Real.sqrt h.det
  (γ / v) • ((2 : ℝ) • (P * h * P) - dot3 h P • P - (square h P / 2) • h⁻¹) +
    v • (((gradPair h⁻¹ a - (w/v)^2) / 4) • h⁻¹ -
      (1/2 : ℝ) • raised h⁻¹ (dyad a a))

def speed (γ : ℝ) (h P : Mat3) : Mat3 :=
  (2 * γ / Real.sqrt h.det) • (h * P * h - (dot3 h P / 2) • h)

def kineticTerm (γ : ℝ) (h P : Mat3) (w : ℝ) (a : Axis → ℝ) :=
  let v := Real.sqrt h.det
  γ / v * square h P + w ^ 2 / (2 * v) + v / 2 * gradPair h⁻¹ a

variable {P : ℝ → Mat3} {F : Mat3} {w : ℝ → ℝ} {u : ℝ}

theorem kinetic_deriv (γ : ℝ) (hh : MatVariation h D) (hp : MatVariation P F)
    (hs : (h 0).IsSymm) (ht : (P 0).IsSymm) (hu : 0 < (h 0).det)
    (hw : HasDerivAt w u 0) (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) 0) :
    let v := Real.sqrt (h 0).det
    HasDerivAt (fun t => kineticTerm γ (h t) (P t) (w t) (a t))
      (dot3 (pressure γ (h 0) (P 0) (w 0) (a 0)) D +
        dot3 (speed γ (h 0) (P 0)) F + w 0 / v * u +
        v * ∑ i, (∑ j, (h 0)⁻¹ i j * a 0 j) * b i) 0 := by
  have hv := hh.volume hs hu
  have hn := (Real.sqrt_pos.mpr hu).ne'
  have hfirst := ((hasDerivAt_const (0:ℝ) γ).div hv hn).mul (square_deriv hh hp hs ht)
  have hsecond := (hw.pow 2).div (hv.const_mul 2) (mul_ne_zero two_ne_zero hn)
  have hthird := (hv.div_const 2).mul (grad_deriv hh hs hu ha)
  dsimp only
  convert (hfirst.add hsecond).add hthird using 1
  · rfl
  simp only [pressure, speed, dot3_add_left, dot3_sub_left, dot3_scale, Pi.pow_apply]
  norm_num
  field_simp
  ring

end QG.Geometry.Hamiltonian

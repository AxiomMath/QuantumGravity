import QG.Scalar.Scattering.Trees.Vertices.PartialPhase
import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.CoeffSpatial

/-! Plane phases for the square-free algebra. -/

noncomputable section
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Phase of the total momentum in the selected coordinates. -/
def coefficientPhase (k : ι → Four) (A : Finset ι) (X : Four) : ℂ :=
  cis (minkowski (∑ a ∈ A, k a) X)

/-- Fourier multiplier of one covariant spatial or time derivative. -/
def derivativeMultiplier (k : ι → Four) (A : Finset ι) (i : Index) : ℂ :=
  Complex.I * (minkowski (∑ a ∈ A, k a) (unit4 i) : ℂ)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem coefficientPhase_origin (k : ι → Four) (A : Finset ι) :
    coefficientPhase k A 0 = 1 := by
  simp [coefficientPhase, minkowski, cis]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem coefficientPhase_empty (k : ι → Four) (X : Four) :
    coefficientPhase k ∅ X = 1 := by
  simp [coefficientPhase, minkowski, cis]

omit [Fintype ι] in
theorem coefficientPhase_split (k : ι → Four) {A B : Finset ι} (h : B ⊆ A) (X : Four) :
    coefficientPhase k B X * coefficientPhase k (A \ B) X = coefficientPhase k A X := by
  have hs := Finset.sum_sdiff h (f := k)
  have hadd (p q : Four) : minkowski (p + q) X = minkowski p X + minkowski q X := by
    simp [minkowski, inner_add_left]
    ring
  rw [coefficientPhase, coefficientPhase, coefficientPhase, ← hs, hadd, cis, cis, cis,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem complexD_coefficientPhase (k : ι → Four) (A : Finset ι) (i : Index)
    (X : Four) (w : ℂ) :
    complexD (fun Y => coefficientPhase k A Y * w) i X =
      coefficientPhase k A X * (derivativeMultiplier k A i * w) := by
  let p : Four := ∑ a ∈ A, k a
  let L : Four →L[ℝ] ℝ :=
    (-p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 +
      (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)
  have hL (Y : Four) : L Y = minkowski p Y := by simp [L, minkowski]
  let M : Four →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp L)
  have hM (Y : Four) : M Y = Complex.I * (minkowski p Y : ℂ) := by
    simp [M, hL, smul_eq_mul]
  have h := (M.hasFDerivAt (x := X)).cexp.mul_const w
  change fderiv ℝ (fun Y => Complex.exp (Complex.I * (minkowski p Y : ℂ)) * w) X
    (unit4 i) = _
  rw [show (fun Y => Complex.exp (Complex.I * (minkowski p Y : ℂ)) * w) =
    (fun Y => Complex.exp (M Y) * w) from funext fun Y => by rw [hM], h.fderiv]
  simp [hM, cis, coefficientPhase, derivativeMultiplier, p, mul_comm, mul_left_comm]

/-- A scalar family and its origin coefficients, with the phase at each subset fixed
by the signed input momenta. -/
def HasPlaneCoefficients (k : ι → Four) (F : (ι → ℝ) → Four → ℂ) (f : Finset ι → ℂ) : Prop :=
  (∀ X, ContDiffAt ℝ ∞ (Function.uncurry F) (0, X)) ∧
    ∀ A X, coefficient A (fun t => F t X) = coefficientPhase k A X * f A

namespace HasPlaneCoefficients

variable {k : ι → Four} {F G : (ι → ℝ) → Four → ℂ} {f g : Finset ι → ℂ}

theorem origin (h : HasPlaneCoefficients k F f) (A : Finset ι) :
    coefficient A (fun t => F t 0) = f A := by
  simpa using h.2 A 0

theorem const (k : ι → Four) (b : ℂ) :
    HasPlaneCoefficients k (fun _ _ => b) (fun A => if A = ∅ then b else 0) := by
  refine ⟨fun _ => contDiffAt_const, fun A X => ?_⟩
  rw [coefficient_const]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem slice (h : HasPlaneCoefficients k F f) (X : Four) :
    ContDiffAt ℝ ∞ (fun t => F t X) 0 :=
  (h.1 X).comp 0 (contDiffAt_id.prodMk contDiffAt_const)

theorem add (hF : HasPlaneCoefficients k F f) (hG : HasPlaneCoefficients k G g) :
    HasPlaneCoefficients k (fun t X => F t X + G t X) (fun A => f A + g A) := by
  refine ⟨fun X => (hF.1 X).add (hG.1 X), fun A X => ?_⟩
  rw [coefficient_add A (hF.slice X) (hG.slice X), hF.2, hG.2, mul_add]

theorem scale (h : HasPlaneCoefficients k F f) (b : ℂ) :
    HasPlaneCoefficients k (fun t X => b * F t X) (fun A => b * f A) := by
  refine ⟨fun X => contDiffAt_const.mul (h.1 X), fun A X => ?_⟩
  change coefficient A (fun t => (ContinuousLinearMap.mul ℝ ℂ b) (F t X)) = _
  rw [coefficient_clm (ContinuousLinearMap.mul ℝ ℂ b) A (h.slice X)]
  change b * coefficient A (fun t => F t X) = _
  rw [h.2, mul_left_comm]

theorem sub (hF : HasPlaneCoefficients k F f) (hG : HasPlaneCoefficients k G g) :
    HasPlaneCoefficients k (fun t X => F t X - G t X) (fun A => f A - g A) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hF.add (hG.scale (-1))

theorem mul (hF : HasPlaneCoefficients k F f) (hG : HasPlaneCoefficients k G g) :
    HasPlaneCoefficients k (fun t X => F t X * G t X)
      (fun A => ∑ B ∈ A.powerset, f B * g (A \ B)) := by
  refine ⟨fun X => (hF.1 X).mul (hG.1 X), fun A X => ?_⟩
  rw [coefficient_mul A (hF.slice X) (hG.slice X), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hF.2, hG.2, mul_mul_mul_comm, coefficientPhase_split k (Finset.mem_powerset.mp hB)]

theorem sum {J : Type} (S : Finset J) {F : J → (ι → ℝ) → Four → ℂ} {f : J → Finset ι → ℂ}
    (h : ∀ j ∈ S, HasPlaneCoefficients k (F j) (f j)) :
    HasPlaneCoefficients k (fun t X => ∑ j ∈ S, F j t X) (fun A => ∑ j ∈ S, f j A) := by
  refine ⟨fun X => ContDiffAt.sum fun j hj => (h j hj).1 X, fun A X => ?_⟩
  rw [coefficient_sum A S _ (fun j hj => (h j hj).slice X), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (h j hj).2 A X

theorem derivative (h : HasPlaneCoefficients k F f) (i : Index) :
    HasPlaneCoefficients k (fun t => complexD (F t) i)
      (fun A => derivativeMultiplier k A i * f A) := by
  refine ⟨fun X => smooth_complexD (h.1 X) i, fun A X => ?_⟩
  rw [coefficient_complexD A F i (h.1 X),
    show (fun Y => coefficient A (fun t => F t Y)) =
      (fun Y => coefficientPhase k A Y * f A) from funext (h.2 A),
    complexD_coefficientPhase]

end HasPlaneCoefficients

end QG.Scalar.Scattering

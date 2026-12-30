import QG.Scalar.Scattering.Trees.Vertices.CoeffPhase

/-! Finite scalar operations for evaluating curvature and the scalar wave equation. -/

open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

/-- Product in square-free coefficient coordinates. -/
def jetMul {K : Type} [Semiring K] (f g : Finset ι → K) (A : Finset ι) : K :=
  ∑ B ∈ A.powerset, f B * g (A \ B)

/-- Directional derivative in square-free coefficient coordinates. -/
def jetD {K : Type} [Mul K] (d : Finset ι → Index → K) (i : Index)
    (f : Finset ι → K) (A : Finset ι) : K :=
  d A i * f A

variable {K : Type} [CommRing K]

/-- Christoffel entries obtained by the inverse-metric convolution. -/
def jetChristoffel (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (a i j : Index) (A : Finset ι) : K :=
  half * ∑ b, jetMul (fun B => h B a b) (fun B =>
    jetD d i (fun C => g C b j) B + jetD d j (fun C => g C b i) B -
      jetD d b (fun C => g C i j) B) A

/-- Ricci entries for the given Christoffel coefficients. -/
def jetRicci (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (A : Finset ι) : Matrix Index Index K :=
  Matrix.of fun i j => ∑ a,
    (jetD d a (Γ a j i) A - jetD d j (Γ a a i) A +
      ∑ b, (jetMul (Γ a a b) (Γ b j i) A - jetMul (Γ a j b) (Γ b a i) A))

/-- Scalar gradient product. -/
def jetGradProduct (d : Finset ι → Index → K) (φ : Finset ι → K)
    (A : Finset ι) : Matrix Index Index K :=
  Matrix.of fun i j => jetMul (jetD d i φ) (jetD d j φ) A

/-- Scalar covariant wave operator. -/
def jetBox (d : Finset ι → Index → K) (h : Finset ι → Matrix Index Index K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (A : Finset ι) : K :=
  ∑ i, ∑ j, jetMul (fun B => h B i j) (fun B => jetD d i (jetD d j φ) B -
    ∑ a, jetMul (Γ a i j) (jetD d a φ) B) A

noncomputable section

variable [Fintype ι]
variable {k : ι → Four} {G : (ι → ℝ) → Four → CTensor}
  {g h : Finset ι → CTensor}

theorem christoffel_planeCoefficients
    (hg : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (hh : ∀ i j, HasPlaneCoefficients k (fun t X => (G t X)⁻¹ i j) (fun A => h A i j))
    (a i j : Index) :
    HasPlaneCoefficients k (fun t X => christoffel (G t) X a i j)
      (jetChristoffel (2 : ℂ)⁻¹ (derivativeMultiplier k) g h a i j) := by
  have hp (b : Index) :=
    (hh a b).mul ((((hg b j).derivative i).add ((hg b i).derivative j)).sub
      ((hg i j).derivative b))
  change HasPlaneCoefficients k _ (fun A => jetChristoffel (2 : ℂ)⁻¹ (derivativeMultiplier k) g h a i j A)
  simpa only [christoffel, jetChristoffel, jetMul, jetD, div_eq_inv_mul] using
    (HasPlaneCoefficients.sum Finset.univ (fun b _ => hp b)).scale ((2 : ℂ)⁻¹)

theorem ricci_planeCoefficients {Γ : Index → Index → Index → Finset ι → ℂ}
    (hc : ∀ a i j, HasPlaneCoefficients k (fun t X => christoffel (G t) X a i j) (Γ a i j))
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => ric (G t) X i j)
      (fun A => jetRicci (derivativeMultiplier k) Γ A i j) := by
  have hq (a b : Index) := ((hc a a b).mul (hc b j i)).sub ((hc a j b).mul (hc b a i))
  have hp (a : Index) := (((hc a j i).derivative a).sub ((hc a a i).derivative j)).add
    (HasPlaneCoefficients.sum Finset.univ (fun b _ => hq a b))
  exact HasPlaneCoefficients.sum Finset.univ (fun a _ => hp a)

theorem gradProduct_planeCoefficients {v : (ι → ℝ) → PlaneField} {φ : Finset ι → ℂ}
    (hφ : HasPlaneCoefficients k (fun t X => (v t X).2) φ) (i j : Index) :
    HasPlaneCoefficients k (fun t X => gradProduct (v t) X i j)
      (fun A => jetGradProduct (derivativeMultiplier k) φ A i j) :=
  (hφ.derivative i).mul (hφ.derivative j)

theorem box_planeCoefficients {F : (ι → ℝ) → Four → ℂ} {φ : Finset ι → ℂ}
    {Γ : Index → Index → Index → Finset ι → ℂ}
    (hh : ∀ i j, HasPlaneCoefficients k (fun t X => (G t X)⁻¹ i j) (fun A => h A i j))
    (hc : ∀ a i j, HasPlaneCoefficients k (fun t X => christoffel (G t) X a i j) (Γ a i j))
    (hφ : HasPlaneCoefficients k F φ) :
    HasPlaneCoefficients k (fun t X => ∑ i, ∑ j, (G t X)⁻¹ i j *
      (complexD (complexD (F t) j) i X -
        ∑ a, christoffel (G t) X a i j * complexD (F t) a X))
      (jetBox (derivativeMultiplier k) h Γ φ) := by
  have hp (i j a : Index) := (hc a i j).mul (hφ.derivative a)
  have hq (i j : Index) := (hh i j).mul (((hφ.derivative j).derivative i).sub
    (HasPlaneCoefficients.sum Finset.univ (fun a _ => hp i j a)))
  exact HasPlaneCoefficients.sum Finset.univ (fun i _ =>
    HasPlaneCoefficients.sum Finset.univ (fun j _ => hq i j))

end

end QG.Scalar.Scattering

import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Geometry.Spacetime.ADMAlgebra

/-! First-order insensitivity of the canonical residuals to the momentum
representatives used in the off-shell ADM comparison. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open private add sub mul sum div_const inv coordinate from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

private abbrev Param := ℝ × ScalarModel.Four

private theorem matMul_tangent {O : Set Param} {A B C D : Param → Mat3}
    (hA : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hC : ∀ i j, SameParameterTangent O (fun z => C z i j) (fun z => D z i j))
    (i j : Axis) :
    SameParameterTangent O (fun z => (A z * C z) i j) (fun z => (B z * D z) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun k _ => mul (hA i k) (hC k j)

private theorem dot3_tangent {O : Set Param} {A B C D : Param → Mat3}
    (hA : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hC : ∀ i j, SameParameterTangent O (fun z => C z i j) (fun z => D z i j)) :
    SameParameterTangent O (fun z => dot3 (A z) (C z)) (fun z => dot3 (B z) (D z)) := by
  simp only [dot3]
  exact sum fun i _ => sum fun j _ => mul (hA i j) (hC i j)

private theorem square_tangent {O : Set Param} {h P Q : Param → Mat3}
    (hh : ∀ i j, SameParameterTangent O (fun z => h z i j) (fun z => h z i j))
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j)) :
    SameParameterTangent O (fun z => square (h z) (P z)) (fun z => square (h z) (Q z)) := by
  simp only [square, pow_two]
  have hTrace := dot3_tangent hh hP
  exact sub (dot3_tangent hP (matMul_tangent (matMul_tangent hh hP) hh))
    (div_const (mul hTrace hTrace) 2)

/-- The Hamiltonian pressure only uses the value of the two momenta.
Their equal first variations survive all contractions with the common
spatial metric, volume and scalar gradient. -/
theorem sameTangent_pressure {O : Set Param} (hO : IsOpen O) (γ : ℝ)
    {h P Q : Param → Mat3} {π ρ : Param → ℝ} {a : Param → Axis → ℝ}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => (h z)⁻¹ i j) O)
    (hv : ContDiffOn ℝ ∞ (fun z => Real.sqrt (h z).det) O)
    (hv₀ : ∀ z ∈ O, Real.sqrt (h z).det ≠ 0)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun z => a z i) O)
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j))
    (hπ : SameParameterTangent O π ρ) (i j : Axis) :
    SameParameterTangent O (fun z => pressure γ (h z) (P z) (π z) (a z) i j)
      (fun z => pressure γ (h z) (Q z) (ρ z) (a z) i j) := by
  have hHt (i j : Axis) := SameParameterTangent.refl hO (hh i j)
  have hBt (i j : Axis) := SameParameterTangent.refl hO (hB i j)
  have hVol := SameParameterTangent.refl hO hv
  have hVolInv := inv hVol hv₀ hv₀
  have hγv := SameParameterTangent.refl hO (contDiffOn_const.div hv hv₀ :
    ContDiffOn ℝ ∞ (fun z => γ / Real.sqrt (h z).det) O)
  have htr := dot3_tangent hHt hP
  have hsq := square_tangent hHt hP
  have hPhP := matMul_tangent (matMul_tangent hP hHt) hP i j
  have hgrad : ContDiffOn ℝ ∞ (fun z => gradPair (h z)⁻¹ (a z)) O := by
    simp only [gradPair]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hB i j).mul (ha i)).mul (ha j)
  have hRaised : ContDiffOn ℝ ∞ (fun z => raised (h z)⁻¹ (dyad (a z) (a z)) i j) O := by
    simp_rw [raised_dyad]
    exact (ContDiffOn.sum fun k _ => (hB i k).mul (ha k)).mul
      (ContDiffOn.sum fun k _ => (hB j k).mul (ha k))
  have hw := mul hπ hVolInv
  simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
  exact add (mul hγv (sub (sub (mul (SameParameterTangent.refl hO contDiffOn_const) hPhP)
    (mul htr (hP i j))) (mul (div_const hsq 2) (hBt i j))))
    (mul hVol (sub (mul (div_const (sub (SameParameterTangent.refl hO hgrad) (mul hw hw)) 4)
      (hBt i j)) (mul (SameParameterTangent.refl hO contDiffOn_const)
        (SameParameterTangent.refl hO hRaised))))

/-- Equality of momentum jets also carries through the spatial Lie term
in the contravariant momentum rate. The derivative slots are ordered as
the spatial coordinate and then the two matrix entries. -/
theorem sameTangent_momentumLie {O : Set Param} (hO : IsOpen O)
    {P Q : Param → Mat3} {V : Axis → Param → ℝ}
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) O)
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j))
    (i j : Axis) :
    let L := fun (P : Param → Mat3) z => ∑ k : Axis,
      (V k z * d4 (fun x => P (z.1,x) i j) k.succ z.2 +
        d4 (fun x => V k (z.1,x)) k.succ z.2 * P z i j -
        P z k j * d4 (fun x => V i (z.1,x)) k.succ z.2 -
        P z i k * d4 (fun x => V j (z.1,x)) k.succ z.2)
    SameParameterTangent O (L P) (L Q) := by
  dsimp only
  have hD (a b : Axis) := coordinate hO (SameParameterTangent.refl hO (hV a)) b.succ
  exact sum fun k _ => sub
    (sub (add (mul (SameParameterTangent.refl hO (hV k)) (coordinate hO (hP i j) k.succ))
      (mul (hD k k) (hP i j))) (mul (hP k j) (hD i k))) (mul (hP i k) (hD j k))

/-- The scalar constraint depends on the two momentum values through
the ADM quadratic form and the scalar kinetic term. -/
theorem sameTangent_scalarConstraint {O : Set Param} (hO : IsOpen O)
    (γ : ℝ) {h P Q : Param → Mat3} {π ρ v B : Param → ℝ}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hv : ContDiffOn ℝ ∞ v O) (hv₀ : ∀ z ∈ O, v z ≠ 0)
    (hB : ContDiffOn ℝ ∞ B O)
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j))
    (hπ : SameParameterTangent O π ρ) :
    let C := fun (M : Param → Mat3) (α : Param → ℝ) z =>
      γ / v z * square (h z) (M z) + (α z)^2 / (2 * v z) + B z
    SameParameterTangent O (C P π) (C Q ρ) := by
  have hγv : ContDiffOn ℝ ∞ (fun z => γ / v z) O := contDiffOn_const.div hv hv₀
  have hv₂ : ContDiffOn ℝ ∞ (fun z => (2 * v z)⁻¹) O :=
    (contDiffOn_const.mul hv).inv (fun z hz => mul_ne_zero two_ne_zero (hv₀ z hz))
  simpa only [pow_two, div_eq_mul_inv] using
    add (add (mul (SameParameterTangent.refl hO hγv)
      (square_tangent (fun i j => SameParameterTangent.refl hO (hh i j)) hP))
      (mul (mul hπ hπ) (SameParameterTangent.refl hO hv₂)))
      (SameParameterTangent.refl hO hB)

/-- The momentum constraint uses the same metric and scalar-gradient
coefficients with the first spatial derivatives of the substituted
tensor momenta. -/
theorem sameTangent_momentumConstraint {O : Set Param} (hO : IsOpen O)
    {h P Q : Param → Mat3} {π ρ : Param → ℝ}
    {Γ : Param → Axis → Axis → Axis → ℝ} {a : Param → Axis → ℝ}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun z => h z i j) O)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun z => Γ z i j k) O)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun z => a z i) O)
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j))
    (hπ : SameParameterTangent O π ρ) (i : Axis) :
    let C := fun (M : Param → Mat3) (α : Param → ℝ) z =>
      (-2 : ℝ) * (∑ j : Axis, h z i j * ∑ k : Axis,
        (d4 (fun x => M (z.1,x) j k) k.succ z.2 + ∑ l : Axis, Γ z j k l * M z k l)) + α z * a z i
    SameParameterTangent O (C P π) (C Q ρ) := by
  dsimp only
  exact add (mul (SameParameterTangent.refl hO contDiffOn_const)
    (sum fun j _ => mul (SameParameterTangent.refl hO (hh i j))
      (sum fun k _ => add (coordinate hO (hP j k) k.succ)
        (sum fun l _ => mul (SameParameterTangent.refl hO (hΓ j k l)) (hP k l)))))
    (mul hπ (SameParameterTangent.refl hO (ha i)))

end QG.Scalar.Fields

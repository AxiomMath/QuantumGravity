import QG.Scalar.Fields.Slices.ADMScalarWave

/-! Real symmetric matrices for the ADM principal symbol in a spatial frame. -/

noncomputable section

open Matrix Set
open scoped Matrix ContDiff

namespace QG.Scalar.Fields

open ScalarModel

/-- Value, normal derivative, then the three framed spatial derivatives. -/
abbrev ADMWaveSlot := Option (Option Axis)

def admFrameState (R : Mat3) (U : ADMFirstOrderState) : ADMWaveSlot → ℝ
  | none => U.2.2
  | some none => U.1
  | some (some j) => (R *ᵥ U.2.1) j

private def admFrameExchange (v : Axis → ℝ) : ADMWaveSlot → ADMWaveSlot → ℝ
  | some none, some (some k) => v k
  | some (some k), some none => v k
  | _, _ => 0

/-- The diagonal shift and the symmetric normal–spatial exchange. -/
def admFramePrincipal (R : Mat3) (N : ℝ) (V n : Axis → ℝ) :
    Matrix ADMWaveSlot ADMWaveSlot ℝ :=
  -(n ⬝ᵥ V) • 1 + Matrix.of (admFrameExchange ((-N) • (R *ᵥ n)))

theorem admFramePrincipal_contDiffOn {R : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {S : Set Four}
    (hR : ∀ j k, ContDiffOn ℝ ∞ (fun p => R p j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (n : Axis → ℝ) (i j : ADMWaveSlot) :
    ContDiffOn ℝ ∞ (fun p => admFramePrincipal (R p) (N p) (V p) n i j) S := by
  have hshift : ContDiffOn ℝ ∞ (fun p => -(n ⬝ᵥ V p)) S :=
    (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hV k)).neg
  have hrow (k : Axis) : ContDiffOn ℝ ∞ (fun p => (-(N p)) * (R p *ᵥ n) k) S := by
    change ContDiffOn ℝ ∞ (fun p => -(N p) * ∑ l : Axis, R p k l * n l) S
    exact hN.neg.mul (ContDiffOn.sum fun l _ => (hR k l).mul contDiffOn_const)
  unfold admFramePrincipal
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  apply (hshift.mul contDiffOn_const).add
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  all_goals first | exact contDiffOn_const | exact hrow _

theorem admFramePrincipal_symm (R : Mat3) (N : ℝ) (V n : Axis → ℝ) :
    (admFramePrincipal R N V n).IsSymm := by
  apply Matrix.ext
  intro i j
  change admFramePrincipal R N V n j i = admFramePrincipal R N V n i j
  simp only [admFramePrincipal, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, eq_comm (a := j) (b := i)]
  congr 1
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;> rfl

theorem admFramePrincipal_apply (R : Mat3) (N : ℝ) (V n : Axis → ℝ)
    (z : ADMWaveSlot → ℝ) :
    admFramePrincipal R N V n *ᵥ z =
      admFrameState 1
        (-(n ⬝ᵥ V) * z (some none) - N * ((R *ᵥ n) ⬝ᵥ fun j => z (some (some j))),
          (fun j => -(n ⬝ᵥ V) * z (some (some j)) - N * z (some none) * (R *ᵥ n) j),
          -(n ⬝ᵥ V) * z none) := by
  rw [admFramePrincipal, add_mulVec, smul_mulVec, one_mulVec]
  funext j
  rcases j with _ | (_ | j)
  · simp [admFrameState, admFrameExchange, mulVec, dotProduct]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, admFrameState, mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_option, admFrameExchange, zero_mul, zero_add, neg_mul]
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [admFrameState, one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option, admFrameExchange,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    ring

/-- The framed matrix acts exactly as the original geometric principal symbol. -/
theorem admFramePrincipal_intertwines {h R : Mat3} (hR : Rᵀ * R = h⁻¹)
    (N : ℝ) (V n : Axis → ℝ) (U : ADMFirstOrderState) :
    admFramePrincipal R N V n *ᵥ admFrameState R U =
      admFrameState R (admWaveSymbol h N V n U) := by
  have hw : (R *ᵥ n) ⬝ᵥ (R *ᵥ U.2.1) = admSpatialPair h⁻¹ n U.2.1 := by
    rw [admSpatialPair, ← hR, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [admFramePrincipal_apply]
  funext j
  rcases j with _ | (_ | j)
  · rfl
  · exact congrArg (fun x : ℝ => -(n ⬝ᵥ V) * U.1 - N * x) hw
  · simp only [admFrameState, one_mulVec, admWaveSymbol, mulVec_sub, mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- The same principal matrix independently acts on every field component. -/
def admFrameSystemPrincipal {ι : Type*} [DecidableEq ι] (R : Mat3) (N : ℝ) (V n : Axis → ℝ) :
    Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then admFramePrincipal R N V n i.2 j.2 else 0

theorem admFrameSystemPrincipal_symm {ι : Type*} [DecidableEq ι]
    (R : Mat3) (N : ℝ) (V n : Axis → ℝ) :
    (admFrameSystemPrincipal (ι := ι) R N V n).IsSymm := by
  apply Matrix.ext
  intro i j
  change admFrameSystemPrincipal R N V n j i = admFrameSystemPrincipal R N V n i j
  simp only [admFrameSystemPrincipal, Matrix.of_apply, eq_comm (a := j.1) (b := i.1),
    (admFramePrincipal_symm R N V n).apply i.2 j.2]

theorem admFrameSystemPrincipal_intertwines {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h R : Mat3} (hR : Rᵀ * R = h⁻¹) (N : ℝ) (V n : Axis → ℝ)
    (U : ι → ADMFirstOrderState) (a : ι) (j : ADMWaveSlot) :
    (admFrameSystemPrincipal R N V n *ᵥ fun i => admFrameState R (U i.1) i.2) (a, j) =
      admFrameState R (admWaveSymbol h N V n (U a)) j := by
  rw [← admFramePrincipal_intertwines hR]
  simp only [admFrameSystemPrincipal, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by simp

end QG.Scalar.Fields

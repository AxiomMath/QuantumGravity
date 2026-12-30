import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseBody

/-! Spin symmetry identities for the physical label copies. -/

noncomputable section
open Function
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open BindingSourceRotation

open private tripleSpinIndexRelabel from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseSort

theorem tripleSpinRotate_relabel (g : VacancySO3) (σ : Equiv.Perm (Fin 3))
    (v : FixedTotalSpin 1) :
    tripleSpinRotate g (tripleSpinRelabel σ v) = tripleSpinRelabel σ (tripleSpinRotate g v) := by
  apply WithLp.ofLp_injective 2
  funext i
  let R := (tripleMatrixRotation g).val
  simp only [tripleSpinRelabel_apply, tripleSpinRotate, WithLp.ofLp_toLp, spinMix]
  apply Fintype.sum_equiv (tripleSpinIndexRelabel σ.symm)
  intro j
  change spinWeight R i j * v.ofLp (j ∘ σ.symm) =
    spinWeight R (i ∘ σ.symm) (j ∘ σ.symm) * v.ofLp (j ∘ σ.symm)
  exact congrArg (fun c => c * v.ofLp (j ∘ σ.symm))
    (Equiv.prod_comp σ.symm (fun l => spinEntry R (i l) (j l))).symm

theorem tripleSpinRelabel_conj (σ : Equiv.Perm (Fin 3)) (v : FixedTotalSpin 1) (i : Spins 3) :
    conj ((tripleSpinRelabel σ v).ofLp i) =
      (tripleSpinRelabel σ (WithLp.toLp 2 (fun j => conj (v.ofLp j)))).ofLp i :=
  rfl

theorem tripleSpinRelabel_parity (σ : Equiv.Perm (Fin 3)) (v : FixedTotalSpin 1) (i : Spins 3) :
    RowSign.weight i * (tripleSpinRelabel σ v).ofLp i =
      (tripleSpinRelabel σ (WithLp.toLp 2 (fun j => RowSign.weight j * v.ofLp j))).ofLp i := by
  simp only [tripleSpinRelabel_apply]
  rw [tripleSpinRelabel_weight σ.symm i]

end QG.Scalar.Scattering.AnnularFrame

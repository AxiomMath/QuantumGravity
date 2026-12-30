import QG.Approximation.GramKernels.KetParity
import QG.Approximation.GramKernels.CoherentRecipe

/-! Take the signed real sum in every occupation coordinate. The size of the mixture and all coefficients are independent of the shaped site. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Boson


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

def mirrorCoeff (b : Label → ℂ) (z : Label) (w s : ℂ) :=
  ∑ m : Mirror, (1/2 : ℂ) * m.parity s * m.val w * b (m.act z)

theorem mirrorCoeff_formula {b : Label → ℂ} {σ : ℂ}
    (hr : ∀ z, b (reverseLabel z) = conj (b z))
    (hs : ∀ z, b (scalarLabel z) = σ * b z) (z : Label) (w s : ℂ) :
    mirrorCoeff b z w s = (1/2 : ℂ) * (1 + s * σ) * (w * b z + conj (w * b z)) := by
  simp only [mirrorCoeff,Mirror,Fintype.sum_prod_type,Fintype.sum_bool,Mirror.act,
    Mirror.parity,Mirror.val,Bool.false_eq_true,ite_false,ite_true,RingHom.id_apply,hs,hr,map_mul]
  ring

theorem mirrorCoeff_sign {b : Label → ℂ} {σ s : ℂ}
    (hr : ∀ z, b (reverseLabel z) = conj (b z))
    (hs : ∀ z, b (scalarLabel z) = σ * b z)
    (hl : σ * σ = 1) (hp : s = 1 ∨ s = -1) (z : Label) (w : ℂ) :
    conj (mirrorCoeff b z w s) = mirrorCoeff b z w s ∧
    σ * mirrorCoeff b z w s = s * mirrorCoeff b z w s := by
  rw [mirrorCoeff_formula hr hs]
  rcases mul_self_eq_one_iff.mp hl with rfl|rfl <;> rcases hp with rfl|rfl <;>
    simp [map_ofNat,add_comm,mul_add]

theorem sum_slot {r n : ℕ} (v : Stamp r × Fin n → ℂ) :
    (∑ a, v a) = ∑ q, ∑ i, ∑ m : Mirror, v ((m,q),i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_comm

namespace Recipe

variable {k : ℕ} (R : Recipe k) (d : Levels k)
variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

def assemble (i : Fin k) : H.E :=
  ∑ a : R.Slot i, R.coeff d i a • ket hh B U (R.shift i a)

theorem coefficients (i) (m : Occupation (g+s)) :
    (occupationBasis hh U).repr (R.assemble d hh B U i) m =
      ∑ q, ∑ a, mirrorCoeff (fun z => projectionCoeff hh B U z m) (R.start i q a)
        (R.factor i q a) (d.sign i) := by
  simp only [assemble,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul]
  rw [sum_slot]
  rfl

theorem signed (hB : SplitReflection B) (i) :
    SignedLine (occupationBasis hh U) (scalarSigns g s) (d.sign i) (R.assemble d hh B U i) := by
  have he (m : Occupation (g+s)) := mirrorCoeff_sign
    (b := fun z => projectionCoeff hh B U z m)
    (fun z => reverse_ket hh B U z m) (fun z => scalar_ket hh B U hB z m)
    (occSign_sq (scalarSigns_sq g s) m) (d.parity i)
  constructor
  · intro m
    simp only [R.coefficients,map_sum,(fun z w => (he m z w).1)]
  intro m
  simp only [R.coefficients,Finset.mul_sum,(fun z w => (he m z w).2)]

end Recipe
end QG.Approximation

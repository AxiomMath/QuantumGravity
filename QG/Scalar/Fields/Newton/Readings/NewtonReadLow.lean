import QG.Scalar.Fields.Newton.Readings.NewtonReadWords

/-! The scalar, linear, and ordered quadratic layers of the reading polynomial. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {d : ℕ}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

variable (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)

/-- Place the first coordinate operator to the left of the second. -/
def newtonReadBilinear (B A : Fin d → EndE) : EndE :=
  ∑ a : Fin 2 → Fin d, (newtonReadCoefficient g x 2 a : ℂ) • (B (a 0) * A (a 1))

theorem newton_read_layer_zero (T : Fin d → EndE) :
    newtonReadLayer g x T 0 = (g x : ℂ) • (1 : EndE) := by
  rw [newtonReadLayer, Fintype.sum_unique]
  simp [newtonReadCoefficient, newtonReadWord, iteratedFDeriv_zero_apply]

theorem newton_read_layer_one (T : Fin d → EndE) :
    newtonReadLayer g x T 1 =
      ∑ j : Fin d, (fderiv ℝ g x (Pi.single j 1) : ℂ) • T j := by
  rw [newtonReadLayer]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun a => ?_)
  change (newtonReadCoefficient g x 1 a : ℂ) • newtonReadWord T a =
    (fderiv ℝ g x (Pi.single (a 0) 1) : ℂ) • T (a 0)
  simp [newtonReadCoefficient, newtonReadWord, List.ofFn_succ, iteratedFDeriv_one_apply]

theorem newton_read_layer_two (T : Fin d → EndE) :
    newtonReadLayer g x T 2 = newtonReadBilinear g x T T := by
  simp [newtonReadLayer, newtonReadBilinear, newtonReadWord, List.ofFn_succ]

theorem newton_read_layer_one_expand (ε : ℂ) (B A : Fin d → EndE) :
    newtonReadLayer g x (fun j => ε • B j + ε ^ 2 • A j) 1 =
      ε • newtonReadLayer g x B 1 + ε ^ 2 • newtonReadLayer g x A 1 := by
  simp only [newton_read_layer_one, smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_comm (fderiv ℝ g x (Pi.single j 1) : ℂ)]

theorem newton_read_layer_two_expand (ε : ℂ) (B A : Fin d → EndE) :
    newtonReadLayer g x (fun j => ε • B j + ε ^ 2 • A j) 2 =
      ε ^ 2 • newtonReadLayer g x B 2 +
        ε ^ 3 • (newtonReadBilinear g x B A + newtonReadBilinear g x A B) +
        ε ^ 4 • newtonReadLayer g x A 2 := by
  simp only [newton_read_layer_two, newtonReadBilinear, smul_add, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add]
  have h₂ : ε * ε = ε ^ 2 := (pow_two ε).symm
  have h₃₁ : ε * ε ^ 2 = ε ^ 3 := by ring
  have h₃₂ : ε ^ 2 * ε = ε ^ 3 := by ring
  have h₄ : ε ^ 2 * ε ^ 2 = ε ^ 4 := by ring
  rw [h₂, h₃₁, h₃₂, h₄]
  simp only [smul_comm (newtonReadCoefficient g x 2 a : ℂ)]
  abel

end QG.Scalar.Fields

import QG.Scalar.Scattering.Products.PoleReflection

/-! The spin representation on a pole fibre and its conjugated half-turns. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Binding
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open BindingSourceRotation BindingInternalRotation
open private spinEntry_one spinEntry_mul spinEntry_inv spatial_mul spatial_inv
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private poleSpin_tt from QG.Scalar.Scattering.Products.PoleReflection

theorem poleSpin_add (R : Space3 ≃ₗᵢ[ℝ] Space3) (v w : Fibre) :
    poleSpin R (v + w) = poleSpin R v + poleSpin R w := by
  funext i
  simp only [poleSpin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem poleSpin_smul (R : Space3 ≃ₗᵢ[ℝ] Space3) (a : ℂ) (v : Fibre) :
    poleSpin R (a • v) = a • poleSpin R v := by
  funext i
  simp only [poleSpin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem poleSpin_pure (R : Space3 ≃ₗᵢ[ℝ] Space3) {v : Fibre}
    (hv : v sc = 0 ∨ ∀ i j, v (tt i j) = 0) :
    poleSpin R v sc = 0 ∨ ∀ i j, poleSpin R v (tt i j) = 0 := by
  rcases hv with hs | ht
  · exact Or.inl ((poleSpin_scalar R v).trans hs)
  · right
    intro i j
    simp only [poleSpin_tt, ht, mul_zero, Finset.sum_const_zero]

theorem poleSpin_mul (G H : VacancySO3) (v : Fibre) :
    poleSpin (spatial (G * H)) v = poleSpin (spatial G) (poleSpin (spatial H) v) := by
  funext i
  simp only [poleSpin, spinEntry_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem poleSpin_one (v : Fibre) : poleSpin (spatial (1 : VacancySO3)) v = v := by
  classical
  funext i
  simp [poleSpin, spinEntry_one, ite_mul]

theorem poleSpin_inv (G : VacancySO3) (v : Fibre) :
    poleSpin (spatial G⁻¹) (poleSpin (spatial G) v) = v := by
  rw [← poleSpin_mul, inv_mul_cancel, poleSpin_one]

theorem poleSpin_symm (G : VacancySO3) (v : Fibre) :
    poleSpin (spatial G).symm (poleSpin (spatial G) v) = v := by
  rw [← spatial_inv, poleSpin_inv]

private theorem spinEntry_conj (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Component) :
    conj (spinEntry R i j) = spinEntry R i j := by
  rcases i with ⟨a, b⟩ | ⟨⟩ <;> rcases j with ⟨r, s⟩ | ⟨⟩ <;>
    simp [spinEntry]

private theorem poleSpin_conj (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) :
    poleSpin R (fun i => conj (v i)) = fun i => conj (poleSpin R v i) := by
  funext i
  simp only [poleSpin, map_sum, map_mul, spinEntry_conj]

/-- Changing the spatial frame conjugates the anti-linear pole action. -/
theorem poleAnti_conj (G H : VacancySO3) (v : Fibre) :
    poleAnti (spatial (G * H * G⁻¹)) (poleSpin (spatial G) v) =
      poleSpin (spatial G) (poleAnti (spatial H) v) := by
  simp only [poleAnti]
  rw [← poleSpin_conj, ← poleSpin_mul, show G * H * G⁻¹ * G = G * H by simp [mul_assoc],
    poleSpin_mul]

theorem poleAnti_continuous (R : Space3 ≃ₗᵢ[ℝ] Space3) : Continuous (poleAnti R) := by
  apply continuous_pi
  intro i
  change Continuous (fun v : Fibre => ∑ j, spinEntry R i j * conj (v j))
  fun_prop

/-- An involutive rotation gives a symmetric conjugate-linear pairing. -/
theorem poleAnti_symmetric (H : VacancySO3) (hH : H⁻¹ = H) (v w : Fibre) :
    (∑ i, conj (v i) * poleAnti (spatial H) w i) =
      ∑ i, conj (w i) * poleAnti (spatial H) v i := by
  have hEntry (i j : Component) :
      spinEntry (spatial H) i j = spinEntry (spatial H) j i := by
    have he := spinEntry_inv H i j
    rwa [hH, spinEntry_conj] at he
  simp only [poleAnti, poleSpin, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hEntry j i]
    ring

end QG.Scalar.Scattering

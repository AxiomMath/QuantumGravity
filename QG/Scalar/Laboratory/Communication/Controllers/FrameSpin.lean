import QG.ScalarModel.LabFrame
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-! The labelled selector and the scalar head under the rest spin rotation. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open QG.Scalar.Binding (vacancyShellIsometry vacancyShellIsometry_apply)
open QG.Scalar.Binding.BindingSourceRotation (spinMix spinWeight spinEntry)

set_option autoImplicit false

private theorem spinWeight_same_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} {σ τ : Spins n}
    (h : spinWeight R σ τ ≠ 0) (i : Fin n) : σ i = sc ↔ τ i = sc := by
  have hi : spinEntry R (σ i) (τ i) ≠ 0 :=
    fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rcases hs : σ i with ⟨r, s⟩ | u <;> rcases ht : τ i with ⟨r', s'⟩ | u'
  · simp [sc]
  · simp [hs, ht, spinEntry] at hi
  · simp [hs, ht, spinEntry] at hi
  · simp [sc]

theorem highSupport_rest (c : Constants) (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Forty) :
    highSupport c j (vacancyShellIsometry R 40 p) ↔ highSupport c j p := by
  delta highSupport
  simp only [vacancyShellIsometry_apply, R.norm_map]

theorem multiplier_rest_spin (c : Constants) (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (k : Shell n) {σ τ : Spins n} (h : spinWeight R σ τ ≠ 0) :
    multiplier c j (vacancyShellIsometry R n k) σ ↔ multiplier c j k τ := by
  have hSpace : (freeTotal c.hbar (vacancyShellIsometry R n k)).2 = R (freeTotal c.hbar k).2 := by
    simp [freeTotal, Prod.snd_sum, vacancyShellIsometry_apply, map_sum]
  delta multiplier highSupport
  simp only [Function.comp_apply, hSpace, vacancyShellIsometry_apply, R.norm_map,
    spinWeight_same_scalar R h]

private theorem spinEntry_from_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Component) :
    spinEntry R sc v = if v = sc then 1 else 0 := by
  rcases v with ⟨r, s⟩ | u <;> simp [spinEntry, sc]

private theorem spinWeight_from_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (v : Spins n) :
    spinWeight R (fun _ => sc) v = if v = (fun _ => sc) then 1 else 0 := by
  by_cases hv : v = fun _ => sc
  · subst v
    simp [spinWeight, spinEntry_from_scalar]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [ite_eq_right hv]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [spinEntry_from_scalar, ite_eq_right hi])

private theorem spinWeight_finAppend (R : Space3 ≃ₗᵢ[ℝ] Space3) {n m : ℕ}
    (a a' : Spins n) (b b' : Spins m) :
    spinWeight R (Fin.append a b) (Fin.append a' b') = spinWeight R a a' * spinWeight R b b' := by
  simp [spinWeight, Fin.prod_univ_add]

/-- A fixed scalar head contributes the identity to the spin mix of the remaining shell. -/
theorem spinMix_scalar_head (R : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ}
    (u : Spins (40 + m) → ℂ) (a : Spins m) :
    spinMix R u (Fin.append (fun _ : Fin 40 => sc) a) =
      spinMix R (fun b => u (Fin.append (fun _ : Fin 40 => sc) b)) a := by
  let e : Spins 40 × Spins m ≃ Spins (40 + m) := Fin.appendEquiv 40 m
  unfold spinMix
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ d : Spins 40, spinWeight R (Fin.append (fun _ : Fin 40 => sc) a)
    (Fin.append d b) * u (Fin.append d b)) = _
  simp [spinWeight_finAppend, spinWeight_from_scalar, ite_mul]

end QG.Scalar.Measurements.Laboratory

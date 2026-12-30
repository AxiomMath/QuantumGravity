import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryLabels

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding
open BindingSourceRotation (spinWeight spinMix)
open BindingInternalRotation (spatial)
open private spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

def RotationLaw {o i : ℕ} (c : Constants)
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Prop :=
  ∀ (g : VacancySO3) k l, (freeTotal c.hbar k).2 = (freeTotal c.hbar l).2 →
    ∀ a e,
    (∑ b, K a b (ShellMotion (spatial g) o k, ShellMotion (spatial g) i l) *
      spinWeight (spatial g) b e) =
    ∑ b, spinWeight (spatial g) a b * K b e (k,l)

abbrev wLabel (R : Space3 ≃ₗᵢ[ℝ] Space3) {s d : ℕ} (i k : Labels s d) : ℂ :=
  spinWeight R i.2 k.2 * spinWeight R i.1 k.1

private def spinConcat (s d j : ℕ) : Labels s d × Spins j ≃ Spins (s+j+d) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodComm _ _).trans (((Fin.appendEquiv s j).prodCongr (Equiv.refl (Spins d))).trans
      (Fin.appendEquiv (s+j) d)))

private theorem spinWeight_append {p q : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (u v : Spins p) (a b : Spins q) :
    spinWeight R (Fin.append u a) (Fin.append v b) = spinWeight R u v * spinWeight R a b := by
  simp only [spinWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem spinConcat_weight {s d j : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (i k : Labels s d) (a b : Spins j) :
    spinWeight R (spinConcat s d j (i,a)) (spinConcat s d j (k,b)) =
      wLabel R i k * spinWeight R a b := by
  change spinWeight R (Fin.append (Fin.append i.2 a) i.1) (Fin.append (Fin.append k.2 b) k.1) = _
  rw [spinWeight_append, spinWeight_append]
  unfold wLabel
  ring

theorem spinMix_labels {s d j : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Spectator s d)
    (u : Spins (s+j+d) → ℂ) (a : Spins j) :
    spinMix R u (spinTuple z a) =
      ∑ i : Labels s d, ∑ b : Spins j, (wLabel R (label z) i * spinWeight R a b) *
        u (spinTuple (relabel z i) b) := by
  unfold spinMix
  rw [← Equiv.sum_comp (spinConcat s d j), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  change spinWeight R (spinConcat s d j (label z,a)) (spinConcat s d j (i,b)) * _ = _
  rw [spinConcat_weight]
  rfl

theorem label_spin_inner (g : VacancySO3) {s d j : ℕ} (u v : Labels s d → Spins j → ℂ) :
    (∑ i, ∑ a, conj (∑ k, ∑ b, (wLabel (spatial g) i k * spinWeight (spatial g) a b) * u k b) *
      (∑ k, ∑ b, (wLabel (spatial g) i k * spinWeight (spatial g) a b) * v k b)) =
        ∑ i, ∑ a, conj (u i a) * v i a := by
  let e := spinConcat s d j
  have h := spin_inner g (fun t => u (e.symm t).1 (e.symm t).2) (fun t => v (e.symm t).1 (e.symm t).2)
  rw [← Equiv.sum_comp e (fun t => ⟪_, _⟫_ℂ), ← Equiv.sum_comp e (fun t => ⟪_, _⟫_ℂ)] at h
  rw [Fintype.sum_prod_type] at h
  conv at h => rhs; rw [Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, RCLike.inner_apply, smul_eq_mul] at h
  have hInner (f : Labels s d → Spins j → ℂ) (i : Labels s d) (a : Spins j) :
      (∑ b, spinWeight (spatial g) (e (i,a)) b * f (e.symm b).1 (e.symm b).2) =
        ∑ k, ∑ b, (wLabel (spatial g) i k * spinWeight (spatial g) a b) * f k b := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, e, spinConcat_weight]
  simp only [hInner] at h
  simpa only [mul_comm] using h

end FittedCartesianSymmetry
end QG.Scalar.Scattering

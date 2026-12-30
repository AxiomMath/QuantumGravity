import QG.Scalar.Scattering.Trees.Vertices.TreePairEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Degree-three scalar wave coefficient for a metric with no singleton modes. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

theorem wardJetMul_triple (f g : Finset ι → ℂ) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    jetMul f g {a,b,c} =
      f ∅ * g {a,b,c} + f {a} * g {b,c} + f {b} * g {a,c} + f {c} * g {a,b} +
      f {a,b} * g {c} + f {a,c} * g {b} + f {b,c} * g {a} + f {a,b,c} * g ∅ := by
  unfold jetMul
  rw [Finset.sum_powerset_insert (by simp [hab, hac] : a ∉ ({b,c} : Finset ι))]
  simp only [Finset.sum_powerset_insert (by simp [hbc] : b ∉ ({c} : Finset ι))]
  have hc : ({c} : Finset ι).powerset = {∅, {c}} := by
    ext B
    simp [Finset.subset_singleton_iff]
  rw [hc]
  simp [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase,
    Finset.erase_insert_of_ne, hab, hac, hbc]
  abel

theorem jetBox_triple_of_singleton_scalar (d : Finset ι → Index → ℂ)
    (h : JetTensor ι ℂ) (Γ : Index → Index → Index → Finset ι → ℂ)
    (φ : Finset ι → ℂ) (hφ : ∀ B, φ B = if B.card = 1 then 1 else 0)
    (hh : h ∅ = metricEta) (hh₁ : ∀ l, h {l} = 0)
    (hΓ₀ : ∀ l i j, Γ l i j ∅ = 0)
    (hΓ₁ : ∀ a l i j, Γ l i j {a} = 0) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    jetBox d h Γ φ {a,b,c} =
      ∑ i, ∑ j, (h {a,b} i j * (d {c} i * d {c} j) +
        h {a,c} i j * (d {b} i * d {b} j) + h {b,c} i j * (d {a} i * d {a} j) -
        (metricEta : CTensor) i j *
          (∑ l, (Γ l i j {a,b} * d {c} l + Γ l i j {a,c} * d {b} l + Γ l i j {b,c} * d {a} l))) := by
  have hcard : ({a,b,c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  unfold jetBox
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [wardJetMul_triple _ _ hab hac hbc, jetD, hφ, Finset.card_empty,
    Finset.card_singleton, Finset.card_pair hab, Finset.card_pair hac, Finset.card_pair hbc,
    hcard, hh, hh₁, hΓ₀, hΓ₁, Matrix.zero_apply]
  norm_num [wardJetMul_empty, wardJetMul_singleton, wardJetMul_pair _ _ hab,
    wardJetMul_pair _ _ hac, wardJetMul_pair _ _ hbc, jetD, hφ, hΓ₀, hΓ₁,
    Finset.card_pair hab, Finset.card_pair hac, Finset.card_pair hbc]
  ring

end QG.Scalar.Scattering

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite domination of mixed products by pure products. The same
linear combination is taken on each leg, so the pure products come
from genuine amplitudes with their original screen constraints. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Scattering

private theorem clusterMajorant_nonzero {r k : ℕ} (w : Fin r → Fin k → ℂ)
    (hw : ∀ l, w l ≠ 0) :
    ∃ z : Fin k → ℂ, (∏ l, ∑ h, z h * w l h) ≠ 0 := by
  let L (l : Fin r) : Module.Dual ℂ (Fin k → ℂ) :=
    { toFun := fun z => ∑ h, z h * w l h
      map_add' := by intro u v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a u; simp [mul_assoc, Finset.mul_sum] }
  have hL (l : Fin r) : ∃ z, L l z ≠ 0 := by
    obtain ⟨h, hh⟩ := Function.ne_iff.mp (hw l)
    refine ⟨Pi.single h 1, ?_⟩
    change (∑ j, (Pi.single h 1 : Fin k → ℂ) j * w l j) ≠ 0
    simpa [Pi.single_apply] using hh
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists L hL
  exact ⟨z, Finset.prod_ne_zero_iff.mpr fun l _ => hz l⟩

/-- A finite choice of linear combinations works simultaneously for all
momentum tuples, spin assignments and assignments of legs to factors. -/
theorem cluster_coherent_majorant (r k : ℕ) :
    ∃ s : Finset (Fin k → ℂ), ∃ C : ℝ,
      ∀ (w : Fin r → Fin k → ℂ) (σ : Fin r → Fin k),
        ‖∏ l, w l (σ l)‖ ≤ ∑ z ∈ s, C * ‖∏ l, ∑ h, z h * w l h‖ := by
  let K := {w : Fin r → Fin k → ℂ | ∀ l, ‖w l‖ = 1}
  have hK : IsCompact K := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (isCompact_pi_infinite (fun _ : Fin r => isCompact_sphere (0 : Fin k → ℂ) 1))
  let P (z : Fin k → ℂ) (w : Fin r → Fin k → ℂ) := ‖∏ l, ∑ h, z h * w l h‖
  have hc (z : Fin k → ℂ) : Continuous (P z) := by unfold P; fun_prop
  let U (z : Fin k → ℂ) := {w | 0 < P z w}
  have hcov : K ⊆ ⋃ z, U z := by
    intro w hw
    obtain ⟨z, hz⟩ := clusterMajorant_nonzero w (fun l => norm_pos_iff.mp (by rw [hw l]; norm_num))
    exact mem_iUnion.mpr ⟨z, norm_pos_iff.mpr hz⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun z => isOpen_lt continuous_const (hc z)) hcov
  have hpos (w : Fin r → Fin k → ℂ) (hw : w ∈ K) : 0 < ∑ z ∈ s, P z w := by
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hs hw)
    exact lt_of_lt_of_le (show 0 < P z w from h)
      (Finset.single_le_sum (f := fun y => P y w) (fun y _ => norm_nonneg _) hz)
  obtain ⟨δ,hδ,hl⟩ := hK.exists_forall_le'
    (continuous_finsetSum s (fun z _ => hc z)).continuousOn hpos
  refine ⟨s,δ⁻¹,fun w σ => ?_⟩
  by_cases hw : ∀ l, w l ≠ 0
  · let u (l : Fin r) := (‖w l‖⁻¹ : ℂ) • w l
    have hu : u ∈ K := fun l => norm_smul_inv_norm (hw l)
    let q := ∏ l, ‖w l‖
    have hq : 0 ≤ q := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    have he (z : Fin k → ℂ) : P z w = q * P z u := by
      have h (l : Fin r) : (∑ h, z h * w l h) =
          (‖w l‖ : ℂ) * ∑ h, z h * u l h := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hn : (‖w l‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hw l))
        dsimp only [u, Pi.smul_apply, smul_eq_mul]
        field_simp
      simp only [P, h, Finset.prod_mul_distrib, norm_mul, norm_prod, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), q]
    change _ ≤ ∑ z ∈ s, δ⁻¹ * P z w
    calc
      _ ≤ q := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => norm_le_pi_norm (w l) (σ l))
      _ = δ⁻¹ * (q * δ) := by field_simp
      _ ≤ δ⁻¹ * (q * ∑ z ∈ s, P z u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl u hu) hq) (by positivity)
      _ = _ := by simp only [he, Finset.mul_sum]
  · obtain ⟨l, hl⟩ := not_forall.mp hw
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [not_ne_iff.mp hl]; rfl), norm_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)

end QG.Scalar.Scattering

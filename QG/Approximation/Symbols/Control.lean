import QG.Approximation.Symbols.SpectralCut

/-! A common continuous gauge for L² approximation and spectral localization. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal
namespace QG.Approximation
open ScalarModel

def control : Seminorm ℝ Slice :=
  (normSeminorm ℝ SliceL2).comp inL2.toLinearMap +
    ∑ i : Component, (2^8 : ℝ≥0) • (envelope 8 1).comp (spectrum i).toLinearMap

theorem control_apply (v : Slice) :
    control v = ‖inL2 v‖ + ∑ i : Component, 2^8 * envelope 8 1 (spectrum i v) := by
  simp only [control, add_apply, sum_apply, smul_apply, NNReal.smul_def,
    Seminorm.comp_apply, smul_eq_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  rfl

theorem continuous_control : Continuous ⇑control := by
  simp_rw [show ⇑control = _ from funext control_apply]
  exact inL2.continuous.norm.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_envelope _ _).comp (spectrum i).continuous))

theorem norm_le_control (v : Slice) : ‖inL2 v‖ ≤ control v := by
  rw [control_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (apply_nonneg _ _))

theorem spectrum_control (v : Slice) (i : Component) {d : ℕ} (hd : d ≤ 1) (k : Space3) :
    (1 + ‖k‖)^8 * ‖iteratedFDeriv ℝ d (spectrum i v) k‖ ≤ control v := by
  rw [control_apply]
  exact (envelope_bound _ 8 1 hd _).trans
    ((Finset.single_le_sum (f := fun j => 2^8 * envelope 8 1 (spectrum j v))
      (fun j _ => mul_nonneg (by positivity) (apply_nonneg _ _))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem spectrum_decay (v : Slice) (i : Component) (k : Space3) :
    (1 + ‖k‖)^8 * ‖spectrum i v k‖ ≤ control v := by
  simpa only [norm_iteratedFDeriv_zero] using spectrum_control v i (Nat.zero_le _) k

theorem spectrum_lipschitz {v : Slice} (hv : control v ≤ 1) (i : Component) :
    LipschitzWith 1 (spectrum i v) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (spectrum i v).differentiable
  intro k
  have he := (spectrum_control v i le_rfl k).trans hv
  rw [norm_iteratedFDeriv_one] at he
  exact NNReal.coe_le_coe.mp
    ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg _)))).trans he)

theorem compactSpectrum.span {V : Type} [AddCommGroup V] [Module ℝ V]
    {R : ℝ} (L : V →ₗ[ℝ] Slice) {s : Set V} (h : ∀ x ∈ s, compactSpectrum R (L x))
    {v : V} (hv : v ∈ Submodule.span ℝ s) : compactSpectrum R (L v) := by
  intro i k hk
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx i k hk
  | zero => rw [map_zero, map_zero]; rfl
  | add x y _ _ ihx ihy => rw [map_add, map_add, add_apply, ihx, ihy, add_zero]
  | smul r x _ ih => rw [map_smul, map_smul, smul_apply, ih, smul_zero]

end QG.Approximation

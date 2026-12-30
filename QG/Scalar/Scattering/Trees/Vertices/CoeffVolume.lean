import QG.Scalar.Scattering.Trees.Vertices.CoeffLinear
import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth

/-! The square identity for the volume factor gives a coefficient recursion. -/

noncomputable section
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nonempty coefficient of the volume factor is determined by its square and the
coefficients indexed by nonempty proper subsets. -/
theorem coefficient_volume_factor (A : Finset ι) (hA : A.Nonempty)
    {g : (ι → ℝ) → CTensor} (hg : ContDiffAt ℝ ∞ g 0) (h0 : g 0 = eta) :
    let V := fun t => (-(g t).det) ^ (1 / 2 : ℂ)
    coefficient A V = (coefficient A (fun t => -(g t).det) -
      ∑ B ∈ (A.powerset.erase A).erase ∅, coefficient B V * coefficient (A \ B) V) / 2 := by
  let V := fun t => (-(g t).det) ^ (1 / 2 : ℂ)
  change coefficient A V = (coefficient A (fun t => -(g t).det) -
    ∑ B ∈ (A.powerset.erase A).erase ∅, coefficient B V * coefficient (A \ B) V) / 2
  have hdet : (g 0).det = -1 := h0 ▸ det_eta
  have hV : ContDiffAt ℝ ∞ V 0 := smooth_volume_factor hg hdet
  have hV0 : coefficient ∅ V = 1 := by
    rw [coefficient_empty]
    simp [V, hdet]
  have hsquare (t : ι → ℝ) : V t * V t = -(g t).det := by
    simpa only [V, one_div, pow_two] using Complex.cpow_ofNat_inv_pow (-(g t).det) 2
  let term (B : Finset ι) := coefficient B V * coefficient (A \ B) V
  have hmul : coefficient A (fun t => -(g t).det) = ∑ B ∈ A.powerset, term B := by
    simpa only [hsquare] using coefficient_mul A hV hV
  have hEmpty : ∅ ∈ A.powerset.erase A :=
    Finset.mem_erase.mpr ⟨hA.ne_empty.symm, Finset.empty_mem_powerset A⟩
  rw [← Finset.sum_erase_add A.powerset term (Finset.mem_powerset_self A),
      ← Finset.sum_erase_add (A.powerset.erase A) term hEmpty] at hmul
  simp only [term, Finset.sdiff_self, Finset.sdiff_empty, hV0, mul_one, one_mul] at hmul
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
  rw [hmul]
  ring

end QG.Scalar.Scattering

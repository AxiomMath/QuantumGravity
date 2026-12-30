import QG.Geometry.Hamiltonian.BulkTests

/-! Continuity of the constrained bulk densities. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

private theorem grad2_continuous {f : Function3} (hf : ContDiff ℝ 2 f) : Continuous (grad2 f) :=
  continuous_finsetSum _ fun i _ => partialD_continuous (partialD_smooth (m := 1) hf i) i

private theorem current_divergence_continuous {v : Vector3} (hv : Current v) : Continuous (divergence v) :=
  continuous_finsetSum _ fun i _ => partialD_continuous (hv i) i

variable {c : Constants} {z : Label} {p : Potentials}

private theorem regular_excessFlux_current (hc : Constraints c z p) (hp : RegularPotential p) :
    Current (excessFlux (metric c z p)) :=
  excessFlux_current (metric_smooth₂ c z (hp.1 2)) (metric_det_pos hc)

theorem bulkEnergy_continuous (hc : Constraints c z p) (hp : RegularPotential p) :
    Continuous (bulkEnergy c z p) := by
  have he : bulkEnergy c z p = fun x =>
      (-2 * grad2 p.u x + divergence (excessFlux (metric c z p)) x) / c.gamma := by
    funext x
    apply (eq_div_iff (gamma_pos c).ne').2
    rw [mul_comm]
    exact (bulk_constraint hc (hp.1 2) x).symm
  rw [he]
  exact ((continuous_const.mul (grad2_continuous (hp.1 2))).add
    (current_divergence_continuous (regular_excessFlux_current hc hp))).div_const _

theorem testedSource_continuous (hc : Constraints c z p) (hp : RegularPotential p) :
    Continuous (testedSource c z p) := by
  have hY (i : Axis) : ContDiff ℝ 2 (p.Y i) := hp.2.1 i 2
  have hJ := regular_excessFlux_current hc hp
  have hV (i : Axis) : Continuous (vectorSource c z p i) := by
    rw [← funext (constrained_vector hc hY i)]
    exact (grad2_continuous (hY i)).add
      (continuous_const.mul (partialD_continuous (divergence_smooth hY) i))
  have h₁ : Continuous (fun x => c.gamma / 2 * p.u x * bulkEnergy c z p x) :=
    (continuous_const.mul (hp.1 1).continuous).mul (bulkEnergy_continuous hc hp)
  have h₂ : Continuous (fun x => (∑ i, partialD p.u i x * excessFlux (metric c z p) i x) / 2) :=
    (continuous_finsetSum _ fun i _ => (partialD_continuous (hp.1 1) i).mul (hJ i).continuous).div_const _
  have h₃ : Continuous (fun x => ∑ i, p.Y i x * vectorSource c z p i x) :=
    continuous_finsetSum _ fun i _ => (hY i).continuous.mul (hV i)
  exact (h₁.add h₂).sub h₃

end QG.Geometry

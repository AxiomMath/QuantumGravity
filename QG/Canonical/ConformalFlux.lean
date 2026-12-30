import QG.Canonical.FirstOrder

/-! The connection flux of a positive conformal factor on three-dimensional space. -/

noncomputable section

namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

def conformalMetric (ψ : Function3) : Metric3 :=
  fun x => (ψ x)^4 • (1 : Mat3)

private theorem conformal_inv (ψ : Function3) (x : Space3) (hx : ψ x ≠ 0) :
    (conformalMetric ψ x)⁻¹ = ((ψ x)^4)⁻¹ • (1 : Mat3) := by
  apply Matrix.inv_eq_left_inv
  rw [conformalMetric, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hx),
    mul_one, one_smul]

private theorem conformal_densInv (ψ : Function3) (x : Space3) (hx : 0 < ψ x) :
    densInv (conformalMetric ψ) x = (ψ x)^2 • (1 : Mat3) := by
  have hdet : (conformalMetric ψ x).det = ((ψ x)^6)^2 := by
    rw [conformalMetric, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    ring
  rw [densInv, conformal_inv ψ x hx.ne', hdet, Real.sqrt_sq (pow_nonneg hx.le 6), smul_smul]
  congr 1
  field_simp [hx.ne']

private theorem conformal_entryD {ψ : Function3} {x : Space3}
    (hψ : DifferentiableAt ℝ ψ x) (i a b : Axis) :
    partialD (fun y => conformalMetric ψ y a b) i x =
      (4 * (ψ x)^3 * partialD ψ i x) * kr a b := by
  have hentry : (fun y => conformalMetric ψ y a b) = fun y => kr a b * (ψ y)^4 := by
    funext y
    rw [conformalMetric, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← kr, mul_comm]
  have hpow : partialD (fun y => (ψ y)^4) i x = 4 * (ψ x)^3 * partialD ψ i x := by
    rw [partialD, (hψ.hasFDerivAt.pow 4).fderiv]
    norm_num [partialD, smul_eq_mul, nsmul_eq_mul]
  rw [hentry, partialD_scale]
  change kr a b * partialD (fun y => (ψ y)^4) i x = _
  rw [hpow]
  ring

private theorem conformal_gamma {ψ : Function3} {x : Space3}
    (hx : ψ x ≠ 0) (hψ : DifferentiableAt ℝ ψ x) (a i j : Axis) :
    gamma3 (conformalMetric ψ) x a i j = (2 / ψ x) *
      (partialD ψ i x * kr a j + partialD ψ j x * kr a i - partialD ψ a x * kr i j) := by
  unfold gamma3
  simp_rw [conformal_inv ψ x hx, conformal_entryD hψ, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  field_simp [hx]
  ring

private theorem connFlux_scalar_identity (α β : ℝ) (v : Axis → ℝ) (k : Axis) :
    connFlux (α • (1 : Mat3))
      (fun a i j => β * (v i * kr a j + v j * kr a i - v a * kr i j)) k =
      -4 * α * β * v k := by
  fin_cases k <;>
    norm_num [connFlux, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three, kr] <;> ring

theorem flux_conformal {ψ : Function3} (hpos : ∀ x, 0 < ψ x) (hψ : ContDiff ℝ 2 ψ)
    (k : Axis) (x : Space3) :
    flux (conformalMetric ψ) k x = -8 * ψ x * partialD ψ k x := by
  have hd := hψ.differentiable (by decide) x
  have hΓ : gamma3 (conformalMetric ψ) x = fun a i j => (2 / ψ x) *
      (partialD ψ i x * kr a j + partialD ψ j x * kr a i - partialD ψ a x * kr i j) :=
    funext fun a => funext fun i => funext fun j => conformal_gamma (hpos x).ne' hd a i j
  rw [flux, conformal_densInv ψ x (hpos x), hΓ, connFlux_scalar_identity]
  field_simp [(hpos x).ne']
  ring

theorem divergence_conformal {ψ : Function3} (hpos : ∀ x, 0 < ψ x) (hψ : ContDiff ℝ 2 ψ)
    (x : Space3) :
    divergence (flux (conformalMetric ψ)) x =
      -8 * grad2 ψ x - 8 * divergence (fun k y => (ψ y - 1) * partialD ψ k y) x := by
  let gradient : Vector3 := fun k => partialD ψ k
  let correction : Vector3 := fun k y => (ψ y - 1) * partialD ψ k y
  have hg : Current gradient := fun k => partialD_smooth (m := 1) hψ k
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hc : Current correction := fun k => (h1.sub contDiff_const).mul (hg k)
  have hflux : flux (conformalMetric ψ) = (-8 : ℝ) • (gradient + correction) := by
    funext k y
    rw [flux_conformal hpos hψ]
    change -8 * ψ y * partialD ψ k y = -8 * (partialD ψ k y + (ψ y - 1) * partialD ψ k y)
    ring
  rw [hflux, div_scale, hg.div_add hc]
  change -8 * (grad2 ψ x + divergence correction x) =
    -8 * grad2 ψ x - 8 * divergence correction x
  ring

end QG.Canonical.Energy

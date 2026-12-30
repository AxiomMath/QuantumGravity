import QG.Scalar.Geometry.Spacetime.HarmonicPatchData

/-! The reconstructed scalar velocity is the physical scalar normal jet on
an actual canonical comparison wait. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment Gauge

private theorem fderiv_fixed_space {φ : Function4} {t : ℝ} {r : Space3}
    (hφ : DifferentiableAt ℝ φ (t,r)) :
    HasDerivAt (fun s => φ (s,r)) (fderiv ℝ φ (t,r) (1,0)) t := by
  have h := (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  exact hφ.hasFDerivAt.comp_hasDerivAt t h

private theorem fderiv_fixed_time {φ : Function4} {t : ℝ} {r : Space3}
    (hφ : DifferentiableAt ℝ φ (t,r)) (i : Axis) :
    partialD (fun s => φ (t,s)) i r = fderiv ℝ φ (t,r) (0,axis i) := by
  let J : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have h : HasFDerivAt (fun s : Space3 => (t,s)) J r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  exact DFunLike.congr_fun (hφ.hasFDerivAt.comp r h).fderiv (axis i)

private theorem normal_scalar_jet {φ : Function4} {t : ℝ} {r : Space3}
    (hφ : DifferentiableAt ℝ φ (t,r)) {N : ℝ} (hN : 0 < N) (V : Space3) {D : ℝ}
    (hv : HasDerivAt (fun s => φ (s,r))
      (N * D + ∑ i, V i * partialD (fun s => φ (t,s)) i r) t) :
    fderiv ℝ φ (t,r) (admUnitNormal N V) = D := by
  have ht := (fderiv_fixed_space hφ).deriv.symm.trans hv.deriv
  have hx : fderiv ℝ φ (t,r) (0,V) = ∑ i, V i * partialD (fun s => φ (t,s)) i r := by
    rw [linear_expansion (fderiv ℝ φ (t,r)) (0,V), Fin.sum_univ_succ]
    change 0 • fderiv ℝ φ (t,r) (1,0) + ∑ i : Axis, V i • fderiv ℝ φ (t,r) (0,axis i) = _
    simp only [smul_eq_mul, zero_mul, zero_add, fderiv_fixed_time hφ]
  have he : admUnitNormal N V = N⁻¹ • ((1,0) - (0,V) : Four) := by
    ext <;> simp [admUnitNormal, smul_neg, smul_eq_mul]
  rw [he, map_smul, map_sub, ht, hx]
  simp only [add_sub_cancel_right, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- On the actual comparison wait, the reconstructed scalar momentum is the
Fréchet derivative along the future ADM unit normal. -/
theorem comparisonWait_scalar_normal_jet {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    (r : Space3) :
    let A := comparisonWait e y δ t ht
    let a := e.lift (e.flow y t)
    let N := 1 + a.2.1 r
    let V := WithLp.toLp 2 (fun j : Axis => a.2.2 j r)
    fderiv ℝ A.scalar (t,r) (admUnitNormal N V) = A.cauchy.normalScalar r := by
  intro A a N V
  have hA := comparisonWait_solved e hy hsize hδ ht
  have hopen := hA.times_open.prod (isOpen_univ : IsOpen (univ : Set Space3))
  have hp : (t,r) ∈ A.times ×ˢ (univ : Set Space3) := ⟨ht,mem_univ _⟩
  have hφ := (hA.scalar_smooth.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hflow.2 t (Ioo_subset_Icc_self ht)
  have hN : 0 < N := ((e.constrained _ hb hs).1.margins r).2.1
  exact normal_scalar_jet hφ hN V (comparisonWait_velocities e hy hsize hδ ht r).scalarADM

end QG.Scalar.Geometry

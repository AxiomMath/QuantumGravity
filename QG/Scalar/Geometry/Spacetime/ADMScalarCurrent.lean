import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! The densitized scalar current of the ADM metric. -/

noncomputable section
open scoped Classical ContDiff Matrix
open QG.ScalarModel QG.Geometry QG.Canonical Matrix

namespace QG.Scalar.Geometry.ADM

def scalarCurrent (g : Metric4) (φ : Function4) (i : Index) (p : ScalarModel.Four) : ℝ :=
  massElement (g p) * ((g p)⁻¹ *ᵥ (fun j => d4 φ j p)) i

theorem d4_time {F : Function4} {t : ℝ} {r : Space3}
    (h : DifferentiableAt ℝ F (t, r)) :
    d4 F 0 (t, r) = deriv (fun s => F (s, r)) t := by
  have hv := (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  exact (h.hasFDerivAt.comp_hasDerivAt t hv).deriv.symm

theorem d4_space {F : Function4} {t : ℝ} {r : Space3}
    (h : DifferentiableAt ℝ F (t, r)) (i : Axis) :
    d4 F i.succ (t, r) = partialD (fun x => F (t, x)) i r := by
  let L := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
  have hv : HasFDerivAt (fun x => (t, x)) L r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  exact congrArg (fun M : Space3 →L[ℝ] ℝ => M (axis i))
    (h.hasFDerivAt.comp r hv).fderiv |>.symm

private theorem normalScalar_path {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3}
    (hv : let a := lift (f t)
      HasDerivAt (fun s => position (f s) sc r)
        (Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 r).phi t)
    (hn : 0 < 1 + (lift (f t)).2.1 r) :
    let a := lift (f t)
    (deriv (fun s => position (f s) sc r) t -
      ∑ j, a.2.2 j r * partialD (position (f t) sc) j r) / (1 + a.2.1 r) =
      velocity (f t) sc r / Real.sqrt (spatialMetric c (f t) a r).det := by
  dsimp only
  rw [hv.deriv]
  simp only [Hamiltonian.generator, Energy.data, Pi.add_apply, Pi.one_apply,
    add_sub_cancel_right, mul_div_cancel_left₀ _ hn.ne']
  rfl

theorem scalarCurrent_path_time {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (hs : DifferentiableAt ℝ (scalarPath f) (t, r))
    (hv : let a := lift (f t)
      HasDerivAt (fun s => position (f s) sc r)
        (Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 r).phi t)
    (hh : (spatialMetric c (f t) (lift (f t)) r).PosDef)
    (hn : 0 < 1 + (lift (f t)).2.1 r) :
    scalarCurrent (metricPath c lift f) (scalarPath f) 0 (t, r) =
      -velocity (f t) sc r := by
  let a := lift (f t)
  let h := spatialMetric c (f t) a r
  let N := 1 + a.2.1 r
  let V := fun j => a.2.2 j r
  let π := velocity (f t) sc r
  change massElement (assemble h N V) *
    ((assemble h N V)⁻¹ *ᵥ (fun j => d4 (scalarPath f) j (t, r))) 0 = -π
  rw [massElement_assemble h N V hh hn, inv_assemble_mulVec h N V hh hn]
  simp only [Fin.cases_zero, d4_time hs, d4_space hs]
  have hs' := normalScalar_path hv hn
  change (deriv (fun s => position (f s) sc r) t -
    ∑ j, V j * partialD (position (f t) sc) j r) / N = π / Real.sqrt h.det at hs'
  change N * Real.sqrt h.det * (-((deriv (fun s => position (f s) sc r) t -
    ∑ j, V j * partialD (position (f t) sc) j r) / N) / N) = -π
  rw [hs']
  calc
    _ = -π * (Real.sqrt h.det / Real.sqrt h.det) * (N / N) := by ring
    _ = _ := by rw [div_self (Real.sqrt_pos_of_pos hh.det_pos).ne',
      div_self (show N ≠ 0 from hn.ne'), mul_one, mul_one]

theorem scalarCurrent_path_space {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (hs : DifferentiableAt ℝ (scalarPath f) (t, r))
    (hv : let a := lift (f t)
      HasDerivAt (fun s => position (f s) sc r)
        (Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
          (1 + a.2.1) a.2.2 r).phi t)
    (hh : (spatialMetric c (f t) (lift (f t)) r).PosDef)
    (hn : 0 < 1 + (lift (f t)).2.1 r) (i : Axis) :
    let a := lift (f t)
    let z := Energy.data (f t)
    scalarCurrent (metricPath c lift f) (scalarPath f) i.succ (t, r) =
      Hamiltonian.scalarFlow (z.metric c (Energy.potentials a)) z (1 + a.2.1) a.2.2 i r := by
  let a := lift (f t)
  let h := spatialMetric c (f t) a r
  let N := 1 + a.2.1 r
  let V := fun j => a.2.2 j r
  let π := velocity (f t) sc r
  let d := fun j => partialD (position (f t) sc) j r
  change massElement (assemble h N V) *
    ((assemble h N V)⁻¹ *ᵥ (fun j => d4 (scalarPath f) j (t, r))) i.succ = _
  rw [massElement_assemble h N V hh hn, inv_assemble_mulVec h N V hh hn]
  simp only [Fin.cases_succ, d4_time hs, d4_space hs]
  have hs' := normalScalar_path hv hn
  change (deriv (fun s => position (f s) sc r) t -
    ∑ j, V j * d j) / N = π / Real.sqrt h.det at hs'
  change N * Real.sqrt h.det * ((h⁻¹ *ᵥ d) i +
    V i * ((deriv (fun s => position (f s) sc r) t - ∑ j, V j * d j) / N) / N) = _
  rw [hs']
  simp only [Hamiltonian.scalarFlow, Energy.data, densInv, Pi.add_apply,
    Pi.one_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
  change N * Real.sqrt h.det * ((∑ j, h⁻¹ i j * d j) + V i * (π / Real.sqrt h.det) / N) =
    N * (∑ j, Real.sqrt h.det * h⁻¹ i j * d j) + V i * π
  simp only [mul_assoc, ← Finset.mul_sum]
  calc
    _ = N * (Real.sqrt h.det * ∑ j, h⁻¹ i j * d j) +
        V i * π * (Real.sqrt h.det / Real.sqrt h.det) * (N / N) := by ring
    _ = _ := by rw [div_self (Real.sqrt_pos_of_pos hh.det_pos).ne',
      div_self (show N ≠ 0 from hn.ne'), mul_one, mul_one]

end QG.Scalar.Geometry.ADM

import QG.Scalar.Fields.Slices.ADMFrameBoundary
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import QG.Scalar.Geometry.Spacetime.ADMLegendre
import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Variation of the ADM mean curvature through the spatial volume density. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open QG.Geometry (MatVariation dot3_trace)
open QG.Scalar.Geometry.Gauge (d4_sum d4_mul)
open QG.Scalar.Fields (hasDerivAt_d4_of_family)
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private matrix_det_at from QG.Scalar.Geometry.Dirichlet.HamiltonianJet
open private inverse_contract_lower slice_metric_derivative from QG.Scalar.Fields.Slices.ADMFrameBoundary

/-- The positive spatial volume density in the background coordinates. -/
def boundarySpatialVolume {E : Type*} (h : E → Mat3) (p : E) : ℝ :=
  Real.sqrt (h p).det

theorem boundarySpatialVolume_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {h : E → Mat3} {p : E}
    (hs : ∀ i j, ContDiffAt ℝ n (fun q => h q i j) p) (hp : (h p).PosDef) :
    ContDiffAt ℝ n (boundarySpatialVolume h) p :=
  (matrix_det_at hs).sqrt hp.det_pos.ne'

private theorem d4_boundarySpatialVolume {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {p : Four} (H : RegularADM h N V p) (i : Index) :
    d4 (boundarySpatialVolume h) i p =
      boundarySpatialVolume h p *
        (dot3 (h p)⁻¹ (Matrix.of fun a b => d4 (fun q => h q a b) i p) / 2) := by
  let q := fun t : ℝ => p + t • unit4 i
  have hq0 : q 0 = p := by simp [q]
  have hq : HasDerivAt q (unit4 i) 0 := by
    simpa [q] using (((hasDerivAt_id' (0 : ℝ)).smul
      (hasDerivAt_const (0 : ℝ) (unit4 i))).const_add p)
  have hvar : MatVariation (h ∘ q) (Matrix.of fun a b => d4 (fun q => h q a b) i p) :=
    fun a b => ((H.spatial a b).differentiableAt two_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hq hq0.symm
  have hp := H.positive.self_of_nhds.1
  have hv := hvar.volume (by rw [Function.comp_apply, hq0]; exact isHermitian_iff_isSymm.mp hp.1)
    (by rw [Function.comp_apply, hq0]; exact hp.det_pos)
  have hv' := (boundarySpatialVolume_smoothAt H.spatial hp).differentiableAt two_ne_zero
    |>.hasFDerivAt |>.comp_hasDerivAt_of_eq 0 hq hq0.symm
  change HasDerivAt (boundarySpatialVolume h ∘ q) (d4 (boundarySpatialVolume h) i p) 0 at hv'
  simpa only [Function.comp_apply, hq0, boundarySpatialVolume] using hv'.unique hv

private theorem d4_boundaryLogVolume {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {p : Four} (H : RegularADM h N V p) (i : Index) :
    d4 (fun q => Real.log (boundarySpatialVolume h q)) i p =
      dot3 (h p)⁻¹ (Matrix.of fun a b => d4 (fun q => h q a b) i p) / 2 := by
  have hp := H.positive.self_of_nhds.1
  have hv : boundarySpatialVolume h p ≠ 0 := (Real.sqrt_pos.mpr hp.det_pos).ne'
  have hs := (boundarySpatialVolume_smoothAt H.spatial hp).differentiableAt two_ne_zero
  unfold d4
  rw [fderiv.log hs hv, _root_.smul_apply, smul_eq_mul, ← d4, d4_boundarySpatialVolume H i,
    inv_mul_cancel_left₀ hv]
  rfl

private theorem sliceConnection_spatial_comm {h : Four → Mat3}
    {p : Four} (hs : ∀ᶠ q in 𝓝 p, (h q).IsSymm) (a i j : Axis) :
    sliceConnection h p a i j = sliceConnection h p a j i := by
  unfold sliceConnection
  congr 2
  funext k
  unfold sliceConnectionLower
  have hd : (fun q => h q i j) =ᶠ[𝓝 p] fun q => h q j i :=
    hs.mono fun q hq => hq.apply j i
  have he : d4 (fun q => h q i j) k.succ p = d4 (fun q => h q j i) k.succ p :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k.succ)) hd.fderiv_eq
  rw [add_comm (d4 _ i.succ p), he]

private theorem diag_contract_right {h : Mat3} (hp : h.PosDef) (u : Axis → Axis → ℝ) :
    (∑ i : Axis, ∑ j : Axis, h⁻¹ i j * ∑ k : Axis, h i k * u j k) =
      ∑ i : Axis, u i i := by
  have hs := (isHermitian_iff_isSymm.mp hp.1).inv
  rw [Finset.sum_comm]
  simp_rw [show ∀ i j, h⁻¹ j i = h⁻¹ i j from fun i j => hs.apply i j]
  exact inverse_contract_lower hp u

theorem RegularADM.sliceConnection_trace_logVolume
    {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {p : Four}
    (H : RegularADM h N V p) (i : Axis) :
    (∑ k, sliceConnection h p k i k) =
      d4 (fun q => Real.log (boundarySpatialVolume h q)) i.succ p := by
  have hp := H.positive.self_of_nhds.1
  have hh := isHermitian_iff_isSymm.mp hp.1
  rw [d4_boundaryLogVolume H]
  simp only [dot3, Matrix.of_apply, slice_metric_derivative H i, mul_add,
    Finset.sum_add_distrib]
  simp only [mul_comm (sliceConnection h p _ i _), show ∀ a b, h p a b = h p b a
    from fun a b => hh.apply b a]
  -- Each summand comes from one of the two covariant indices of the metric.
  rw [inverse_contract_lower hp, diag_contract_right hp]
  ring

theorem RegularADM.shiftVariationDivergence_logVolume
    {h : Four → Mat3} {N : Function4} {V δV : Axis → Function4} {p : Four}
    (H : RegularADM h N V p) :
    shiftVariationDivergence h δV p =
      ∑ i, (d4 (δV i) i.succ p +
        δV i p * d4 (fun q => Real.log (boundarySpatialVolume h q)) i.succ p) := by
  simp only [shiftVariationDivergence, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sliceConnection_spatial_comm (H.positive.mono fun _ hq =>
    isHermitian_iff_isSymm.mp hq.1.1) _ _ k, mul_comm (sliceConnection h p _ _ _)]
  rw [← Finset.mul_sum, H.sliceConnection_trace_logVolume]

theorem RegularADM.lapseCurvature_trace_logVolume
    {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {p : Four}
    (H : RegularADM h N V p) :
    dot3 (h p)⁻¹ (Matrix.of (lapseCurvature h V p)) =
      normalD V (fun q => Real.log (boundarySpatialVolume h q)) p -
        ∑ i, d4 (V i) i.succ p := by
  have hp := H.positive.self_of_nhds.1
  have htrace :
      dot3 (h p)⁻¹ (Matrix.of (lapseCurvature h V p)) =
        (∑ i, ∑ j, (h p)⁻¹ i j * (normalD V (fun q => h q i j) p -
          shiftLower h V p j i - shiftLower h V p i j)) / 2 := by
    simp only [dot3, Matrix.of_apply, lapseCurvature, Finset.sum_div, mul_div_assoc]
  rw [htrace]
  simp only [mul_sub, Finset.sum_sub_distrib, shiftLower, inverse_contract_lower hp,
    diag_contract_right hp]
  simp only [normalD, d4_boundaryLogVolume H, dot3, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- The ADM mean curvature with the sign of `secondForm`. -/
def boundaryMeanCurvature (h : Four → Mat3) (N : Function4) (V : Axis → Function4)
    (p : Four) : ℝ :=
  dot3 (h p)⁻¹ (Matrix.of (secondForm h N V p))

theorem boundaryMeanCurvature_eq (h : Four → Mat3) (N : Function4)
    (V : Axis → Function4) (p : Four) :
    boundaryMeanCurvature h N V p =
      dot3 (h p)⁻¹ (Matrix.of (lapseCurvature h V p)) / N p := by
  simp only [boundaryMeanCurvature, dot3, Matrix.of_apply, secondForm,
    Finset.sum_div, mul_div_assoc]

theorem hasDerivAt_boundaryLapseCurvatureTrace
    {h : ℝ → Four → Mat3} {N : ℝ → Function4} {V : ℝ → Axis → Function4}
    {δh : Four → Mat3} {δV : Axis → Function4} {p : Four}
    (H : ∀ᶠ s in 𝓝 (0 : ℝ), RegularADM (h s) (N s) (V s) p)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun z : ℝ × Four => h z.1 z.2 i j) (0, p))
    (hV : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × Four => V z.1 i z.2) (0, p))
    (hδh : ∀ᶠ q in 𝓝 p, MatVariation (fun s => h s q) (δh q))
    (hδV : ∀ i, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => V s i q) (δV i q) 0) :
    HasDerivAt (fun s => dot3 (h s p)⁻¹ (Matrix.of (lapseCurvature (h s) (V s) p)))
      (normalD (V 0) (fun q => dot3 (h 0 q)⁻¹ (δh q) / 2) p -
        shiftVariationDivergence (h 0) δV p) 0 := by
  let w : ℝ × Four → ℝ := fun z => Real.log (boundarySpatialVolume (h z.1) z.2)
  have H₀ := H.self_of_nhds
  have hp := H₀.positive.self_of_nhds.1
  have hw : ContDiffAt ℝ 2 w (0, p) :=
    (boundarySpatialVolume_smoothAt (h := fun z : ℝ × Four => h z.1 z.2) hs hp).log
      (Real.sqrt_pos.mpr hp.det_pos).ne'
  have hδw : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => w (s, q)) (dot3 (h 0 q)⁻¹ (δh q) / 2) 0 := by
    filter_upwards [hδh, H₀.positive] with q hq hpos
    have hv := (hq.volume (isHermitian_iff_isSymm.mp hpos.1.1) hpos.1.det_pos).log
      (Real.sqrt_pos.mpr hpos.1.det_pos).ne'
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hpos.1.det_pos).ne'] at hv
    exact hv
  have hcoord (i : Index) := hasDerivAt_d4_of_family hw hδw i
  have hshift (i : Axis) := hasDerivAt_d4_of_family (hV i) (hδV i) i.succ
  have hprod (i : Axis) := (hδV i).self_of_nhds.mul (hcoord i.succ)
  have hmain := ((hcoord 0).sub (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hprod i)).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hshift i)
  have hr (s : ℝ) :
      normalD (V s) (fun q => w (s, q)) p - ∑ i, d4 (V s i) i.succ p =
        d4 (fun q => w (s, q)) 0 p -
          (∑ i, V s i p * d4 (fun q => w (s, q)) i.succ p) -
          ∑ i, d4 (V s i) i.succ p := rfl
  have hg : (fun s => dot3 (h s p)⁻¹ (Matrix.of (lapseCurvature (h s) (V s) p))) =ᶠ[𝓝 0]
      (fun s => d4 (fun q => w (s, q)) 0 p -
        (∑ i, V s i p * d4 (fun q => w (s, q)) i.succ p) -
        ∑ i, d4 (V s i) i.succ p) := by
    filter_upwards [H] with s hS
    exact hS.lapseCurvature_trace_logVolume.trans (hr s)
  refine (hmain.congr_of_eventuallyEq hg).congr_deriv ?_
  simp only [w, H₀.shiftVariationDivergence_logVolume, normalD, Finset.sum_add_distrib]
  ring

private theorem normalD_half {f : Function4} {V : Axis → Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) :
    normalD V (fun q => f q / 2) p = normalD V f p / 2 := by
  simp only [div_eq_mul_inv]
  rw [normalD_mul hf (differentiableAt_const (2 : ℝ)⁻¹)]
  have hc : normalD V (fun _ => (2 : ℝ)⁻¹) p = 0 := by simp [normalD, d4]
  rw [hc, mul_zero, add_zero]

theorem hasDerivAt_boundaryMeanCurvature
    {h : ℝ → Four → Mat3} {N : ℝ → Function4} {V : ℝ → Axis → Function4}
    {δh : Four → Mat3} {δV : Axis → Function4} {δN : Function4} {p : Four}
    (H : ∀ᶠ s in 𝓝 (0 : ℝ), RegularADM (h s) (N s) (V s) p)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun z : ℝ × Four => h z.1 z.2 i j) (0, p))
    (hV : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × Four => V z.1 i z.2) (0, p))
    (hδh : ∀ᶠ q in 𝓝 p, MatVariation (fun s => h s q) (δh q))
    (hδV : ∀ i, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => V s i q) (δV i q) 0)
    (hδN : HasDerivAt (fun s => N s p) (δN p) 0)
    (hδh' : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p) :
    HasDerivAt (fun s => boundaryMeanCurvature (h s) (N s) (V s) p)
      ((normalD (V 0) (fun q => dot3 (h 0 q)⁻¹ (δh q)) p / 2 -
          shiftVariationDivergence (h 0) δV p -
          δN p * boundaryMeanCurvature (h 0) (N 0) (V 0) p) / N 0 p) 0 := by
  have H₀ := H.self_of_nhds
  have hn := H₀.positive.self_of_nhds.2.ne'
  have hdot : DifferentiableAt ℝ (fun q => dot3 (h 0 q)⁻¹ (δh q)) p := by
    have hB := contDiffAt_mat3_iff.mp H₀.spatial_inv
    unfold dot3
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((hB i j).differentiableAt two_ne_zero).mul (hδh' i j)
  have hd := (hasDerivAt_boundaryLapseCurvatureTrace H hs hV hδh hδV).div hδN hn
  rw [normalD_half hdot] at hd
  simp only [boundaryMeanCurvature_eq]
  convert hd using 1
  field_simp [hn]

end QG.Scalar.Geometry.ADM

import QG.Scalar.Fields.Peierls.WaitActionFirstVariation
import QG.Scalar.Fields.Peierls.WaitEinsteinPalatini

/-! The local Einstein–scalar reciprocity identity at a solution. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation

def einsteinScalarEulerSource (c : Constants) (g : Metric4) (φ : Function4) : Source :=
  (fun p => (fieldEq c g φ p).1, fun p => (fieldEq c g φ p).2)

/-- First variation of the covariant action as the weighted Euler pairing
plus the divergence of its first-order boundary flux. -/
theorem hasDerivAt_einsteinScalarActionDensity_firstVariation {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (hus : ContDiffOn ℝ ∞ u.2 S)
    {p : Four} (hp : p ∈ S) (hms : (u.1 p).IsSymm) :
    HasDerivAt (fun t : ℝ => einsteinScalarActionDensity c
        (affineMetric g u.1 t) (affineScalar φ u.2 t) p)
      (reciprocityPairDensity g (einsteinScalarEulerSource c g φ) u p +
        ∑ a, d4 (einsteinScalarBoundaryFlux c g φ u a) a p) 0 := by
  have hg₂ (i j : Index) := ((hg i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hu₂ (i j : Index) := ((hu i j).contDiffAt (hS.mem_nhds hp)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hΦ := (hφ.contDiffAt (hS.mem_nhds hp)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hψ := (hus.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hn : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hp
  have he : ∀ᶠ q in 𝓝 p, (g q).IsSymm := hn.mono fun q hq => hgs q hq
  rw [einsteinScalarBoundaryFlux_divergence hS hg hu hd hp he hΦ hψ]
  convert hasDerivAt_einsteinScalarActionDensity_affine hg₂ hu₂
    (hΦ.differentiableAt two_ne_zero) hψ (hgs p hp) hms (hd p hp) using 1
  simp only [reciprocityPairDensity, einsteinScalarEulerSource, ScalarModel.fieldEq]
  ring

private theorem hasDerivAt_weightedEuler_at_solution {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hu : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hφ : ContDiffAt ℝ 2 φ p) (hus : ContDiffAt ℝ 2 u.2 p)
    (hgs : (g p).IsSymm) (husym : (u.1 p).IsSymm)
    (hd : (g p).det < 0) (hsol : fieldEq c g φ p = 0) :
    HasDerivAt (fun t : ℝ =>
      let gₜ := affineMetric g u.1 t
      let φₜ := affineScalar φ u.2 t
      reciprocityPairDensity gₜ (einsteinScalarEulerSource c gₜ φₜ) v p)
      (reciprocityPairDensity g (covariantEulerVariation c g φ u) v p) 0 := by
  let F (t : ℝ) := fieldEq c (affineMetric g u.1 t) (affineScalar φ u.2 t) p
  have hFd : DifferentiableAt ℝ F 0 := (hasDerivAt_fieldEq_at_solution hg hu hφ hus
    (isUnit_iff_ne_zero.mpr hd.ne) hgs hsol).differentiableAt
  have hE : HasDerivAt F ((covariantEulerVariation c g φ u).1 p, (covariantEulerVariation c g φ u).2 p) 0 :=
    hFd.hasDerivAt
  have hZ : F 0 = 0 := by simpa only [F, affineMetric_zero, affineScalar_zero] using hsol
  let E := covariantEulerVariation c g φ u
  have hM (i j : Index) : HasDerivAt (fun t => (F t).1 i j) (E.1 p i j) 0 := by
    let L : Tensor →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt 0 hE.fst
  have hc : HasDerivAt (fun t => contract (F t).1 (v.1 p)) (contract (E.1 p) (v.1 p)) 0 := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hM i j).mul_const (v.1 p i j)
  have hE₂ : HasDerivAt (fun t => (F t).2) (E.2 p) 0 := hE.snd
  have hs := hE₂.mul_const (v.2 p)
  have h := (hc.add hs).mul (massElement_ray (g p) (u.1 p) husym hd)
  change HasDerivAt (fun t => (contract (F t).1 (v.1 p) + (F t).2 * v.2 p) *
    massElement (g p + t • u.1 p)) _ 0
  simpa only [reciprocityPairDensity, E, Pi.add_def, Pi.mul_def, hZ, Prod.fst_zero, Prod.snd_zero,
    zero_mul, add_zero, zero_add, zero_smul, contract, Matrix.zero_apply, Finset.sum_const_zero]
    using h

private theorem shifted_firstVariation {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hus : ContDiffOn ℝ ∞ u.2 S) (husym : ∀ q ∈ S, (u.1 q).IsSymm)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvs : ContDiffOn ℝ ∞ v.2 S)
    {p : Four} (hp : p ∈ S) (hvsym : (v.1 p).IsSymm) :
    (fun t : ℝ => deriv (fun s : ℝ => einsteinScalarActionDensity c
      (affineMetric (affineMetric g u.1 t) v.1 s)
      (affineScalar (affineScalar φ u.2 t) v.2 s) p) 0) =ᶠ[𝓝 0]
    (fun t : ℝ =>
      let G := affineMetric g u.1 t
      let Φ := affineScalar φ u.2 t
      reciprocityPairDensity G (einsteinScalarEulerSource c G Φ) v p +
        ∑ a, d4 (einsteinScalarBoundaryFlux c G Φ v a) a p) := by
  have hdet : ContinuousAt (fun t : ℝ => (affineMetric g u.1 t p).det) 0 :=
    QG.Scalar.Geometry.ADM.det_differentiable.continuous.continuousAt.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g u.1 t p).det < 0 :=
    hdet.eventually_lt continuousAt_const (by simpa only [affineMetric_zero] using hd p hp)
  filter_upwards [hneg] with t ht
  let G := affineMetric g u.1 t
  let Φ := affineScalar φ u.2 t
  let U := S ∩ (fun q => (G q).det) ⁻¹' Iio 0
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun q => G q i j) S :=
    (hg i j).add (contDiffOn_const.mul (hu i j))
  have hdetS : ContinuousOn (fun q => (G q).det) S := by
    simp only [Matrix.det_apply']
    exact (ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun j _ => hG (σ j) j)).continuousOn
  have hU : IsOpen U := hdetS.isOpen_inter_preimage hS isOpen_Iio
  have hUgs (q : Four) (hq : q ∈ U) : (G q).IsSymm :=
    (hgs q hq.1).add ((husym q hq.1).smul t)
  have hΦ : ContDiffOn ℝ ∞ Φ U := (hφ.add (contDiffOn_const.mul hus)).mono inter_subset_left
  exact (hasDerivAt_einsteinScalarActionDensity_firstVariation hU
    (fun i j => (hG i j).mono inter_subset_left) hUgs (fun q hq => hq.2) hΦ
    (fun i j => (hv i j).mono inter_subset_left) (hvs.mono inter_subset_left) ⟨hp, ht⟩ hvsym).deriv

/-- The local Green identity for the exact Einstein–scalar Euler variation. -/
theorem einsteinScalar_euler_lagrange_at_solution {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (hus : ContDiffOn ℝ ∞ u.2 S)
    (husym : ∀ q ∈ S, (u.1 q).IsSymm)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvs : ContDiffOn ℝ ∞ v.2 S)
    (hvsym : ∀ q ∈ S, (v.1 q).IsSymm)
    {p : Four} (hp : p ∈ S) (hsol : fieldEq c g φ p = 0) :
    reciprocityPairDensity g (covariantEulerVariation c g φ v) u p -
      reciprocityPairDensity g (covariantEulerVariation c g φ u) v p =
      ∑ a, d4 (einsteinScalarLagrangeCurrent c g φ u v a) a p := by
  let F (a : ℝ × ℝ) := einsteinScalarActionDensity c
    (affineMetric (affineMetric g u.1 a.1) v.1 a.2)
    (affineScalar (affineScalar φ u.2 a.1) v.2 a.2) p
  have hF : ContDiffAt ℝ 2 F (0,0) :=
    (twoParameter_einsteinScalarActionDensity_smooth hS hg hφ hu hus hv hvs hp (hd p hp)).of_le (by simp)
  have ho (s t : ℝ) :
      F (s,t) = einsteinScalarActionDensity c (affineMetric (affineMetric g v.1 t) u.1 s)
        (affineScalar (affineScalar φ v.2 t) u.2 s) p := by
    have he : affineMetric (affineMetric g u.1 s) v.1 t = affineMetric (affineMetric g v.1 t) u.1 s := by
      ext q i j
      change g q i j + s * u.1 q i j + t * v.1 q i j = g q i j + t * v.1 q i j + s * u.1 q i j
      ring
    have hφe : affineScalar (affineScalar φ u.2 s) v.2 t = affineScalar (affineScalar φ v.2 t) u.2 s := by
      funext q
      change φ q + s * u.2 q + t * v.2 q = φ q + t * v.2 q + s * u.2 q
      ring
    exact congrArg₂ (fun G Φ => einsteinScalarActionDensity c G Φ p) he hφe
  have hV (w : Source) (hw : ∀ i j, ContDiffOn ℝ ∞ (fun q => w.1 q i j) S)
      (hws : ContDiffOn ℝ ∞ w.2 S) (hwm : ∀ q ∈ S, (w.1 q).IsSymm) (z : Source) :
      HasDerivAt (fun t : ℝ =>
        let G := affineMetric g w.1 t
        let Φ := affineScalar φ w.2 t
        reciprocityPairDensity G (einsteinScalarEulerSource c G Φ) z p)
        (reciprocityPairDensity g (covariantEulerVariation c g φ w) z p) 0 := by
    have h₂ {f : Function4} (hf : ContDiffOn ℝ ∞ f S) : ContDiffAt ℝ 2 f p :=
      (hf.contDiffAt (hS.mem_nhds hp)).of_le (by simp)
    exact hasDerivAt_weightedEuler_at_solution (fun i j => h₂ (hg i j)) (fun i j => h₂ (hw i j))
      (h₂ hφ) (h₂ hws) (hgs p hp) (hwm p hp) (hd p hp) hsol
  have hxy := (hV v hv hvs hvsym u).add (hasDerivAt_einsteinScalarBoundaryDivergence
    (c := c) hS hg hd hφ hv hvs hu hus hp)
  have hyx := (hV u hu hus husym v).add (hasDerivAt_einsteinScalarBoundaryDivergence
    (c := c) hS hg hd hφ hu hus hv hvs hp)
  have hfirst := (hxy.congr_of_eventuallyEq
    (shifted_firstVariation (c := c) hS hg hgs hd hφ hv hvs hvsym hu hus hp (husym p hp))).deriv
  have hsecond := (hyx.congr_of_eventuallyEq
    (shifted_firstVariation (c := c) hS hg hgs hd hφ hu hus husym hv hvs hp (hvsym p hp))).deriv
  have heq := deriv_swap_coordinates hF
  have hrewrite : (fun t => deriv (fun s => F (s,t)) 0) =
      (fun t : ℝ => deriv (fun s : ℝ => einsteinScalarActionDensity c
        (affineMetric (affineMetric g v.1 t) u.1 s)
        (affineScalar (affineScalar φ v.2 t) u.2 s) p) 0) := by
    funext t
    exact congrArg (fun A : ℝ → ℝ => deriv A 0) (funext fun s => ho s t)
  rw [hrewrite] at heq
  change _ = deriv (fun t : ℝ => deriv (fun s : ℝ => einsteinScalarActionDensity c
    (affineMetric (affineMetric g u.1 t) v.1 s)
    (affineScalar (affineScalar φ u.2 t) v.2 s) p) 0) 0 at heq
  rw [hfirst, hsecond] at heq
  rw [einsteinScalarLagrangeCurrent_divergence_eq hS hg hd hφ hu hus hv hvs hp,
    (hasDerivAt_einsteinScalarBoundaryDivergence (c := c) hS hg hd hφ hu hus hv hvs hp).deriv,
    (hasDerivAt_einsteinScalarBoundaryDivergence (c := c) hS hg hd hφ hv hvs hu hus hp).deriv]
  linarith

end QG.Scalar.Fields

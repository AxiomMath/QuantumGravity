import QG.Scalar.Fields.Peierls.WaitBoundaryCrossedShift
import QG.Scalar.Fields.Peierls.WaitBoundaryPairParameter

/-! The time Lagrange current in the geometric Legendre variables. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry (MatVariation)
open QG.Geometry.Hamiltonian (Direction pairing)

set_option maxHeartbeats 1000000

private abbrev Plane := ℝ × ℝ
private abbrev Parameter := Plane × Four

/-- The geometric canonical direction of an affine spacetime variation. -/
def boundaryLegendreDirection (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (p : Four) : Direction where
  metric := boundarySpatialVariation u.1 p
  momentum := Matrix.of fun i j => deriv (fun s =>
    boundaryGeometricMomentum c (affineMetric g u.1 s) p i j) 0
  phi := u.2 p
  pi := deriv (fun s => scalarPi (affineMetric g u.1 s, affineScalar φ u.2 s) p) 0

/-- The spatial vector density in the crossed variation of the shift term. -/
def boundaryCrossedShift (c : Constants) (g : Metric4) (u v : Source)
    (i : Axis) (p : Four) : ℝ :=
  ((deriv (fun s => boundaryGeometricWeight (affineMetric g v.1 s) p) 0) *
      (deriv (fun s => shiftOf (affineMetric g u.1 s p) i) 0) -
    (deriv (fun s => boundaryGeometricWeight (affineMetric g u.1 s) p) 0) *
      (deriv (fun s => shiftOf (affineMetric g v.1 s p) i) 0)) / c.gamma

private theorem boundaryMetricPlane_X (g u v : Metric4) (s : ℝ) :
    boundaryMetricPlane g u v (s,0) = affineMetric g u s := affineMetric_zero ..

private theorem boundaryMetricPlane_Y (g u v : Metric4) (s : ℝ) :
    boundaryMetricPlane g u v (0,s) = affineMetric g v s := by
  unfold boundaryMetricPlane
  rw [affineMetric_zero]

private theorem boundaryScalarPlane_X (g u v : Function4) (s : ℝ) :
    boundaryScalarPlane g u v (s,0) = affineScalar g u s := affineScalar_zero ..

private theorem boundaryScalarPlane_Y (g u v : Function4) (s : ℝ) :
    boundaryScalarPlane g u v (0,s) = affineScalar g v s := by
  unfold boundaryScalarPlane
  rw [affineScalar_zero]

private theorem plane_axes_differentiable {O : Set Parameter} (hO : IsOpen O)
    {F : Parameter → ℝ} (hF : ContDiffOn ℝ ∞ F O)
    {p : Four} (hp : ((0,0),p) ∈ O) :
    DifferentiableAt ℝ (fun s => F ((s,0),p)) 0 ∧
      DifferentiableAt ℝ (fun s => F ((0,s),p)) 0 := by
  have h := hF.contDiffAt (hO.mem_nhds hp)
  exact ⟨(h.comp 0 ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
    (by simp), (h.comp 0 ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffAt).differentiableAt
    (by simp)⟩

/-- Pointwise flux is the negative canonical skew pairing plus a spatial
divergence. The sign corresponds to the order of the two variations in
the covariant current. -/
theorem einsteinScalarLagrangeCurrent_time_legendre_patch {c : Constants}
    {g : Metric4} {φ : Function4} {u v : Source} {p : Four} {O : Set Parameter}
    (hO : IsOpen O) (hp : ((0,0),p) ∈ O)
    (hu : ContDiffAt ℝ 1 u.1 p) (hv : ContDiffAt ℝ 1 v.1 p)
    (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm) (hvs : ∀ᶠ q in 𝓝 p, (v.1 q).IsSymm)
    (hReg : ∀ z ∈ O, let G := boundaryMetricPlane g u.1 v.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : Parameter => spatialBlock (boundaryMetricPlane g u.1 v.1 z.1 z.2) i j) O)
    (hN : ContDiffOn ℝ ∞
      (fun z : Parameter => blockLapse (boundaryMetricPlane g u.1 v.1 z.1 z.2)) O)
    (hV : ∀ i, ContDiffOn ℝ ∞
      (fun z : Parameter => shiftOf (boundaryMetricPlane g u.1 v.1 z.1 z.2) i) O)
    (hScalar : ContDiffOn ℝ ∞
      (fun z : Parameter => boundaryScalarPlane φ u.2 v.2 z.1 z.2) O) :
    einsteinScalarLagrangeCurrent c g φ u v 0 p =
      -(pairing (boundaryLegendreDirection c g φ u p) (boundaryLegendreDirection c g φ v p) +
        sliceDensityDivergence (boundaryCrossedShift c g u v) p) := by
  let G := boundaryMetricPlane g u.1 v.1
  let Ψ := boundaryScalarPlane φ u.2 v.2
  let P (z : Parameter) := boundaryGeometricMomentum c (G z.1) z.2
  let scalarP (z : Parameter) := scalarPi (G z.1, Ψ z.1) z.2
  let T (z : Parameter) := boundaryGeometricTrace (G z.1) z.2
  let R (z : Parameter) := boundaryGeometricWeight (G z.1) z.2
  let V (i : Axis) (z : Parameter) := shiftOf (G z.1 z.2) i
  let X := boundaryLegendreDirection c g φ u p
  let Y := boundaryLegendreDirection c g φ v p
  have hPatches (z : Parameter) (hz : z ∈ O) :
      (spatialBlock (G z.1 z.2)).PosDef ∧ 0 < blockLapse (G z.1 z.2) ∧
        assemble (spatialBlock (G z.1 z.2)) (blockLapse (G z.1 z.2)) (V · z) = G z.1 z.2 := by
    have h := hReg z hz
    exact ⟨h.2.1, Real.sqrt_pos.2 h.2.2,
      reconstruct_of_blocks h.1 (isUnit_iff_ne_zero.mpr h.2.1.det_pos.ne') h.2.2.le⟩
  let H (a : Plane) (q : Four) := spatialBlock (G a q)
  let N (a : Plane) (q : Four) := blockLapse (G a q)
  let W (a : Plane) (i : Axis) (q : Four) := V i (a,q)
  have hPositive (z : Parameter) (hz : z ∈ O) :
      0 < (H z.1 z.2).det ∧ 0 < N z.1 z.2 :=
    ⟨(hPatches z hz).1.det_pos, (hPatches z hz).2.1⟩
  have hJets := boundaryJets_contDiffOn (h := H) (N := N) (V := W)
    c hO hH hN hV hPositive
  have hT : ContDiffOn ℝ ∞ T O := hJets.1
  have hR : ContDiffOn ℝ ∞ R O := hJets.2.1
  have hP (i j : Axis) : ContDiffOn ℝ ∞ (fun z => P z i j) O := hJets.2.2 i j
  have hScalarReg (z : Parameter) (hz : z ∈ O) :
      G z.1 z.2 = assemble (H z.1 z.2) (N z.1 z.2) (fun i => W z.1 i z.2) ∧
      (H z.1 z.2).PosDef ∧ 0 < N z.1 z.2 :=
    ⟨(hPatches z hz).2.2.symm, (hPatches z hz).1, (hPatches z hz).2.1⟩
  have hScalarP : ContDiffOn ℝ ∞ scalarP O :=
    boundaryScalarPi_contDiffOn (h := H) (N := N) (V := W) (g := G) (φ := Ψ)
      hO hScalarReg hH hN hV hScalar
  have HP := fun i j => plane_axes_differentiable hO (hP i j) hp
  have HScalarP := plane_axes_differentiable hO hScalarP hp
  have hPX : MatVariation (fun s => P ((s,0),p)) X.momentum := by
    intro i j
    simpa only [P, X, boundaryLegendreDirection, Matrix.of_apply, G, boundaryMetricPlane_X] using
      (HP i j).1.hasDerivAt
  have hPY : MatVariation (fun s => P ((0,s),p)) Y.momentum := by
    intro i j
    simpa only [P, Y, boundaryLegendreDirection, Matrix.of_apply, G, boundaryMetricPlane_Y] using
      (HP i j).2.hasDerivAt
  have hScalarPX : HasDerivAt (fun s => scalarP ((s,0),p)) X.pi 0 := by
    simpa only [scalarP, X, boundaryLegendreDirection, G, Ψ, boundaryMetricPlane_X,
      boundaryScalarPlane_X] using HScalarP.1.hasDerivAt
  have hScalarPY : HasDerivAt (fun s => scalarP ((0,s),p)) Y.pi 0 := by
    simpa only [scalarP, Y, boundaryLegendreDirection, G, Ψ, boundaryMetricPlane_Y,
      boundaryScalarPlane_Y] using HScalarP.2.hasDerivAt
  have ht : ContDiffAt ℝ 2 (fun a : Plane => T (a,p)) (0,0) :=
    ((hT.contDiffAt (hO.mem_nhds hp)).comp (0,0) (contDiff_id.prodMk contDiff_const).contDiffAt).of_le
      (by simp)
  obtain ⟨hTX,hTY⟩ := hasDerivAt_boundaryMixedParameterRates ht
  obtain ⟨dJX,dJY,hJX,hJY,hJ⟩ := boundaryPlane_shift_crossed (R := R) (V := V) hO hR hV hp c.gamma
  have hcanon := canonicalTimeBoundary_antisym (γ := c.gamma) X Y hPX hPY
    (MatVariation.const X.metric) (MatVariation.const Y.metric) hScalarPX hScalarPY
    (hasDerivAt_const 0 X.phi) (hasDerivAt_const 0 Y.phi) hTX hTY hJX hJY
    rfl rfl rfl rfl rfl rfl rfl rfl
  have hSwap : (sliceDensityDivergence dJX p - sliceDensityDivergence dJY p) / c.gamma =
      sliceDensityDivergence (boundaryCrossedShift c g u v) p := by
    unfold boundaryCrossedShift
    simpa only [R, V, G, boundaryMetricPlane_X, boundaryMetricPlane_Y] using hJ
  rw [hSwap] at hcanon
  have hleft := boundaryMetricPlane_canonical_left (c := c) (φ := φ) hO hp hu hus hReg hH hN hV
  have hright := boundaryMetricPlane_canonical_right (c := c) (φ := φ) hO hp hv hvs hReg hH hN hV
  have hdleft := ((hasDerivAt_canonicalTimeBoundaryDensity (γ := c.gamma) hPY
    (MatVariation.const X.metric) hScalarPY (hasDerivAt_const 0 X.phi) hTX hJX).congr_of_eventuallyEq hleft)
  have hdright := ((hasDerivAt_canonicalTimeBoundaryDensity (γ := c.gamma) hPX
    (MatVariation.const Y.metric) hScalarPX (hasDerivAt_const 0 Y.phi) hTY hJY).congr_of_eventuallyEq hright)
  have hf := hcanon.congr_of_eventuallyEq (hleft.sub hright)
  have he := hf.deriv
  rw [deriv_sub hdleft.differentiableAt hdright.differentiableAt] at he
  unfold einsteinScalarLagrangeCurrent
  linarith

end QG.Scalar.Fields

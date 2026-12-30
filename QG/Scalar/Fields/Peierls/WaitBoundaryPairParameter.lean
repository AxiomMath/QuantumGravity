import QG.Scalar.Fields.Peierls.WaitBoundaryJets

/-! The canonical boundary potential along the two axes of the same affine
metric and scalar family. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM

set_option maxHeartbeats 700000

private abbrev Plane := ℝ × ℝ

/-- One affine metric plane for the two variations in the Lagrange current. -/
def boundaryMetricPlane (g u v : Metric4) (s : Plane) : Metric4 :=
  affineMetric (affineMetric g u s.1) v s.2

/-- One affine scalar plane for the same variations. -/
def boundaryScalarPlane (φ u v : Function4) (s : Plane) : Function4 :=
  affineScalar (affineScalar φ u s.1) v s.2

/-- The same geometric momentum on each parameter axis. -/
def boundaryGeometricMomentum (c : Constants) (g : Metric4) (p : Four) : Mat3 :=
  let h (q : Four) := spatialBlock (g q)
  let N (q : Four) := blockLapse (g q)
  let V (i : Axis) (q : Four) := shiftOf (g q) i
  legendreMomentum c.gamma (h p) (Matrix.of (secondForm h N V p))

/-- The mean-curvature contribution on each parameter axis. -/
def boundaryGeometricTrace (g : Metric4) (p : Four) : ℝ :=
  let h (q : Four) := spatialBlock (g q)
  let N (q : Four) := blockLapse (g q)
  let V (i : Axis) (q : Four) := shiftOf (g q) i
  boundarySpatialVolume h p * boundaryMeanCurvature h N V p

/-- Density factor multiplying the shift rate in the spatial divergence. -/
def boundaryGeometricWeight (g : Metric4) (p : Four) : ℝ :=
  boundarySpatialVolume (fun q => spatialBlock (g q)) p / blockLapse (g p)

/-- Shift variation in the second parameter of the same affine plane. -/
def boundaryShiftRateY (g u v : Metric4) (s : ℝ) (i : Axis) (p : Four) : ℝ :=
  deriv (fun t => shiftOf (boundaryMetricPlane g u v (s,t) p) i) 0

private theorem metricPlane_swap (g u v : Metric4) (s t : ℝ) :
    boundaryMetricPlane g u v (s,t) = boundaryMetricPlane g v u (t,s) := by
  funext p
  change g p + s • u p + t • v p = g p + t • v p + s • u p
  abel

private theorem scalarPlane_swap (φ u v : Function4) (s t : ℝ) :
    boundaryScalarPlane φ u v (s,t) = boundaryScalarPlane φ v u (t,s) := by
  funext p
  change φ p + s * u p + t * v p = φ p + t * v p + s * u p
  ring

/-- The covariant potential in the second direction has the canonical
expression all along the first parameter near zero. Its corner derivative
therefore sees the same smooth ADM data as the reversed expression. -/
theorem boundaryMetricPlane_canonical_right {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {p : Four} {O : Set (Plane × Four)}
    (hO : IsOpen O) (hp : ((0,0),p) ∈ O)
    (hv : ContDiffAt ℝ 1 v.1 p) (hvs : ∀ᶠ q in 𝓝 p, (v.1 q).IsSymm)
    (hReg : ∀ z ∈ O, let G := boundaryMetricPlane g u.1 v.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : Plane × Four => spatialBlock (boundaryMetricPlane g u.1 v.1 z.1 z.2) i j) O)
    (hN : ContDiffOn ℝ ∞
      (fun z : Plane × Four => blockLapse (boundaryMetricPlane g u.1 v.1 z.1 z.2)) O)
    (hV : ∀ i, ContDiffOn ℝ ∞
      (fun z : Plane × Four => shiftOf (boundaryMetricPlane g u.1 v.1 z.1 z.2) i) O) :
    let G := boundaryMetricPlane g u.1 v.1
    let Ψ := boundaryScalarPlane φ u.2 v.2
    (fun s => einsteinScalarBoundaryFlux c (affineMetric g u.1 s)
      (affineScalar φ u.2 s) v 0 p) =ᶠ[𝓝 0]
      fun s => canonicalTimeBoundaryDensity c.gamma (boundaryGeometricMomentum c (G (s,0)) p)
        (boundarySpatialVariation v.1 p) (scalarPi (G (s,0), Ψ (s,0)) p) (v.2 p)
        (deriv (fun t => boundaryGeometricTrace (G (s,t)) p) 0)
        (fun i q => boundaryGeometricWeight (G (s,0)) q * boundaryShiftRateY g u.1 v.1 s i q) p := by
  dsimp only
  have hc : Continuous (fun s : ℝ => ((s, (0 : ℝ)), p)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, ((s,0),p) ∈ O :=
    hc.continuousAt.tendsto.eventually (hO.mem_nhds hp)
  filter_upwards [hNear] with s hs
  let put (z : ℝ × Four) : Plane × Four := ((s,z.1),z.2)
  have hput : ContDiff ℝ ∞ put := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  let U := put ⁻¹' O
  have hU : IsOpen U := hO.preimage hput.continuous
  have hpU : (0,p) ∈ U := hs
  have hmap : MapsTo put U O := fun _ hz => hz
  have hReg' : ∀ z ∈ U, let G := affineMetric (affineMetric g u.1 s) v.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G :=
    fun z hz => hReg (put z) hz
  have restrict (F : Plane × Four → ℝ) (hF : ContDiffOn ℝ ∞ F O) :
      ContDiffOn ℝ ∞ (F ∘ put) U := hF.comp hput.contDiffOn hmap
  have hH' (i j : Axis) : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      spatialBlock (affineMetric (affineMetric g u.1 s) v.1 z.1 z.2) i j) U :=
    restrict _ (hH i j)
  have hN' : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      blockLapse (affineMetric (affineMetric g u.1 s) v.1 z.1 z.2)) U :=
    restrict _ hN
  have hV' (i : Axis) : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      shiftOf (affineMetric (affineMetric g u.1 s) v.1 z.1 z.2) i) U :=
    restrict _ (hV i)
  have hcanon := einsteinScalarBoundaryFlux_affineTime_canonical
    (c := c) (g := affineMetric g u.1 s) (φ := affineScalar φ u.2 s) (u := v)
    hU hpU hv hvs hReg' hH' hN' hV'
  have hg0 : boundaryMetricPlane g u.1 v.1 (s,0) = affineMetric g u.1 s := affineMetric_zero ..
  have hφ0 : boundaryScalarPlane φ u.2 v.2 (s,0) = affineScalar φ u.2 s := affineScalar_zero ..
  rw [hφ0, hg0]
  dsimp only [boundaryGeometricMomentum, boundaryGeometricWeight, boundaryGeometricTrace,
    boundaryShiftRateY, timeBoundaryShiftDensity]
  dsimp only at hcanon
  have hg (q : Four) : affineMetric (affineMetric g u.1 s) v.1 0 q = affineMetric g u.1 s q :=
    congrFun (affineMetric_zero ..) q
  simp only [hg] at hcanon
  exact hcanon

/-- The canonical expression in the first direction along the second
parameter, using precisely the same metric and scalar planes. -/
theorem boundaryMetricPlane_canonical_left {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {p : Four} {O : Set (Plane × Four)}
    (hO : IsOpen O) (hp : ((0,0),p) ∈ O)
    (hu : ContDiffAt ℝ 1 u.1 p) (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm)
    (hReg : ∀ z ∈ O, let G := boundaryMetricPlane g u.1 v.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : Plane × Four => spatialBlock (boundaryMetricPlane g u.1 v.1 z.1 z.2) i j) O)
    (hN : ContDiffOn ℝ ∞
      (fun z : Plane × Four => blockLapse (boundaryMetricPlane g u.1 v.1 z.1 z.2)) O)
    (hV : ∀ i, ContDiffOn ℝ ∞
      (fun z : Plane × Four => shiftOf (boundaryMetricPlane g u.1 v.1 z.1 z.2) i) O) :
    let G := boundaryMetricPlane g u.1 v.1
    let Ψ := boundaryScalarPlane φ u.2 v.2
    (fun t => einsteinScalarBoundaryFlux c (affineMetric g v.1 t)
      (affineScalar φ v.2 t) u 0 p) =ᶠ[𝓝 0]
      fun t => canonicalTimeBoundaryDensity c.gamma (boundaryGeometricMomentum c (G (0,t)) p)
        (boundarySpatialVariation u.1 p) (scalarPi (G (0,t), Ψ (0,t)) p) (u.2 p)
        (deriv (fun s => boundaryGeometricTrace (G (s,t)) p) 0)
        (fun i q => boundaryGeometricWeight (G (0,t)) q *
          deriv (fun s => shiftOf (G (s,t) q) i) 0) p := by
  dsimp only
  let swap (z : Plane × Four) : Plane × Four := ((z.1.2,z.1.1),z.2)
  let U := swap ⁻¹' O
  have hswap : ContDiff ℝ ∞ swap :=
    ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd
  have hU : IsOpen U := hO.preimage hswap.continuous
  have hpU : ((0,0),p) ∈ U := hp
  have hmaps : MapsTo swap U O := fun _ hz => hz
  have hReg' (z : Plane × Four) (hz : z ∈ U) :
      let G := boundaryMetricPlane g v.1 u.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G := by
    change _ ∧ _ ∧ 0 < blockLapseSq (boundaryMetricPlane g v.1 u.1 (z.1.1,z.1.2) z.2)
    exact (metricPlane_swap g u.1 v.1 z.1.2 z.1.1) ▸ hReg (swap z) hz
  have hH' (i j : Axis) : ContDiffOn ℝ ∞
      (fun z : Plane × Four => spatialBlock (boundaryMetricPlane g v.1 u.1 z.1 z.2) i j) U := by
    apply ((hH i j).comp hswap.contDiffOn hmaps).congr
    intro z _
    exact congrArg (fun G : Metric4 => spatialBlock (G z.2) i j) (metricPlane_swap g v.1 u.1 z.1.1 z.1.2)
  have hN' : ContDiffOn ℝ ∞ (fun z : Plane × Four =>
      blockLapse (boundaryMetricPlane g v.1 u.1 z.1 z.2)) U := by
    apply (hN.comp hswap.contDiffOn hmaps).congr
    intro z _
    exact congrArg (fun G : Metric4 => blockLapse (G z.2)) (metricPlane_swap g v.1 u.1 z.1.1 z.1.2)
  have hV' (i : Axis) : ContDiffOn ℝ ∞ (fun z : Plane × Four =>
      shiftOf (boundaryMetricPlane g v.1 u.1 z.1 z.2) i) U := by
    apply ((hV i).comp hswap.contDiffOn hmaps).congr
    intro z _
    exact congrArg (fun G : Metric4 => shiftOf (G z.2) i) (metricPlane_swap g v.1 u.1 z.1.1 z.1.2)
  have h := boundaryMetricPlane_canonical_right (c := c) (g := g) (φ := φ) (u := v) (v := u)
    hU hpU hu hus hReg' hH' hN' hV'
  have hm (s t : ℝ) := metricPlane_swap g v.1 u.1 s t
  have hs (s t : ℝ) := scalarPlane_swap φ v.2 u.2 s t
  simpa only [boundaryShiftRateY, hm, hs] using h

end QG.Scalar.Fields

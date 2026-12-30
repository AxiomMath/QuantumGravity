import QG.Scalar.Fields.Peierls.WaitBoundaryADM
import QG.Scalar.Fields.Slices.ADMTimeBoundaryCanonical
import QG.Scalar.Fields.Slices.ADMTimeBoundaryMixed
import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Geometry.Spacetime.HarmonicADM

/-! Comparison of the covariant and canonical time potentials. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry (MatVariation)
open private einsteinScalarBoundaryFlux_background_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity

private theorem admSignature {h : Four → Mat3} {N : Function4} {V : Axis → Function4}
    {p : Four} (H : RegularADM h N V p) :
    (admMetric h N V p).IsSymm ∧ (spatialBlock (admMetric h N V p)).PosDef ∧
      (admMetric h N V p).det < 0 := by
  have hh := H.positive.self_of_nhds.1
  have hn := H.positive.self_of_nhds.2
  refine ⟨H.symmetry.self_of_nhds, ?_, ?_⟩
  · have he : spatialBlock (admMetric h N V p) = h p := by
      ext i j
      rfl
    exact he.symm ▸ hh
  · rw [admMetric, det_assemble _ _ _ (Matrix.isHermitian_iff_isSymm.mp hh.1)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hn)) hh.det_pos

/-- A covariant time potential whose background is in ADM form equals the
canonical time potential with the geometric scalar momentum. -/
theorem einsteinScalarBoundaryFlux_eq_admTimePotential {c : Constants}
    {g : Metric4} {φ : Function4} {u : Source} {h δh : Four → Mat3}
    {N δN : Function4} {V δV : Axis → Function4} {p : Four}
    (H : RegularADM h N V p) (hg : g =ᶠ[𝓝 p] admMetric h N V)
    (hu : ContDiffAt ℝ 1 u.1 p) (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm)
    (hδN : DifferentiableAt ℝ δN p) (hδV : ∀ i, DifferentiableAt ℝ (δV i) p)
    (hδh : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p)
    (hframe : frameMetric u.1 (admFrame V) =ᶠ[𝓝 p] admFrameVariation h N δN δV δh) :
    einsteinScalarBoundaryFlux c g φ u 0 p =
      admTimePotential c.gamma h N V δh δN δV (scalarPi (g,φ) p) (u.2 p) p := by
  have hsig := admSignature H
  have hsig' : (g p).IsSymm ∧ (spatialBlock (g p)).PosDef ∧ (g p).det < 0 :=
    hg.self_of_nhds.symm ▸ hsig
  rw [einsteinScalarBoundaryFlux_time_split c φ u hsig'.1 hsig'.2.1 hsig'.2.2,
    einsteinScalarBoundaryFlux_background_germ hg EventuallyEq.rfl,
    einsteinBoundaryFlux_time_ADM H hu hus hδN hδV hδh hframe]
  dsimp only [admTimePotential, boundarySpatialVolume]
  rw [H.frameBoundaryContraction hδN hδV hδh]
  ring

/-- Equality with the canonical density along a regular metric family,
including the derivative of the geometric mean-curvature boundary term. -/
theorem einsteinScalarBoundaryFlux_eq_canonicalTimeBoundaryDensity {c : Constants}
    {g : Metric4} {φ : Function4} {u : Source}
    {h : ℝ → Four → Mat3} {N : ℝ → Function4} {V : ℝ → Axis → Function4}
    {δh : Four → Mat3} {δN : Function4} {δV : Axis → Function4} {p : Four}
    (H : ∀ᶠ s in 𝓝 (0 : ℝ), RegularADM (h s) (N s) (V s) p)
    (hg : g =ᶠ[𝓝 p] admMetric (h 0) (N 0) (V 0))
    (hu : ContDiffAt ℝ 1 u.1 p) (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun z : ℝ × Four => h z.1 z.2 i j) (0, p))
    (hV : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × Four => V z.1 i z.2) (0, p))
    (hδh : ∀ᶠ q in 𝓝 p, MatVariation (fun s => h s q) (δh q))
    (hδV : ∀ i, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => V s i q) (δV i q) 0)
    (hδN : HasDerivAt (fun s => N s p) (δN p) 0)
    (hdh : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p)
    (hdn : DifferentiableAt ℝ δN p) (hdv : ∀ i, DifferentiableAt ℝ (δV i) p)
    (hframe : frameMetric u.1 (admFrame (V 0)) =ᶠ[𝓝 p] admFrameVariation (h 0) (N 0) δN δV δh) :
    let K := Matrix.of (secondForm (h 0) (N 0) (V 0) p)
    let P := legendreMomentum c.gamma (h 0 p) K
    einsteinScalarBoundaryFlux c g φ u 0 p =
      canonicalTimeBoundaryDensity c.gamma P (δh p) (scalarPi (g,φ) p) (u.2 p)
        (deriv (fun s => boundarySpatialVolume (h s) p *
          boundaryMeanCurvature (h s) (N s) (V s) p) 0)
        (timeBoundaryShiftDensity (h 0) (N 0) δV) p := by
  dsimp only
  rw [einsteinScalarBoundaryFlux_eq_admTimePotential H.self_of_nhds hg hu hus hdn hdv hdh hframe]
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  apply admTimePotential_eq_canonical H hs hV hδh hδV hδN hdh hdn hdv hγ
  exact (canonicalSecondForm_legendreMomentum _ _ _ hγ
      H.self_of_nhds.positive.self_of_nhds.1).symm

end QG.Scalar.Fields

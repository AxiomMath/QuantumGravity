import QG.Scalar.Fields.Peierls.WaitBoundaryCurrent

/-! Fixed-chart readouts of the time Lagrange current. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Geometry.ADM QG.Scalar.Fields
open QG.Geometry.Hamiltonian (Direction pairing)
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private boundaryMetricPlane_X boundaryMetricPlane_Y from QG.Scalar.Fields.Peierls.WaitBoundaryCurrent

abbrev TimePlanePoint := (ℝ × ℝ) × Four

def timePlaneMetric (g : Metric4) (u v : Source) (z : TimePlanePoint) : Tensor :=
  affineMetric (affineMetric g u.1 z.1.1) v.1 z.1.2 z.2

def timePlaneScalar (φ : Function4) (u v : Source) (z : TimePlanePoint) : ℝ :=
  affineScalar (affineScalar φ u.2 z.1.1) v.2 z.1.2 z.2

/-- A local open positive ADM patch for the two affine directions of the
covariant current. The scalar field uses the same fixed coordinates and plane. -/
structure AffineTimePlane (g : Metric4) (φ : Function4) (u v : Source) (p : Four) where
  domain : Set TimePlanePoint
  isOpen : IsOpen domain
  center : (((0,0),p) : TimePlanePoint) ∈ domain
  positive (z : TimePlanePoint) (hz : z ∈ domain) :
    (timePlaneMetric g u v z).IsSymm ∧
      (spatialBlock (timePlaneMetric g u v z)).PosDef ∧ 0 < blockLapseSq (timePlaneMetric g u v z)
  spatial (i j : Axis) :
    ContDiffOn ℝ ∞ (fun z : TimePlanePoint => spatialBlock (timePlaneMetric g u v z) i j) domain
  lapse :
    ContDiffOn ℝ ∞ (fun z : TimePlanePoint => blockLapse (timePlaneMetric g u v z)) domain
  shift (i : Axis) :
    ContDiffOn ℝ ∞ (fun z : TimePlanePoint => shiftOf (timePlaneMetric g u v z) i) domain
  scalar : ContDiffOn ℝ ∞ (timePlaneScalar φ u v) domain

/-- The spatial metric, momentum, scalar and scalar momentum rates along an
affine Einstein–scalar perturbation in the fixed coordinate chart. -/
def affineTimeDirection (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (p : Four) : Direction where
  metric := spatialBlock (u.1 p)
  momentum := Matrix.of fun i j => deriv (fun s =>
    densitized c (affineMetric g u.1 s) p i j) 0
  phi := u.2 p
  pi := deriv (fun s => scalarPi (affineMetric g u.1 s, affineScalar φ u.2 s) p) 0

/-- The geometric Legendre momentum at a positive ADM point is the
canonical momentum used by `sliceData`. -/
theorem boundaryGeometricMomentum_eq_densitized (c : Constants) {g : Metric4} {p : Four}
    (hs : (g p).IsSymm) (hsp : (spatialBlock (g p)).PosDef) (hL : 0 < blockLapseSq (g p)) :
    boundaryGeometricMomentum c g p = densitized c g p := by
  have hK : Matrix.of (secondForm (fun q => spatialBlock (g q)) (fun q => blockLapse (g q))
      (fun i q => shiftOf (g q) i) p) = Kslice g p := by
    rw [Kslice, lapseOf_eq_blockLapse hs hsp hL]
    ext i j
    simp only [Matrix.of_apply, secondForm, lapseCurvature, normalD, shiftLower,
      spatialBlock, Matrix.submatrix_apply, Finset.sum_add_distrib]
    have he (k : Axis) : g p j.succ k.succ = g p k.succ j.succ := hs.apply k.succ j.succ
    simp_rw [he]
    ring
  rw [boundaryGeometricMomentum, hK]
  simp only [legendreMomentum, densitized, QG.Geometry.dot3_trace,
    (isHermitian_iff_isSymm.mp hsp.1).inv.eq]

/-- On a positive affine ADM germ, the boundary and slice definitions read
the same canonical direction from the spacetime perturbation. -/
theorem boundaryLegendreDirection_eq_affineTimeDirection (c : Constants) {g : Metric4}
    {φ : Function4} {u : Source} {p : Four}
    (h : ∀ᶠ s : ℝ in 𝓝 0, let M := affineMetric g u.1 s p
      M.IsSymm ∧ (spatialBlock M).PosDef ∧ 0 < blockLapseSq M) :
    boundaryLegendreDirection c g φ u p = affineTimeDirection c g φ u p := by
  have he : (fun s => boundaryGeometricMomentum c (affineMetric g u.1 s) p) =ᶠ[𝓝 0]
      fun s => densitized c (affineMetric g u.1 s) p :=
    h.mono fun _ hs => boundaryGeometricMomentum_eq_densitized c hs.1 hs.2.1 hs.2.2
  change QG.Geometry.Hamiltonian.Direction.mk _ _ _ _ = QG.Geometry.Hamiltonian.Direction.mk _ _ _ _
  congr 1
  exact Matrix.ext fun i j => (he.fun_comp (fun M : Mat3 => M i j)).deriv_eq

/-- The two positive affine rays of a common patch both identify the
boundary direction with the fixed-chart slice direction. -/
theorem AffineTimePlane.boundaryLegendreDirections_eq {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four} (H : AffineTimePlane g φ u v p) (c : Constants) :
    boundaryLegendreDirection c g φ u p = affineTimeDirection c g φ u p ∧
      boundaryLegendreDirection c g φ v p = affineTimeDirection c g φ v p := by
  have hNear : ∀ᶠ z : TimePlanePoint in 𝓝 ((0,0),p), z ∈ H.domain := H.isOpen.mem_nhds H.center
  have hu : Tendsto (fun s : ℝ => (((s,0),p) : TimePlanePoint)) (𝓝 0) (𝓝 ((0,0),p)) :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
  have hv : Tendsto (fun s : ℝ => (((0,s),p) : TimePlanePoint)) (𝓝 0) (𝓝 ((0,0),p)) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousAt
  exact ⟨boundaryLegendreDirection_eq_affineTimeDirection c
      ((hu.eventually hNear).mono fun s hs => by
        simpa only [timePlaneMetric, affineMetric_zero] using H.positive ((s,0),p) hs),
    boundaryLegendreDirection_eq_affineTimeDirection c
      ((hv.eventually hNear).mono fun s hs => by
        simpa only [timePlaneMetric, affineMetric_zero] using H.positive ((0,s),p) hs)⟩

/-- The crossed shift density in the fixed chart, with the sign of the
negative time component of the covariant current. -/
abbrev affineTimeShiftCross (c : Constants) (g : Metric4) (u v : Source) : Axis → Function4 :=
  boundaryCrossedShift c g u v

private theorem affineAxes_smooth {F : TimePlanePoint → ℝ} {p : Four}
    (hF : ContDiffAt ℝ ∞ F ((0,0),p)) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun s => F ((s,0),q)) 0) p ∧
      ContDiffAt ℝ ∞ (fun q => deriv (fun s => F ((0,s),q)) 0) p :=
  ⟨parameterRate_contDiffAt (hF.comp (0,p)
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt),
    parameterRate_contDiffAt (hF.comp (0,p)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt)⟩

namespace AffineTimePlane

variable {g : Metric4} {φ : Function4} {u v : Source} {p : Four}

/-- Smoothness of the crossed shift density on a positive affine ADM patch. -/
theorem affineTimeShiftCross_smooth (H : AffineTimePlane g φ u v p) (c : Constants) (i : Axis) :
    ContDiffAt ℝ ∞ (affineTimeShiftCross c g u v i) p := by
  let G := boundaryMetricPlane g u.1 v.1
  have hReg (z : TimePlanePoint) (hz : z ∈ H.domain) :
      0 < (spatialBlock (G z.1 z.2)).det ∧ 0 < blockLapse (G z.1 z.2) :=
    ⟨(H.positive z hz).2.1.det_pos, Real.sqrt_pos.mpr (H.positive z hz).2.2⟩
  have hWeight : ContDiffOn ℝ ∞ (fun z : TimePlanePoint => boundaryGeometricWeight (G z.1) z.2)
      H.domain :=
    (boundaryJets_contDiffOn
      (h := fun a q => spatialBlock (G a q)) (N := fun a q => blockLapse (G a q))
      (V := fun a j q => shiftOf (G a q) j) c H.isOpen H.spatial H.lapse H.shift hReg).2.1
  have hShift : ContDiffOn ℝ ∞ (fun z : TimePlanePoint => shiftOf (G z.1 z.2) i) H.domain :=
    H.shift i
  have hNear := H.isOpen.mem_nhds H.center
  have hR := affineAxes_smooth (hWeight.contDiffAt hNear)
  have hV := affineAxes_smooth (hShift.contDiffAt hNear)
  unfold affineTimeShiftCross boundaryCrossedShift
  simpa only [G, boundaryMetricPlane_X, boundaryMetricPlane_Y] using
    (((hR.2.mul hV.1).sub (hR.1.mul hV.2)).div_const c.gamma)

/-- The negative time component of the covariant Lagrange current is the
pairing of the affine ADM rates plus the crossed shift divergence. -/
theorem neg_lagrangeCurrent_time_eq_pairing_add_divergence
    (H : AffineTimePlane g φ u v p) (c : Constants)
    (hu : ContDiffAt ℝ 1 u.1 p) (hv : ContDiffAt ℝ 1 v.1 p)
    (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm) (hvs : ∀ᶠ q in 𝓝 p, (v.1 q).IsSymm) :
    -einsteinScalarLagrangeCurrent c g φ u v 0 p =
      pairing (affineTimeDirection c g φ u p) (affineTimeDirection c g φ v p) +
        sliceDensityDivergence (affineTimeShiftCross c g u v) p := by
  obtain ⟨hU, hV⟩ := H.boundaryLegendreDirections_eq c
  rw [einsteinScalarLagrangeCurrent_time_legendre_patch H.isOpen H.center hu hv hus hvs
    H.positive H.spatial H.lapse H.shift H.scalar, hU, hV, neg_neg]

end AffineTimePlane

/-- The fixed-time Lebesgue integral is the canonical pairing if the crossed
shift density has compact spatial support on that slice. -/
theorem integral_neg_lagrangeCurrent_time_eq_pairing
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ x : Space3, AffineTimePlane g φ u v (t,x))
    (hu : ∀ x : Space3, ContDiffAt ℝ 1 u.1 (t,x))
    (hv : ∀ x : Space3, ContDiffAt ℝ 1 v.1 (t,x))
    (hus : ∀ x : Space3, ∀ᶠ q in 𝓝 (t,x), (u.1 q).IsSymm)
    (hvs : ∀ x : Space3, ∀ᶠ q in 𝓝 (t,x), (v.1 q).IsSymm)
    (hpair : Integrable (fun x : Space3 =>
      pairing (affineTimeDirection c g φ u (t,x)) (affineTimeDirection c g φ v (t,x))))
    (hJc : ∀ i, HasCompactSupport (fun x : Space3 => affineTimeShiftCross c g u v i (t,x))) :
    (∫ x : Space3, -einsteinScalarLagrangeCurrent c g φ u v 0 (t,x)) =
      ∫ x : Space3, pairing (affineTimeDirection c g φ u (t,x)) (affineTimeDirection c g φ v (t,x)) := by
  have hJ (i : Axis) (x : Space3) : ContDiffAt ℝ ∞ (affineTimeShiftCross c g u v i) (t,x) :=
    (H x).affineTimeShiftCross_smooth c i
  have hJs (i : Axis) : ContDiff ℝ 1 (fun x : Space3 => affineTimeShiftCross c g u v i (t,x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((hJ i x).comp x (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by simp)
  refine integral_timeBoundaryDensity_of_compactDivergence hpair hJs hJc fun x => ?_
  rw [(H x).neg_lagrangeCurrent_time_eq_pairing_add_divergence c (hu x) (hv x) (hus x) (hvs x)]
  simp only [sliceDensityDivergence, d4_space ((hJ _ x).differentiableAt (by simp))]

end QG.Scalar.Integration

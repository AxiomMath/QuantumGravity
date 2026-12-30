import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
import QG.Scalar.Integration.Charts.CurrentMarkGenerator

/-! The two signed Komar charges on one localized punctured face. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private einsteinScalarBoundaryFlux_zero from QG.Scalar.Fields.Slices.WaitSourceReciprocity
open private connection_germ from QG.Scalar.Integration.Charts.Proper
open private lie_germ from QG.Scalar.Integration.Charts.CurrentMarkGenerator

set_option autoImplicit false

private theorem faceKomarDensity_metric_germ {c : Constants} {g k : Metric4} {X : Four → Four}
    {p : Four} (h : g =ᶠ[𝓝 p] k) (a b : Index) :
    faceKomarDensity c g X a b p = faceKomarDensity c k X a b p := by
  have hΓ (j i l : Index) := (connection_germ h j i l).self_of_nhds
  simp only [faceKomarDensity, densityInv, faceVectorDerivative, h.self_of_nhds, hΓ]

private theorem faceKomarDisplacement_zero_jet {X : Four → Four} {p : Four}
    (hX : X =ᶠ[𝓝 p] 0) (a : Index) :
    at4 (X p) a = 0 ∧ ∀ k, d4 (fun q => at4 (X q) a) k p = 0 := by
  have hz : at4 (0 : Four) a = 0 := by cases a using Fin.cases <;> rfl
  refine ⟨by simpa only [Pi.zero_apply, hz] using congrArg (fun x => at4 x a) hX.self_of_nhds, ?_⟩
  intro k
  unfold d4
  have hDir : (fun q => at4 (X q) a) =ᶠ[𝓝 p] (fun _ => at4 (0 : Four) a) :=
    hX.fun_comp (fun x => at4 x a)
  rw [hDir.fderiv_eq]
  change fderiv ℝ (fun _ : Four => at4 (0 : Four) a) p (unit4 k) = 0
  simp

/-- The literal Komar cut charge density vanishes on the zero germ of
either the displacement or the metric–scalar perturbation. -/
theorem faceKomarCutDensity_zero_of_germ {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four}
    (h : X =ᶠ[𝓝 p] 0 ∨ ZeroPerturbationGerm u p) (a b : Index) :
    faceKomarCutDensity c g φ u X a b p = 0 := by
  rcases h with hX | hu
  · have hDQ (k : Metric4) : faceKomarDensity c k X a b p = 0 := by
      have hv (i j : Index) : faceVectorDerivative k X i j p = 0 := by
        simp only [faceVectorDerivative, fun l => (faceKomarDisplacement_zero_jet hX l).1,
          fun l => (faceKomarDisplacement_zero_jet hX l).2, mul_zero, Finset.sum_const_zero, add_zero]
      simp [faceKomarDensity, hv]
    simp [faceKomarCutDensity, faceKomarVariation, hDQ,
      (faceKomarDisplacement_zero_jet hX a).1, (faceKomarDisplacement_zero_jet hX b).1]
  · have hConst : (fun t : ℝ => faceKomarDensity c (affineMetric g u.1 t) X a b p) =
        fun _ => faceKomarDensity c g X a b p := by
      funext t
      exact faceKomarDensity_metric_germ
        (hu.1.mono fun q hq => by simp [affineMetric, hq]) a b
    simp [faceKomarCutDensity, faceKomarVariation, hConst, einsteinScalarBoundaryFlux_zero hu]

private theorem faceKomar_movePoints_zero_germ {g : Metric4} {φ : Function4}
    {X : Four → Four} {p : Four} (hX : X =ᶠ[𝓝 p] 0) :
    ZeroPerturbationGerm (movePoints g φ (0, 0) X) p := by
  constructor
  · filter_upwards [hX.eventuallyEq_nhds] with q hq
    change (0 : Tensor) + lie g X q = 0
    rw [zero_add, lie_germ EventuallyEq.rfl hq]
    ext i j
    have hj (a : Index) : at4 (0 : Four) a = 0 := by cases a using Fin.cases <;> rfl
    simp [lie, hj, d4]
  · filter_upwards [hX] with q hq
    change 0 + fderiv ℝ φ q (X q) = 0
    rw [show X q = 0 from hq, map_zero, add_zero]

private theorem faceKomar_moved_germ {g : Metric4} {φ : Function4}
    {v v' : Source} {X : Four → Four} {S : Set Four} {p : Four}
    (hS : IsOpen S) (hp : p ∈ S)
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) X).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) X).2 S)
    (hV : ZeroPerturbationGerm v p) (hX : X =ᶠ[𝓝 p] 0) : ZeroPerturbationGerm v' p := by
  obtain ⟨hM, hφ⟩ := faceKomar_movePoints_zero_germ (g := g) (φ := φ) hX
  constructor
  · filter_upwards [hS.mem_nhds hp, hV.1, hM] with q hq hVq hMq
    have he := hc.1 hq
    change v'.1 q - v.1 q = (movePoints g φ (0, 0) X).1 q at he
    simpa only [hVq, hMq, Pi.zero_apply, sub_zero] using he
  · filter_upwards [hS.mem_nhds hp, hV.2, hφ] with q hq hVq hφq
    have he := hc.2 hq
    change v'.2 q - v.2 q = (movePoints g φ (0, 0) X).2 q at he
    simpa only [hVq, hφq, Pi.zero_apply, sub_zero] using he

/-- A cut with zero displacement or perturbation germs has zero charge
against the actual solid-angle measure. -/
theorem faceKomarSphericalCharge_zero_of_germs {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {R : ℝ}
    (hz : ∀ n : Angle, let p := ((0 : ℝ), R • n.val)
      (X =ᶠ[𝓝 p] 0) ∨ ZeroPerturbationGerm u p) :
    faceKomarSphericalCharge c g φ u X R = 0 := by
  have hzero (n : Angle) (i : Axis) :
      faceKomarCutDensity c g φ u X 0 i.succ (0, R • n.val) = 0 :=
    faceKomarCutDensity_zero_of_germ (hz n) 0 i.succ
  simp [faceKomarSphericalCharge, hzero]

/-- The two ordered gauge changes have vanishing outer charges when the
compact direction and its rim-anchored displacement vanish on the rim. -/
theorem faceKomarSphericalCharge_outer_zero {c : Constants} {g : Metric4} {φ : Function4}
    {u v v' : Source} {Xc Xs : Four → Four} {S : Set Four} {R : ℝ} (hS : IsOpen S)
    (hRim : ∀ n : Angle, (0,R • n.val) ∈ S ∧
      Xc =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0 ∧ ZeroPerturbationGerm v (0,R • n.val))
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) Xc).2 S) :
    faceKomarSphericalCharge c g φ u Xc R = 0 ∧
      faceKomarSphericalCharge c g φ v' Xs R = 0 := by
  constructor
  · exact faceKomarSphericalCharge_zero_of_germs fun n => Or.inl (hRim n).2.1
  · exact faceKomarSphericalCharge_zero_of_germs fun n =>
      Or.inr (faceKomar_moved_germ hS (hRim n).1 hc (hRim n).2.2 (hRim n).2.1)

/-- Background component estimates for the covariant-jet charge bound
at a regular point of the chosen face chart. -/
structure FaceKomarBackgroundBound (g : Metric4) (φ : Function4) (p : Four) (B : ℝ) : Prop where
  volume : |massElement (g p)| ≤ B
  inverse : ∀ i j, |(g p)⁻¹ i j| ≤ B
  scalarDerivative : ∀ i, |d4 φ i p| ≤ B
  differentiable : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p
  symmetric : ∀ᶠ q in 𝓝 p, (g q).IsSymm
  determinant : (g p).det < 0

/-- A metric–scalar direction and its covariant first-jet bounds at one
regular chart point. The scalar term uses only its value. -/
structure FaceKomarPerturbationBound (g : Metric4) (u : Source) (p : Four)
    (H DH Ψ : ℝ) : Prop where
  metric : ∀ i j, |u.1 p i j| ≤ H
  derivative : ∀ i j k, |covariantMetricVariation g u.1 p i j k| ≤ DH
  scalar : |u.2 p| ≤ Ψ
  differentiable : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p
  symmetric : (u.1 p).IsSymm

/-- Entrywise bounds for the displacement and its covariant derivative. -/
structure FaceKomarDisplacementBound (g : Metric4) (X : Four → Four) (p : Four)
    (V DV : ℝ) : Prop where
  value : ∀ i, |at4 (X p) i| ≤ V
  derivative : ∀ i j, |faceVectorDerivative g X i j p| ≤ DV

/-- The literal charge of one cut obeys the regular-frame first-jet estimate.
The pointwise estimates use the same components throughout this chart. -/
theorem faceKomarSphericalCharge_abs_le_covariant {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {r B V DV H DH Ψ : ℝ}
    (hB : 1 ≤ B) (hγ : |c.gamma⁻¹| ≤ B)
    (hG : ∀ n : Angle, FaceKomarBackgroundBound g φ (0,r • n.val) B)
    (hU : ∀ n : Angle, FaceKomarPerturbationBound g u (0,r • n.val) H DH Ψ)
    (hX : ∀ n : Angle, FaceKomarDisplacementBound g X (0,r • n.val) V DV) :
    |faceKomarSphericalCharge c g φ u X r| ≤
      (1728 * B ^ 4 * solid.real univ) * faceWard_cornerBound r V DV H DH Ψ := by
  have hK (n : Angle) (i : Axis) :
      |faceKomarCutDensity c g φ u X 0 i.succ (0,r • n.val)| ≤
        576 * B ^ 4 * (V * (DH + Ψ + H) + DV * H) := by
    have h := faceKomarCutDensity_abs_le_covariant hB hγ (hG n).volume (hG n).inverse
      (hG n).scalarDerivative (hX n).value (hX n).derivative (hU n).metric (hU n).derivative
      (hU n).scalar (hG n).differentiable (hU n).differentiable (hG n).symmetric (hU n).symmetric
      (hG n).determinant 0 i.succ
    have hV₀ := (abs_nonneg _).trans ((hX n).value 0)
    have hH₀ := (abs_nonneg _).trans ((hU n).metric 0 0)
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₀) hV₀) le_rfl)
      (by positivity))
  refine (faceKomarSphericalCharge_abs_le hK).trans_eq ?_
  unfold faceWard_cornerBound
  ring

/-- The signed charge in the order of the endpoint current theorem. For the
future face this is inner minus outer, and for the past face outer minus inner. -/
def faceKomarOrientedEndpointCharge (future : Bool) (c : Constants) (g : Metric4)
    (φ : Function4) (u : Source) (X : Four → Four) (R r : ℝ) : ℝ :=
  let ε : ℝ := if future then -1 else 1
  ε * faceKomarSphericalCharge c g φ u X R - ε * faceKomarSphericalCharge c g φ u X r

/-- The compact move against the original smooth direction and the smooth
move against the already moved compact direction have simultaneous signed
`O(r)` bounds on the same cuts. The outer contributions vanish by their
actual germs, with the moved compact germ transported by the first gauge. -/
theorem faceKomarOrientedEndpointCharge_abs_le_pair (future : Bool)
    {c : Constants} {g : Metric4} {φ : Function4} {u v v' : Source}
    {Xc Xs : Four → Four} {S : Set Four} {r R B C : ℝ} (hS : IsOpen S)
    (hr : r ∈ Ioc 0 R) (hr₁ : r ≤ 1)
    (hB : 1 ≤ B) (hγ : |c.gamma⁻¹| ≤ B)
    (hRim : ∀ n : Angle, (0,R • n.val) ∈ S ∧
      Xc =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0 ∧ ZeroPerturbationGerm v (0,R • n.val))
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) Xc).2 S)
    (hG : ∀ n : Angle, FaceKomarBackgroundBound g φ (0,r • n.val) B)
    (hU : ∀ n : Angle, FaceKomarPerturbationBound g u (0,r • n.val) C C C)
    (hC : ∀ n : Angle, FaceKomarDisplacementBound g Xc (0,r • n.val) C (C/r))
    (hV' : ∀ n : Angle, FaceKomarPerturbationBound g v' (0,r • n.val) (C/r) (C/r^2) (C/r))
    (hXs : ∀ n : Angle, FaceKomarDisplacementBound g Xs (0,r • n.val) (C*r) C) :
    let Ccut := Real.sqrt (1728 * B ^ 4 * solid.real univ) * C
    |faceKomarOrientedEndpointCharge future c g φ u Xc R r| ≤ 4 * Ccut ^ 2 * r ∧
      |faceKomarOrientedEndpointCharge future c g φ v' Xs R r| ≤ 4 * Ccut ^ 2 * r := by
  let A := 1728 * B ^ 4 * solid.real univ
  have hA : 0 ≤ A := by exact mul_nonneg (by positivity) measureReal_nonneg
  have hScale : 4 * (Real.sqrt A * C) ^ 2 * r = A * (4 * C ^ 2 * r) := by
    rw [mul_pow, Real.sq_sqrt hA]
    ring
  have hOuter := faceKomarSphericalCharge_outer_zero (c := c) (u := u) (Xs := Xs) hS hRim hc
  have hAbs {w : Source} {X : Four → Four} (hz : faceKomarSphericalCharge c g φ w X R = 0) :
      |faceKomarOrientedEndpointCharge future c g φ w X R r| =
        |faceKomarSphericalCharge c g φ w X r| := by
    cases future <;> simp [faceKomarOrientedEndpointCharge, hz]
  change _ ≤ 4 * (Real.sqrt A * C) ^ 2 * r ∧ _ ≤ 4 * (Real.sqrt A * C) ^ 2 * r
  rw [hAbs hOuter.1, hAbs hOuter.2, hScale]
  have hPower := faceWard_corner_powerBounds (C := C) hr.1 hr₁
  exact ⟨(faceKomarSphericalCharge_abs_le_covariant hB hγ hG hU hC).trans
      (mul_le_mul_of_nonneg_left hPower.1 hA),
    (faceKomarSphericalCharge_abs_le_covariant hB hγ hG hV' hXs).trans
      (mul_le_mul_of_nonneg_left hPower.2 hA)⟩

/-- The two shrinking-cut premises for the ADM comparison. All bounds
use the same localized chart, the same radii, and the actual two sources
in the ordered current identities. -/
theorem faceKomarOrientedEndpointCharge_eventually_abs_le_pair (future : Bool)
    {c : Constants} {g : Metric4} {φ : Function4} {u v v' : Source}
    {Xc Xs : Four → Four} {S : Set Four} {R B C : ℝ} (hS : IsOpen S) (hR : 0 < R)
    (hB : 1 ≤ B) (hγ : |c.gamma⁻¹| ≤ B)
    (hRim : ∀ n : Angle, (0,R • n.val) ∈ S ∧
      Xc =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0 ∧ ZeroPerturbationGerm v (0,R • n.val))
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) Xc).2 S)
    (hJets : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : Angle,
      let p := ((0 : ℝ),r • n.val)
      FaceKomarBackgroundBound g φ p B ∧ FaceKomarPerturbationBound g u p C C C ∧
      FaceKomarDisplacementBound g Xc p C (C/r) ∧
      FaceKomarPerturbationBound g v' p (C/r) (C/r^2) (C/r) ∧
      FaceKomarDisplacementBound g Xs p (C*r) C) :
    let Ccut := Real.sqrt (1728 * B ^ 4 * solid.real univ) * C
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |faceKomarOrientedEndpointCharge future c g φ u Xc R r| ≤ 4 * Ccut ^ 2 * r ∧
      |faceKomarOrientedEndpointCharge future c g φ v' Xs R r| ≤ 4 * Ccut ^ 2 * r := by
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hSmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Iio (min 1 R) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hR))
  filter_upwards [hJets, hPos, hSmall] with r hj hr hsmall
  have hr₁ : r ≤ 1 := (lt_min_iff.mp hsmall).1.le
  have hrR : r ∈ Ioc (0 : ℝ) R := ⟨hr, (lt_min_iff.mp hsmall).2.le⟩
  exact faceKomarOrientedEndpointCharge_abs_le_pair future hS hrR hr₁ hB hγ hRim hc
    (fun n => (hj n).1) (fun n => (hj n).2.1) (fun n => (hj n).2.2.1)
    (fun n => (hj n).2.2.2.1) (fun n => (hj n).2.2.2.2)

end QG.Scalar.Laboratory

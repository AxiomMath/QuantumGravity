import QG.Scalar.Integration.Charts.CurrentMarkSmearing
import QG.Scalar.Integration.Charts.CanonicalLagrangePlane
import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
import QG.Scalar.Fields.Peierls.WaitGaugeOffsetEvolution
import QG.Scalar.Fields.Peierls.WaitGaugeScalarEvolution
import QG.Scalar.Fields.Peierls.WaitFlatGaugeDeformation

/-! ADM identification of all four Lie-variation slots at the moved mark. -/

noncomputable section

open Filter Matrix Set MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange ProperGauge QG.Scalar.Fields
open QG.Scalar.Geometry.ADM Geometry.Hamiltonian
open private admSecondForm_kslice from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private markedTime_end from QG.Scalar.Integration.Charts.CurrentMarkSmearing
open private markedTimeLieDirection_regular from QG.Scalar.Integration.Charts.CurrentOriginalMark

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem direction_ext {A B : Direction} (hh : A.metric = B.metric)
    (hP : A.momentum = B.momentum) (hφ : A.phi = B.phi) (hπ : A.pi = B.pi) :
    A = B := by
  cases A
  cases B
  simp_all

private theorem lie_germ {g k : Metric4} {X Y : Four → Four} {q : Four}
    (hg : g =ᶠ[𝓝 q] k) (hX : X =ᶠ[𝓝 q] Y) : Null.lie g X q = Null.lie k Y q := by
  ext i j
  have hg' (a b l : Index) : d4 (fun y => g y a b) l q = d4 (fun y => k y a b) l q :=
    congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 l))
      ((hg.fun_comp (fun A : Tensor => A a b)).fderiv_eq)
  have hX' (a l : Index) :
      d4 (fun y => at4 (X y) a) l q = d4 (fun y => at4 (Y y) a) l q :=
    congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 l))
      ((hX.fun_comp (fun x : Four => at4 x a)).fderiv_eq)
  simp only [Null.lie, Matrix.of_apply, hg.eq_of_nhds, hX.eq_of_nhds, hg', hX']

private theorem lie_configuration_eq_generator {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t : ℝ} {r : Space3} (hr : (t,r) ∈ S) (c : Constants) :
    let G := directionAt (sliceGenerator c (sliceData c B t) (gaugeSmearingAt B X t)) r
    (∀ i j : Axis, Null.lie B.1 X (t,r) i.succ j.succ = G.metric i j) ∧
      fderiv ℝ B.2 (t,r) (X (t,r)) = G.phi := by
  intro G
  let q : Four := (t,r)
  let h : Four → Mat3 := fun y => spatialBlock (B.1 y)
  let N : Function4 := fun y => lapseOf (B.1 y)
  let V : Axis → Function4 := fun i y => shiftOf (B.1 y) i
  let n : Function4 := fun y => (X y).1 * N y
  let Y : Axis → Function4 := fun i y => (X y).2 i + (X y).1 * V i y
  let z := sliceFields c (sliceData c B t)
  have hP := hB.signature q hr
  have hs : (h q).IsSymm := isHermitian_iff_isSymm.mp hP.2.1.1
  have hR := admDevelopment_regular hS hB hr
  have hN : N q ≠ 0 := hR.positive.self_of_nhds.2.ne'
  have hφ := ((hB.scalar 1).contDiffAt (hS.mem_nhds hr)).differentiableAt_one
  have hX₀ := (hX.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp)
  have hV (i : Axis) : DifferentiableAt ℝ (V i) q := (hR.shift i).differentiableAt (by decide)
  have hTime : DifferentiableAt ℝ (fun y => (X y).1) q := hX₀.fst
  have hY (i : Axis) : DifferentiableAt ℝ (Y i) q := by
    let e : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have he : DifferentiableAt ℝ (fun y => (X y).2 i) q := e.differentiableAt.comp q hX₀.snd
    exact he.add (hTime.mul (hV i))
  have hNear : ∀ᶠ y in 𝓝 q, y ∈ S := hS.mem_nhds hr
  have hE : admMetric h N V =ᶠ[𝓝 q] B.1 :=
    hNear.mono fun y hy =>
      admAssemble_of_signature (hB.signature y hy).1 (hB.signature y hy).2.1 (hB.signature y hy).2.2
  have hNE : ∀ᶠ y in 𝓝 q, N y ≠ 0 := hR.positive.mono fun _ h => h.2.ne'
  have haEq : (fun y => n y / N y) =ᶠ[𝓝 q] fun y => (X y).1 :=
    hNE.mono fun y hy => mul_div_cancel_right₀ _ hy
  have ha : DifferentiableAt ℝ (fun y => n y / N y) q :=
    hTime.congr_of_eventuallyEq haEq
  have hVec : flatGaugeVector N n V Y =ᶠ[𝓝 q] X := by
    filter_upwards [hNE] with y hy
    have he : n y / N y = (X y).1 := mul_div_cancel_right₀ _ hy
    apply Prod.ext
    · exact he
    · apply PiLp.ext
      intro i
      change Y i y - n y / N y * V i y = (X y).2 i
      rw [he]
      exact add_sub_cancel_right ((X y).2 i) ((X y).1 * V i y)
  have hGen := generator_configuration_eq_adm c z slicePotentials
    (P := densitized c B.1) (π := scalarPi B) (N := n) (V := Y) (t := t) (r := r)
    (sliceFields_metric c (sliceData c B t)).symm
    (congrFun (sliceFields_momentum c (sliceData c B t)).symm r) rfl rfl hs
    (fun i j => (hR.spatial i j).differentiableAt (by decide)) hY hφ
  constructor
  · intro i j
    change Null.lie B.1 X q i.succ j.succ = G.metric i j
    rw [← lie_germ hE hVec, lie_spatial_eq_flatGaugeVector hs ha hV hY]
    change _ = (generator c z slicePotentials (fun y => n (t,y)) (fun k y => Y k (t,y)) r).metric i j
    rw [hGen.1, speed_densitized c hP.2.1]
    have hK := admSecondForm_kslice B.1 q hs i j
    change lapseCurvature h V q i j / N q = _ at hK
    simp only [Matrix.smul_apply, smul_eq_mul, ← hK]
    field_simp [hN]
    ring
  · change fderiv ℝ B.2 q (X q) = G.phi
    rw [← hVec.eq_of_nhds, lie_scalar_eq_flatGaugeVector]
    change _ = (generator c z slicePotentials (fun y => n (t,y)) (fun k y => Y k (t,y)) r).phi
    rw [hGen.2]
    have hv : Real.sqrt (h q).det ≠ 0 := (Real.sqrt_pos.mpr hP.2.1.det_pos).ne'
    change n q / N q * normalD V B.2 q + (∑ k, Y k q * d4 B.2 k.succ q) =
      n q * ((Real.sqrt (h q).det / N q * normalD V B.2 q) / Real.sqrt (h q).det) +
        ∑ k, Y k q * d4 B.2 k.succ q
    field_simp [hN, hv]

/-- The Legendre direction of a spacetime Lie variation is the ADM generator
of its normal and tangential components on the same slice. -/
theorem lie_boundaryLegendreDirection_eq_generator {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t : ℝ} {r : Space3} (hr : (t,r) ∈ S)
    (c : Constants) (hEin : ∀ q ∈ S, fieldEq c B.1 B.2 q = 0)
    (hC : QG.Geometry.SpatialSimilarity.scalarResidual c
      (sliceFields c (sliceData c B t)) slicePotentials r = 0) :
    boundaryLegendreDirection c B.1 B.2 (Null.lie B.1 X, fun q => fderiv ℝ B.2 q (X q)) (t,r) =
      directionAt (sliceGenerator c (sliceData c B t) (gaugeSmearingAt B X t)) r := by
  have hConfig := lie_configuration_eq_generator hS hB hX hr c
  have hJets := affineLie_momentum_parameter_rates c hS hB hX hr
  apply direction_ext
  · exact Matrix.ext hConfig.1
  · apply Matrix.ext
    intro i j
    exact (hJets.1 i j).trans (hasDerivAt_affineGauge_densitized hS hB hX hr c hEin hC i j).deriv
  · exact hConfig.2
  · exact hJets.2.trans (hasDerivAt_affineGauge_scalarPi hS hB hX hr c (hEin _ hr)).deriv

private theorem boundaryLegendreDirection_germ (c : Constants) {g : Metric4} {φ : Function4}
    {U V : Source} {q : Four} (hg : U.1 =ᶠ[𝓝 q] V.1) (hφ : U.2 =ᶠ[𝓝 q] V.2) :
    boundaryLegendreDirection c g φ U q = boundaryLegendreDirection c g φ V q := by
  have hG (a : ℝ) : affineMetric g U.1 a =ᶠ[𝓝 q] affineMetric g V.1 a :=
    hg.mono fun y hy => congrArg (fun A : Tensor => g y + a • A) hy
  have hΦ (a : ℝ) : affineScalar φ U.2 a =ᶠ[𝓝 q] affineScalar φ V.2 a :=
    hφ.mono fun y hy => congrArg (fun x : ℝ => φ y + a * x) hy
  have hD (a : ℝ) (i j k : Index) :
      d4 (fun y => affineMetric g U.1 a y i j) k q =
        d4 (fun y => affineMetric g V.1 a y i j) k q :=
    congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 k))
      (((hG a).fun_comp (fun A : Tensor => A i j)).fderiv_eq)
  have hV (a : ℝ) (i : Axis) (k : Index) :
      d4 (fun y => shiftOf (affineMetric g U.1 a y) i) k q =
        d4 (fun y => shiftOf (affineMetric g V.1 a y) i) k q :=
    congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 k))
      (((hG a).fun_comp (fun A : Tensor => shiftOf A i)).fderiv_eq)
  have hDP (a : ℝ) (k : Index) :
      d4 (affineScalar φ U.2 a) k q = d4 (affineScalar φ V.2 a) k q :=
    congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 k)) ((hΦ a).fderiv_eq)
  apply direction_ext
  · change boundarySpatialVariation U.1 q = boundarySpatialVariation V.1 q
    rw [boundarySpatialVariation, boundarySpatialVariation, hg.eq_of_nhds]
  · apply Matrix.ext
    intro i j
    simp only [boundaryLegendreDirection, Matrix.of_apply]
    congr 1
    funext a
    have hK : Matrix.of (secondForm (fun y => spatialBlock (affineMetric g U.1 a y))
        (fun y => blockLapse (affineMetric g U.1 a y))
        (fun k y => shiftOf (affineMetric g U.1 a y) k) q) =
        Matrix.of (secondForm (fun y => spatialBlock (affineMetric g V.1 a y))
          (fun y => blockLapse (affineMetric g V.1 a y))
          (fun k y => shiftOf (affineMetric g V.1 a y) k) q) := by
      ext k l
      simp only [Matrix.of_apply, secondForm, lapseCurvature, normalD, shiftLower,
        (hG a).eq_of_nhds, spatialBlock, submatrix_apply, hD, hV]
    simp only [boundaryGeometricMomentum, hK, (hG a).eq_of_nhds]
  · exact hφ.eq_of_nhds
  · simp only [boundaryLegendreDirection]
    congr 1
    funext a
    simp only [scalarPi, (hG a).eq_of_nhds, hDP]

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {F : ConstrainedFamily c Z u old new p}

/-- Read the marking Lie rate using the same moved time and base data as
the canonical endpoint. -/
theorem markedTimeLieDirection_eq_generator (hF : SliceVariation F) (r : Space3) :
    let K := pullback u Z
    affineTimeDirection c K.1 K.2 (markedTimeLieDirection F) (basePoint u p r) =
      directionAt (sliceGenerator c (F.movedSlice 0) (markedTimeSmearing F)) r := by
  intro K
  let q := basePoint u p r
  have ho := baseOverlap F
  have hq : q ∈ new := baseSlice_mem hF r
  have hEin (y : Four) (hy : y ∈ new) : fieldEq c K.1 K.2 y = 0 :=
    properCovariantOn (markedTime_end F).toSmoothChange ho y hy (ho.constrained _ (ho.maps hy))
  have hC := (hF.constrained.self_of_nhds r).1
  rw [F.movedSlice_zero] at hC
  have hGen := lie_boundaryLegendreDirection_eq_generator ho.newOpen ho.moved
    (markedTimeVector_smooth F) hq c hEin hC
  have hm (y : Four) (hy : y ∈ new) := markedTimeLieDirection_eq_lie F hy
  have hNear : ∀ᶠ y in 𝓝 q, y ∈ new := ho.newOpen.mem_nhds hq
  have hG := hNear.mono fun y hy => (hm y hy).1
  have hΦ := hNear.mono fun y hy => (hm y hy).2
  obtain ⟨hL, hφ, hSym⟩ := markedTimeLieDirection_regular F
  let H := AffineTimePlane.of_regularOn ho.newOpen hq ho.moved hL hL hφ hφ
    (fun y hy => ⟨hSym y hy, hSym y hy⟩)
  let L : Source := (Null.lie K.1 (markedTimeVector F), fun y => fderiv ℝ K.2 y (markedTimeVector F y))
  rw [← (H.boundaryLegendreDirections_eq c).1,
    boundaryLegendreDirection_germ c (U := markedTimeLieDirection F) (V := L) hG hΦ]
  change boundaryLegendreDirection c (pullback u Z).1 (pullback u Z).2
    (Null.lie (pullback u Z).1 (markedTimeVector F),
      fun y => fderiv ℝ (pullback u Z).2 y (markedTimeVector F y)) ((movedMark u p).1, r) = _
  rw [hGen, F.movedSlice_zero]
  rfl

/-- Signed cutoff integrals of the marking Lie direction pair to zero against
an actual moved tangent of a qualifying constrained line. -/
theorem markedTimeLie_pairing_cutoff_tendsto
    {old' new' : Set Four} {T : ConstrainedFamily c Z u old' new' p}
    (hF : SliceVariation F) (hT : SliceVariation T) :
    let K := pullback u Z
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairing (affineTimeDirection c K.1 K.2 (markedTimeLieDirection F) (basePoint u p r))
        (directionAt T.movedTangent r)) atTop (𝓝 0) := by
  intro K
  dsimp only [K]
  simp_rw [markedTimeLieDirection_eq_generator hF]
  exact markedTimeGenerator_pairing_cutoff_tendsto hF hT

end QG.Scalar.Integration

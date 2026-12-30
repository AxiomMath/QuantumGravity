import QG.Scalar.Integration.Charts.ProperGaugeScalarCurrent
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Integration.Charts.ScalarCurrentADM

/-! The conserved scalar current generates the actual marked scalar momentum. -/

noncomputable section

open Filter
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel ProperGauge
open QG.Geometry (divergence)
open QG.Geometry.Hamiltonian (scalarFlow generator)
open QG.Scalar.Geometry.ADM (scalarCurrent scalarCurrent_divergence scalarCurrent_differentiableAt)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

/-- The massless scalar equation and the marked current transformation
identify the scalar momentum slot of the ADM generator. -/
theorem gaugeScalarMomentum_alignment (hG : GaugeVariation G) :
    G.movedTangent.2.2.2 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.2.2 := by
  let K := pullback u Z
  let t := (movedMark u p).1
  let X := gaugeVelocity G
  let J : Index → Function4 := scalarCurrent K.1 K.2
  let A := G.movedSlice 0
  let V (i : Axis) (y : Space3) := (X y).1 * J i.succ (t, y) - (X y).2 i * J 0 (t, y)
  have hQ (y : Space3) : (t, y) ∈ new := basePoint_mem hG y
  have ho := baseOverlap G
  have hS (y : Space3) := ho.moved.signature (t, y) (hQ y)
  have hφ (y : Space3) : ContDiffAt ℝ 2 K.2 (t, y) :=
    (ho.moved.scalar 2).contDiffAt (ho.newOpen.mem_nhds (hQ y))
  have hg (y : Space3) : DifferentiableAt ℝ K.1 (t, y) := by
    apply (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr ?_).differentiableAt_one
    exact fun i j => (ho.moved.metric i j 1).contDiffAt (ho.newOpen.mem_nhds (hQ y))
  have hSpl (y : Space3) := scalarCurrent_split_at K (t, y) (hS y).1 (hS y).2.1 (hS y).2.2
  have hπ (y : Space3) : A.2.2.2 y = scalarPi K (t, y) := by
    change (G.movedSlice 0).2.2.2 y = _
    rw [G.movedSlice_zero]
    rfl
  have hh : A.1 = fun y => spatialBlock (K.1 (t,y)) := by
    change (G.movedSlice 0).1 = _
    rw [G.movedSlice_zero]
    rfl
  have hScalar : A.2.2.1 = fun y => K.2 (t,y) := by
    change (G.movedSlice 0).2.2.1 = _
    rw [G.movedSlice_zero]
    rfl
  have hFlow : V = scalarFlow ((sliceFields c A).metric c slicePotentials) (sliceFields c A)
      G.smearing.u G.smearing.Y := by
    funext i y
    have hL := smearing_lapse hG y
    have hY := smearing_shift hG i y
    change G.smearing.u y = lapseOf (K.1 (t,y)) * (X y).1 at hL
    change G.smearing.Y i y = (X y).2 i + shiftOf (K.1 (t,y)) i * (X y).1 at hY
    have hD (j : Axis) := QG.Scalar.Geometry.ADM.d4_space ((hφ y).differentiableAt (by decide)) j
    simp only [V, J, (hSpl y).1, (hSpl y).2, scalarFlow, sliceFields_metric, hL, hY]
    change _ = _ * (∑ j, QG.Geometry.densInv A.1 y i j * partialD A.2.2.1 j y) +
      _ * A.2.2.2 y
    simp only [hh, hScalar, hπ, ← hD]
    ring
  funext r
  have hJ (i : Index) : DifferentiableAt ℝ (J i) (t, r) :=
    scalarCurrent_differentiableAt (hg r) (hS r).2.2 (hφ r) i
  have hNear : ∀ᶠ q in 𝓝 (t, r), q ∈ new := ho.newOpen.mem_nhds (hQ r)
  have hSym : ∀ᶠ q in 𝓝 (t, r), (K.1 q).IsSymm :=
    hNear.mono fun q hq => (ho.moved.signature q hq).1
  have hField : fieldEq c K.1 K.2 (t, r) = 0 :=
    properCovariantOn (by simpa only [G.base.2.1] using (G.overlap 0 G.zero_mem).1.toSmoothChange)
      ho (t, r) (hQ r) (ho.constrained _ (ho.maps (hQ r)))
  have hBox : box K.1 K.2 (t, r) = 0 := congrArg Prod.snd hField
  have hDiv : (∑ i, d4 (J i) i (t, r)) = 0 := by
    simpa only [J, hBox, mul_zero] using scalarCurrent_divergence (hg r) (hS r).2.2 hSym (hφ r)
  have hNeg := negative_timeCurrent_variation_eq_divergence hJ (gaugeVelocity_differentiable hG r) hDiv
  have hc := (scalarCurrent_time_deriv hG r).neg
  change HasDerivAt _ _ 0 at hc
  have hGerm : (fun a => (G.movedSlice a).2.2.2 r) =ᶠ[𝓝 0] fun a =>
      let Y := pullback (G.changes a) (G.developments a)
      (-scalarCurrent Y.1 Y.2 0 (movingPoint G (a,r))) := by
    filter_upwards [G.domainOpen.mem_nhds G.zero_mem, hG.inside] with a ha hInside
    let Y := pullback (G.changes a) (G.developments a)
    have hy := (G.overlap a ha).2.moved.signature _ (hInside r)
    have hs := (scalarCurrent_split_at Y (movingPoint G (a,r)) hy.1 hy.2.1 hy.2.2).1
    change scalarPi Y (movingPoint G (a,r)) = -scalarCurrent Y.1 Y.2 0 (movingPoint G (a,r))
    rw [hs, neg_neg]
  have hd := (hc.congr_of_eventuallyEq hGerm).deriv
  change G.movedTangent.2.2.2 r = _ at hd
  change _ = divergence _ r
  rw [← hFlow]
  exact hd.trans hNeg

/-- The actual gauge-generator identity now reduces to the gravitational
momentum density on the same marked slice. -/
theorem gaugeGeneratorAlignment_iff_gravitationalMomentum (hG : GaugeVariation G) :
    GaugeGeneratorAlignment G ↔
      G.movedTangent.2.1 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.1 := by
  rw [gaugeGeneratorAlignment_iff_momenta hG, and_iff_left (gaugeScalarMomentum_alignment hG)]

end QG.Scalar.Integration

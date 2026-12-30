import QG.Scalar.Integration.Charts.Descent
import QG.Scalar.Geometry.Dirichlet.ConstraintVariation

/-! Compact spatial shifts on the canonical curves of a proper change. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel QG.Geometry.Hamiltonian
open QG.Geometry (MatSmooth Current)
open QG.Scalar.Geometry (HamiltonianFamily)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G F : ConstrainedFamily c Z u old new p}

/-- Conditions on the normal and tangential parts of the actual gauge velocity. -/
structure CompactSpatialShift (G : ConstrainedFamily c Z u old new p) : Prop where
  lapse_zero : G.smearing.u = 0
  smooth (i : Axis) : ContDiff ℝ 2 (G.smearing.Y i)
  support (i : Axis) : HasCompactSupport (G.smearing.Y i)

/-- Compact spatial smearing supplies the two asymptotic conditions of a
vertical chart variation. -/
theorem CompactSpatialShift.vertical (hS : CompactSpatialShift G) (hG : GaugeVariation G) :
    Vertical G := by
  refine ⟨hG, ?_, fun i => ?_⟩
  · rw [hS.lapse_zero]
    exact tendsto_const_nhds
  · have hK : ∀ᶠ r in cocompact Space3, r ∉ tsupport (G.smearing.Y i) :=
      IsCompact.compl_mem_cocompact (hS.support i)
    exact tendsto_const_nhds.congr' (hK.mono fun _ hr => (image_eq_zero_of_notMem_tsupport hr).symm)

/-- The canonical spatial pullback supplies the generator identity once its four slots
agree near zero with the moved spacetime slice. -/
theorem compactSpatialShift_alignment_of_pullback (hG : CompactSpatialShift G)
    (hR : RegularState c (sliceFields c (G.movedSlice 0)) slicePotentials) (radius : ℝ)
    (he : G.movedSlice =ᶠ[𝓝 0] fun a =>
      let w := QG.Geometry.SpatialPullback.pullFields c (sliceFields c (G.movedSlice 0))
        slicePotentials (QG.Geometry.SpatialPullback.shiftMap G.smearing.Y
          (QG.Geometry.SpatialPullback.compress radius a))
      (w.metric c slicePotentials, w.momentum c slicePotentials, w.phi, w.pi)) :
    GaugeGeneratorAlignment G := by
  have hs : Current G.smearing.Y := fun i => (hG.smooth i).of_le (by norm_num)
  have hd (x : Space3) : directionAt G.movedTangent x =
      generator c (sliceFields c (G.movedSlice 0)) slicePotentials 0 G.smearing.Y x := by
    rw [ConstrainedFamily.movedTangent, sliceDerivative_congr he]
    exact QG.Geometry.SpatialPullback.pullFields_shift_direction hR hs radius x
  unfold GaugeGeneratorAlignment sliceGenerator
  rw [hG.lapse_zero]
  exact congrArg ofDirections (funext hd)

/-- The raw ADM direction of a slice encoded at the fixed chart potentials. -/
theorem sliceDerivative_direction (c : Constants) (A : ℝ → SliceData) (r : Space3) :
    direction c (fun a => sliceFields c (A a)) (fun _ => slicePotentials) r =
      directionAt (sliceDerivative A) r := by
  simp only [direction, sliceFields_metric, sliceFields_momentum, directionAt, sliceDerivative]
  rfl

/-- The raw ADM direction of the encoded test curve is its actual moved tangent. -/
theorem movedTangent_direction (F : ConstrainedFamily c Z u old new p) (r : Space3) :
    direction c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials) r =
      directionAt F.movedTangent r := sliceDerivative_direction c F.movedSlice r

private theorem densitized_symm_on {A : Development} {O : Set Four}
    (hO : IsOpen O) (hA : RegularOn A O) {q : Four} (hq : q ∈ O) :
    (densitized c A.1 q).IsSymm := by
  have hh := Matrix.isHermitian_iff_isSymm.mp (hA.signature q hq).2.1.1
  have hd (i j k : Index) :
      d4 (fun x => A.1 x i j) k q = d4 (fun x => A.1 x j i) k q := by
    have hn : ∀ᶠ x in 𝓝 q, x ∈ O := hO.mem_nhds hq
    have he : (fun x => A.1 x i j) =ᶠ[𝓝 q] fun x => A.1 x j i :=
      hn.mono fun x hx => ((hA.signature x hx).1.apply i j).symm
    exact congrFun (congrArg (fun L : Four →L[ℝ] ℝ => (L : Four → ℝ)) he.fderiv_eq) (unit4 k)
  have hK : (Kslice A.1 q).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Kslice, Matrix.of_apply]
    congr 1
    rw [hd j.succ i.succ 0]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hd j.succ i.succ k.succ]
    rw [hh.apply k i, hh.apply j k]
    ring
  unfold densitized Matrix.IsSymm
  simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hh.eq, hK.eq, Matrix.mul_assoc]

private theorem regularState_of_family {z : ℝ → QG.Geometry.Fields} {P : ℝ → Potentials}
    (H : HamiltonianFamily c z P) (a : ℝ)
    (hm : ∀ r, ((z a).metric c (P a) r).PosDef)
    (hP : ∀ r, ((z a).momentum c (P a) r).IsSymm) :
    RegularState c (z a) (P a) := by
  have hline₂ : ContDiff ℝ 2 (fun r : Space3 => (a, r)) := contDiff_const.prodMk contDiff_id
  have hline₁ : ContDiff ℝ 1 (fun r : Space3 => (a, r)) := contDiff_const.prodMk contDiff_id
  have hg : MatSmooth 2 ((z a).metric c (P a)) := fun i j => (H.metric i j).comp hline₂
  exact ⟨QG.Scalar.Geometry.regularMetric_of_posDef hg hm, hP,
    fun i j => (H.momentum i j).comp hline₁, H.scalar.comp hline₂,
    H.scalarMomentum.comp hline₁⟩

/-- The geometry on the actual overlap supplies positive metric and
symmetric momentum. The joint Hamiltonian jets supply the spatial regularity. -/
theorem movedSlice_regularState_of_eventuallyEq (hF : SliceVariation F) {A : ℝ → SliceData}
    (hA : A =ᶠ[𝓝 0] F.movedSlice)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (A a)) (fun _ => slicePotentials)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), RegularState c (sliceFields c (A a)) slicePotentials := by
  have hdomain : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ F.domain := F.domainOpen.mem_nhds F.zero_mem
  refine (hdomain.and (hF.inside.and hA)).mono ?_
  intro a ⟨ha, hs, heq⟩
  have hO := (F.overlap a ha).2
  let W : Development := pullback (F.changes a) (F.developments a)
  let t := (movedMark (F.changes a) (F.marks a)).1
  let z := fun a => sliceFields c (A a)
  have hMoved : RegularOn W new := hO.moved
  have hm (r : Space3) : ((z a).metric c slicePotentials r).PosDef := by
    have he : (z a).metric c slicePotentials r = spatialBlock (W.1 (t, r)) := by
      change (sliceFields c (A a)).metric c slicePotentials r = _
      rw [heq]
      exact congrFun (sliceFields_metric c (F.movedSlice a)) r
    exact he.symm ▸ (hMoved.signature (t, r) (hs r)).2.1
  have hP (r : Space3) : ((z a).momentum c slicePotentials r).IsSymm := by
    have he : (z a).momentum c slicePotentials r = densitized c W.1 (t, r) := by
      change (sliceFields c (A a)).momentum c slicePotentials r = _
      rw [heq]
      exact congrFun (sliceFields_momentum c (F.movedSlice a)) r
    exact he.symm ▸ densitized_symm_on (c := c) (A := W) (q := (t, r)) hO.newOpen hMoved (hs r)
  exact regularState_of_family (z := z) (P := fun _ => slicePotentials) hJ a hm hP

theorem movedSlice_regularState (hF : SliceVariation F)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), RegularState c (sliceFields c (F.movedSlice a)) slicePotentials :=
  movedSlice_regularState_of_eventuallyEq hF Filter.EventuallyEq.rfl hJ

/-- The compact first variation has zero surface term. Its density uses the
canonical generator at the actual base slice and the actual moved tangent. -/
theorem compactSpatialShift_firstVariation (hG : CompactSpatialShift G)
    (hF : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials))
    (hR : ∀ᶠ a in 𝓝 (0 : ℝ), RegularState c (sliceFields c (F.movedSlice a)) slicePotentials)
    (hP : MatSmooth 2 (F.movedSlice 0).2.1) (hπ : ContDiff ℝ 2 (F.movedSlice 0).2.2.2)
    (hC : ∀ᶠ a in 𝓝 (0 : ℝ), SliceConstrained c (F.movedSlice a)) :
    Integrable (pairingDensity (sliceGenerator c (F.movedSlice 0) G.smearing) F.movedTangent) ∧
      HasDerivAt (fun a => smeared c (F.movedSlice a) G.smearing)
        (∫ r, pairingDensity (sliceGenerator c (F.movedSlice 0) G.smearing) F.movedTangent r) 0 := by
  obtain ⟨hi, hd⟩ := compact_shift_residual_first_variation_data hF (hR.self_of_nhds) hR
    ((sliceFields_momentum c (F.movedSlice 0)).symm ▸ hP) hπ hG.smooth hG.support
  have he (r : Space3) :
      pairing (generator c (sliceFields c (F.movedSlice 0)) slicePotentials 0 G.smearing.Y r)
        (direction c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials) r) =
      pairingDensity (sliceGenerator c (F.movedSlice 0) G.smearing) F.movedTangent r := by
    rw [movedTangent_direction F r, ← hG.lapse_zero]
    rfl
  simp_rw [he] at hi hd
  refine ⟨hi, hd.congr_of_eventuallyEq (hC.mono fun a ha => ?_)⟩
  have hc₀ : SliceConstrained c (F.movedSlice 0) := hC.self_of_nhds
  have hzero (r : Space3) :
      shiftDensity c (sliceFields c (F.movedSlice 0)) slicePotentials G.smearing.Y r = 0 := by
    simp [shiftDensity, (hc₀ r).2]
  simp only [hzero, sub_zero, smeared, hG.lapse_zero, Pi.zero_apply, zero_mul, zero_add]

/-- This compact variation supplies the measured Hamiltonian input with the zero functional
of the measured charge change. -/
theorem measuredHamiltonVariation_of_compactSpatialShift (hG : CompactSpatialShift G)
    (hF : SliceVariation F)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials))
    (hP : MatSmooth 2 (F.movedSlice 0).2.1) (hπ : ContDiff ℝ 2 (F.movedSlice 0).2.2.2) :
    MeasuredHamiltonVariation G F := by
  obtain ⟨hi, hd⟩ := compactSpatialShift_firstVariation hG hJ (movedSlice_regularState hF hJ)
    hP hπ hF.constrained
  exact ⟨0, hi, by simpa only [zero_apply, add_zero] using hd⟩

/-- Horizontal proper descent for compact spatial gauges, with the
identification of the geometric gauge tangent required explicitly. -/
theorem horizontal_descent_compactSpatialShift
    (hp : ProperAt c Z u old new p) (hG : GaugeVariation G) (hF : SliceVariation F)
    (hA : GaugeGeneratorAlignment G) (hS : CompactSpatialShift G)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials))
    (hP : MatSmooth 2 (F.movedSlice 0).2.1) (hπ : ContDiff ℝ 2 (F.movedSlice 0).2.2.2) :
    CanonicalPairing .integrable G.movedTangent F.movedTangent 0 := by
  obtain ⟨_, H⟩ := hamiltonVariation_of_alignment (hS.vertical hG) hF hA
    (measuredHamiltonVariation_of_compactSpatialShift hS hF hJ hP hπ)
  exact hp.canonical_horizontal H

end QG.Scalar.Integration

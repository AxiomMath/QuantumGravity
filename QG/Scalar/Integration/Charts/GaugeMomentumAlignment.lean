import QG.Scalar.Integration.Charts.GaugeMomentumGenerator
import QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
import QG.Scalar.Integration.Charts.ProperGaugeOffset
import QG.Scalar.Integration.Charts.GaugeOffsetMultipliers
import QG.Scalar.Integration.Charts.ProperGaugeScalarMomentum

/-! Subtract the artificial coordinate-time offset from the physical
gravitational momentum variation. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange ProperGauge
open QG.Scalar.Geometry.Gauge
  (jacobian pullMetric matrixOf_apply coordinate coordinate_apply linear_expansion)

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G : ConstrainedFamily c Z u old new p}

/-- Coordinate lapse and shift restricted to a full spatial time slice. -/
def sliceCoordinateMultipliers (A : Development) (t : ℝ) : Potentials :=
  ⟨fun y => lapseOf (A.1 (t,y)), fun i y => shiftOf (A.1 (t,y)) i⟩

theorem gaugeBase_multipliers_smooth (hG : GaugeVariation G) (r : Space3) :
    let m := sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1
    ContDiffAt ℝ 2 m.u r ∧ ∀ i, DifferentiableAt ℝ (m.Y i) r := by
  let q := basePoint u p r
  have ho := baseOverlap G
  have hR := admDevelopment_regular ho.newOpen ho.moved (basePoint_mem hG r)
  have hi : ContDiffAt ℝ 2 (basePoint u p) r := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨hR.lapse.comp r hi, fun i => (hR.shift i).differentiableAt (by decide) |>.comp r
    (hi.differentiableAt (by decide))⟩

/-- Momentum differentiated along the actual moving slice with an added
coordinate time offset has one physical rate and one base time rate. -/
theorem gaugeMomentumOffset_curve_deriv (hG : GaugeVariation G) (s : ℝ)
    (r : Space3) (i j : Axis) :
    let m₀ := sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1
    HasDerivAt (fun a => densitized c (pullback (G.changes a) (G.developments a)).1
      (gaugeMomentumOffsetPoint G s (a,r)) i j)
      (G.movedTangent.2.1 r i j + s * (sliceGenerator c (G.movedSlice 0) m₀).2.1 r i j) 0 := by
  dsimp only
  let t : ℝ → ℝ := fun a => (movedMark (G.changes a) (G.marks a)).1
  let I : ℝ × ℝ → ℝ × Four := fun v => (v.1,(t v.1 + v.2,r))
  let F := fun v : ℝ × ℝ => densitized c (pullback (G.changes v.1) (G.developments v.1)).1
    (I v).2 i j
  have t₀ : t 0 = (movedMark u p).1 := by simp [t, G.base.2.1, G.base.2.2]
  have hI : ContDiffAt ℝ 1 I (0,0) :=
    contDiffAt_fst.prodMk
      (((((movedMark_smoothAt (F := G) G.zero_mem 1).fst).comp (0,0) contDiffAt_fst).add
        contDiffAt_snd).prodMk contDiffAt_const)
  have hq : (I (0,0)).2 ∈ new := by simpa [I, t₀, basePoint] using basePoint_mem hG r
  have hF : DifferentiableAt ℝ F (0,0) :=
    ((movedDensitized_smoothAt (F := G) (q := I (0,0)) G.zero_mem hq 1 i j).comp
      (0,0) hI).differentiableAt_one
  let L := fderiv ℝ F (0,0)
  have hF' : HasFDerivAt F L (0,0) := hF.hasFDerivAt
  have ha : HasDerivAt (fun a : ℝ => (a,(0 : ℝ))) (1,0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hb : HasDerivAt (fun b : ℝ => ((0 : ℝ),b)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hs : HasDerivAt (fun a : ℝ => (a,s*a)) (1,s) 0 := by
    simpa only [mul_one, id_eq] using
      (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).const_mul s)
  have hBase := (gaugeBaseMomentum_evolution hG r i j).comp_of_eq 0
    ((hasDerivAt_id 0).const_add (movedMark u p).1) (add_zero _).symm
  have hEqA : L (1,0) = G.movedTangent.2.1 r i j := by
    have hd : HasDerivAt (fun a => F (a,0)) (L (1,0)) 0 :=
      hF'.comp_hasDerivAt_of_eq 0 ha rfl
    have h := hd.deriv
    simpa only [F, I, Function.comp_def, add_zero, ConstrainedFamily.movedTangent,
      ConstrainedFamily.movedSlice, sliceDerivative, sliceData, QG.Canonical.Lab.sliceMomentum, Matrix.of_apply, t]
      using h.symm
  have hEqB : L (0,1) =
      (sliceGenerator c (G.movedSlice 0) (sliceCoordinateMultipliers
        (pullback u Z) (movedMark u p).1)).2.1 r i j := by
    have hd : HasDerivAt (fun b => F (0,b)) (L (0,1)) 0 :=
      hF'.comp_hasDerivAt_of_eq 0 hb rfl
    apply hd.unique
    simpa only [F, I, Function.comp_def, t₀, G.base.1, G.base.2.1, id_eq, mul_one,
      sliceCoordinateMultipliers] using hBase
  have hs' := hF'.comp_hasDerivAt_of_eq 0 hs
    (show ((0,0) : ℝ × ℝ) = (0,s * 0) by simp)
  have hSplit : ((1,s) : ℝ × ℝ) = (1,0) + s • (0,1) := by simp
  rw [hSplit, map_add, map_smul, hEqA, hEqB] at hs'
  exact hs'

/-- The offset ADM equation and the base ADM equation determine the actual
physical momentum rate once the spatial germs and multipliers are identified. -/
theorem gaugeMomentum_from_offset (hG : GaugeVariation G) (s : ℝ) (r : Space3)
    {A : Development} {O : Set Four} (hO : IsOpen O) (hA : RegularOn A O)
    (hIn : ((0 : ℝ),r) ∈ O) (hSolve : fieldEq c A.1 A.2 (0,r) = 0)
    (hAmetric : A.1 =ᶠ[𝓝 ((0 : ℝ),r)] pullMetric (gaugeMomentumOffsetOriginal G s) Z.1)
    (hTime : 0 < jacobian (gaugeMomentumOffsetRelative G s 0) (0,r) 0 0)
    (hh : (sliceData c A 0).1 =ᶠ[𝓝 r] (G.movedSlice 0).1)
    (hφ : (sliceData c A 0).2.2.1 =ᶠ[𝓝 r] (G.movedSlice 0).2.2.1)
    (hπ : (sliceData c A 0).2.2.2 =ᶠ[𝓝 r] (G.movedSlice 0).2.2.2)
    (hN : (sliceCoordinateMultipliers A 0).u =ᶠ[𝓝 r]
      G.smearing.u + s • (sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1).u)
    (hY : ∀ i, (sliceCoordinateMultipliers A 0).Y i =ᶠ[𝓝 r]
      (G.smearing.Y + s • (sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1).Y) i)
    (i j : Axis) :
    G.movedTangent.2.1 r i j = (sliceGenerator c (G.movedSlice 0) G.smearing).2.1 r i j := by
  let m₀ := sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1
  let mS : Potentials := ⟨s • m₀.u, s • m₀.Y⟩
  let B := G.movedSlice 0
  have hP : (sliceData c A 0).2.1 =ᶠ[𝓝 r] B.2.1 :=
    gaugeMomentumOffset_momentum_slice_zero hG s r hO hA hIn hAmetric hTime
  have hC := sliceScalarResidual_congr_at c hh hP hφ hπ
  rw [(hG.toSliceVariation.constrained.self_of_nhds r).1] at hC
  have hE := admDevelopment_momentum_evolution c hO hA hIn hSolve
    (fun a b =>
      (gaugeMomentumOffset_densitized_smoothAt hG s r hO hA hIn hAmetric hTime 1 a b).differentiableAt_one)
    hC i j
  have hNear : Tendsto (fun a : ℝ => (a,r)) (𝓝 0) (𝓝 ((0 : ℝ),r)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hD := (gaugeMomentumOffset_curve_deriv hG s r i j).congr_of_eventuallyEq
    ((hNear.eventually (gaugeMomentumOffset_densitized hG s r hO hA hIn hAmetric hTime)).mono
      fun _ he => congrArg (fun M : Mat3 => M i j) he)
  have hEq := hD.unique hE
  change _ = (sliceGenerator c (sliceData c A 0) (sliceCoordinateMultipliers A 0)).2.1 r i j at hEq
  rw [sliceGenerator_momentum_congr_at (n := ⟨G.smearing.u + mS.u, G.smearing.Y + mS.Y⟩)
    c hh hP hφ hπ hN hY] at hEq
  have hm₀ := gaugeBase_multipliers_smooth hG r
  have hAdd := sliceGenerator_momentum_add_at c B G.smearing mS r
    (((gaugeSmearing_smooth hG 2).1).contDiffAt) (hm₀.1.const_smul s)
    (fun k => ((gaugeSmearing_smooth hG 1).2 k).differentiable one_ne_zero r)
    (fun k => (hm₀.2 k).const_smul s)
  change _ = (sliceGenerator c B ⟨G.smearing.u + mS.u, G.smearing.Y + mS.Y⟩).2.1 r i j at hEq
  rw [hAdd, sliceGenerator_momentum_scale_at] at hEq
  exact add_right_cancel hEq


private theorem gaugeOffset_jacobian_columns (hG : GaugeVariation G) (s : ℝ) (r : Space3)
    (i : Index) (j : Axis) :
    jacobian (offsetChart G s) (0,r) i j.succ = (Pi.single j.succ 1 : Form4) i := by
  change QG.Scalar.Geometry.Gauge.matrixOf (fderiv ℝ (offsetChart G s) (0,r)) i j.succ = _
  rw [matrixOf_apply, show unit4 j.succ = (0,axis j) from rfl, offsetChart_fderiv_spatial hG]
  rw [← show unit4 j.succ = (0,axis j) from rfl]
  simpa [matrixOf_apply, Matrix.one_apply, Pi.single_apply] using
    congrFun (congrFun QG.Scalar.Geometry.Gauge.matrixOf_id i) j.succ

private theorem gaugeOffset_jacobian_time (hG : GaugeVariation G) (s : ℝ) (r : Space3) :
    jacobian (offsetChart G s) (0,r) 0 0 = s + (gaugeVelocity G r).1 := by
  rw [← gaugeOffsetJacobian_det (gaugeOffset_jacobian_columns hG s r), offsetChart_jacobian_det hG]

private theorem gaugeOffset_jacobian_speed (hG : GaugeVariation G) (s : ℝ) (r : Space3) (i : Axis) :
    jacobian (offsetChart G s) (0,r) i.succ 0 = (gaugeVelocity G r).2 i := by
  change QG.Scalar.Geometry.Gauge.matrixOf (fderiv ℝ (offsetChart G s) (0,r)) i.succ 0 = _
  rw [matrixOf_apply, show unit4 (0 : Index) = (1,0) from rfl, offsetChart_fderiv_time hG]
  change (gaugeVelocity G r).2 i + 0 = _
  exact add_zero _

private theorem gaugeOffset_scalar_germ (hG : GaugeVariation G) (s : ℝ) (r : Space3)
    (hs : 0 < s + (gaugeVelocity G r).1) :
    scalarPi (offsetDevelopment G s) (0,r) = scalarPi (pullback u Z) (basePoint u p r) := by
  let A := offsetDevelopment G s
  let K := pullback u Z
  let J := jacobian (offsetChart G s) (0,r)
  have ho := baseOverlap G
  have hq := basePoint_mem hG r
  have hSig := ho.moved.signature _ hq
  have hMetric : A.1 (0,r) = Jᵀ * K.1 (basePoint u p r) * J := by
    change pullMetric (offsetChart G s) K.1 (0,r) = _
    rw [pullMetric, offsetChart_zero hG]
  have hf := (offsetChart_smooth hG s r 1).differentiableAt_one
  have hg : DifferentiableAt ℝ K.2 (offsetChart G s (0,r)) := by
    rw [offsetChart_zero hG]
    exact ((ho.moved.scalar 1).contDiffAt (ho.newOpen.mem_nhds hq)).differentiableAt_one
  have hScalar : (fun i => d4 A.2 i (0,r)) = Jᵀ *ᵥ (fun i => d4 K.2 i (basePoint u p r)) := by
    funext i
    change fderiv ℝ (K.2 ∘ offsetChart G s) (0,r) (unit4 i) = _
    rw [fderiv_comp _ hg hf]
    change fderiv ℝ K.2 (offsetChart G s (0,r)) (fderiv ℝ (offsetChart G s) (0,r) (unit4 i)) = _
    rw [linear_expansion, offsetChart_zero hG]
    simp only [J, jacobian, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      matrixOf_apply, d4, smul_eq_mul]
  have hTime : 0 < jacobian (offsetChart G s) (0,r) 0 0 := by
    rwa [gaugeOffset_jacobian_time hG]
  exact gaugeOffset_pullback_scalarPi (gaugeOffset_jacobian_columns hG s r)
    hTime hSig.1 hSig.2.1 hSig.2.2 hMetric hScalar

private theorem gaugeOffset_multipliers (hG : GaugeVariation G) (s : ℝ) (r : Space3)
    (hs : 0 < s + (gaugeVelocity G r).1) :
    let m₀ := sliceCoordinateMultipliers (pullback u Z) (movedMark u p).1
    let m := sliceCoordinateMultipliers (offsetDevelopment G s) 0
    m.u r = (G.smearing.u + s • m₀.u) r ∧
      ∀ i, m.Y i r = (G.smearing.Y + s • m₀.Y) i r := by
  dsimp only
  let K := pullback u Z
  have hPos := ((baseOverlap G).moved.signature _ (basePoint_mem hG r)).2.1
  have hTime : 0 < jacobian (offsetChart G s) (0,r) 0 0 := by
    rwa [gaugeOffset_jacobian_time hG]
  have h := gaugeOffset_pullMetric_adm (g := K.1 (basePoint u p r))
    (gaugeOffset_jacobian_columns hG s r) hTime hPos
  dsimp only at h
  have hEq : (offsetDevelopment G s).1 (0,r) =
      (jacobian (offsetChart G s) (0,r))ᵀ * K.1 (basePoint u p r) * jacobian (offsetChart G s) (0,r) := by
    change pullMetric (offsetChart G s) K.1 (0,r) = _
    rw [pullMetric, offsetChart_zero hG]
  constructor
  · change lapseOf ((offsetDevelopment G s).1 (0,r)) = _
    rw [hEq, h.2.1, gaugeOffset_jacobian_time hG]
    simp only [Pi.add_apply, Pi.smul_apply, smearing_lapse hG, sliceCoordinateMultipliers, smul_eq_mul, basePoint, K]
    ring
  · intro i
    change shiftOf ((offsetDevelopment G s).1 (0,r)) i = _
    rw [hEq, h.2.2, gaugeOffset_jacobian_time hG, gaugeOffset_jacobian_speed hG]
    simp only [Pi.add_apply, Pi.smul_apply, smearing_shift hG, sliceCoordinateMultipliers, smul_eq_mul, basePoint, K]
    ring

/-- The spatial Ricci equation determines the actual gravitational
momentum of an arbitrary regular marked gauge variation. -/
theorem gaugeGravitationalMomentum_alignment (hG : GaugeVariation G) :
    G.movedTangent.2.1 = (sliceGenerator c (G.movedSlice 0) G.smearing).2.1 := by
  funext r
  ext i j
  let s : ℝ := 1 - (gaugeVelocity G r).1
  have hs : 0 < s + (gaugeVelocity G r).1 := by dsimp [s]; linarith
  obtain ⟨O, hO, hIn, _, _, _, hA, hSolve⟩ := offsetDevelopment_local hG s r hs
  have he : gaugeMomentumOffsetRelative G s 0 = offsetChart G s := by
    funext q
    change (G.changes 0).symm (G.changes q.1 (gaugeMomentumOffsetPoint G s q)) =
      u.symm (G.changes q.1 (gaugeMomentumOffsetPoint G s q))
    rw [G.base.2.1]
  have hAmetric := gaugeMomentumOffset_base_metric hG s r
  rw [he] at hAmetric
  have hTime : 0 < jacobian (gaugeMomentumOffsetRelative G s 0) (0,r) 0 0 := by
    rw [he, gaugeOffset_jacobian_time hG]
    exact hs
  have hNear : ∀ᶠ y in 𝓝 r, 0 < s + (gaugeVelocity G y).1 :=
    (continuousAt_const.add ((gaugeVelocity_differentiable hG r).continuousAt.fst)).eventually
      (Ioi_mem_nhds hs)
  have hh : (sliceData c (offsetDevelopment G s) 0).1 = (G.movedSlice 0).1 := by
    funext y
    rw [G.movedSlice_zero]
    exact offsetDevelopment_spatialBlock_zero hG s y
  have hφ : (sliceData c (offsetDevelopment G s) 0).2.2.1 = (G.movedSlice 0).2.2.1 := by
    funext y
    rw [G.movedSlice_zero]
    change (pullback u Z).2 (offsetChart G s (0,y)) = _
    rw [offsetChart_zero hG]
    rfl
  have hπ : (sliceData c (offsetDevelopment G s) 0).2.2.2 =ᶠ[𝓝 r] (G.movedSlice 0).2.2.2 := by
    rw [G.movedSlice_zero]
    exact hNear.mono fun y hy => gaugeOffset_scalar_germ hG s y hy
  exact gaugeMomentum_from_offset hG s r hO hA hIn (hSolve _ hIn) hAmetric hTime
    hh.eventuallyEq hφ.eventuallyEq hπ
    (hNear.mono fun y hy => (gaugeOffset_multipliers hG s y hy).1)
    (fun k => hNear.mono fun y hy => (gaugeOffset_multipliers hG s y hy).2 k) i j

/-- The ADM generator gives all four slots of the actual marked gauge tangent. -/
theorem gaugeGeneratorAlignment (hG : GaugeVariation G) : GaugeGeneratorAlignment G :=
  (gaugeGeneratorAlignment_iff_gravitationalMomentum hG).2 (gaugeGravitationalMomentum_alignment hG)

end QG.Scalar.Integration

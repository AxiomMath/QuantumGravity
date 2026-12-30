import QG.Scalar.Integration.Charts.CurrentMarkLie
import QG.Scalar.Integration.Charts.CompensatedSpatialCurrent

/-! Conservation on the original mark-translated lines and transport of their current. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge
open private originalMarkTranslation_derivative from QG.Scalar.Integration.Charts.FrozenMarkedDevelopment
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper
open private frozenMarkRate from QG.Scalar.Integration.Charts.FrozenCurrentTransport
open private parameterRate_smooth from QG.Scalar.Integration.Charts.HomogeneousSliceCurrent

set_option autoImplicit false

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four}

/-- Use each development's own original mark time with the original
coordinate columns. -/
def originalMarkedDevelopment (F : ConstrainedFamily c Z u old new p) (a : ℝ) : Development :=
  ((F.developments a).1 ∘ originalMarkTranslation F a,
    (F.developments a).2 ∘ originalMarkTranslation F a)

@[simp] theorem originalMarkedDevelopment_zero (F : ConstrainedFamily c Z u old new p) :
    originalMarkedDevelopment F 0 = Z := by
  simp [originalMarkedDevelopment, F.base.1]

/-- The marked line solves the original equations on the open set where its
translated arguments belong to the original solution domain. -/
theorem originalMarkedDevelopment_regularFamily (F : ConstrainedFamily c Z u old new p) :
    let A := originalMarkedDevelopment F
    ∃ O : Set (ℝ × Four), IsOpen O ∧ MapsTo (fun q : Four => ((0 : ℝ),q)) old O ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).1 z.2 i j) O) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).2 z.2) O ∧
      (∀ z ∈ O, ((A z.1).1 z.2).IsSymm) ∧
      (∀ z ∈ O, ((A z.1).1 z.2).det ≠ 0) ∧
      ∀ z ∈ O, fieldEq c (A z.1).1 (A z.1).2 z.2 = 0 := by
  let A := originalMarkedDevelopment F
  let Y (z : ℝ × Four) := originalMarkTranslation F z.1 z.2
  let I := F.domain ×ˢ (univ : Set Four)
  let O := I ∩ Y ⁻¹' old
  have hOld := (ProperGauge.baseOverlap F).oldOpen
  have hY {z : ℝ × Four} (hd : z.1 ∈ F.domain) (n : ℕ) : ContDiffAt ℝ n Y z := by
    have hMark := (F.markSmooth n).contDiffAt (F.domainOpen.mem_nhds hd)
    exact (contDiffAt_snd.fst.add (((hMark.fst.comp z contDiffAt_fst).sub contDiffAt_const))).prodMk
      contDiffAt_snd.snd
  have hYc : ContinuousOn Y I := fun _ hz => (hY hz.1 0).continuousAt.continuousWithinAt
  have hO : IsOpen O := hYc.isOpen_inter_preimage (F.domainOpen.prod isOpen_univ) hOld
  have hBase : MapsTo (fun q : Four => ((0 : ℝ),q)) old O :=
    fun q hq => ⟨⟨F.zero_mem, mem_univ _⟩, by simpa [Y] using hq⟩
  have hMap (n : ℕ) : ContDiffOn ℝ n (fun z : ℝ × Four => (z.1,Y z)) O :=
    fun z hz => (contDiffAt_fst.prodMk (hY hz.1.1 n)).contDiffWithinAt
  have hMaps : MapsTo (fun z : ℝ × Four => (z.1,Y z)) O (F.domain ×ˢ old) :=
    fun _ hz => ⟨hz.1.1, hz.2⟩
  have hSig (z : ℝ × Four) (hz : z ∈ O) :=
    (F.overlap z.1 hz.1.1).2.original.signature (Y z) hz.2
  refine ⟨O, hO, hBase, fun i j => ?_, ?_, fun z hz => (hSig z hz).1,
    fun z hz => (hSig z hz).2.2.ne, ?_⟩
  · exact contDiffOn_infty.mpr fun n => (F.metricSmooth i j n).comp (hMap n) hMaps
  · exact contDiffOn_infty.mpr fun n => (F.scalarSmooth n).comp (hMap n) hMaps
  · intro z hz
    let τ := originalMarkTranslation F z.1
    let D := F.developments z.1
    let U := τ ⁻¹' old
    have hReg := (F.overlap z.1 hz.1.1).2
    have hτ (n : ℕ) : ContDiff ℝ n τ :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hOpen : IsOpen U := (hτ 0).continuous.isOpen_preimage old hOld
    have hJ (x : Four) : jacobian τ x = 1 := by
      rw [jacobian, (originalMarkTranslation_derivative F z.1 x).fderiv, matrixOf_id]
    have hM : ContDiffOn ℝ 2 D.1 old := by
      intro x hx
      exact (Geometry.ADM.contDiffAt_metric_iff.mpr fun i j =>
        (hReg.original.metric i j 2).contDiffAt (hOld.mem_nhds hx)).contDiffWithinAt
    have hCov := Geometry.fieldEq_pullback_on (c := c) (u := τ) hOpen hOld
      (show z.2 ∈ U from hz.2) (show τ z.2 ∈ old from hz.2) (hτ 3).contDiffOn
      hM (hReg.original.scalar 2) (fun x hx => (hReg.original.signature x hx).1.eq)
      (by simp [hJ]) (isUnit_iff_ne_zero.mpr (hSig z hz).2.2.ne)
      (hReg.constrained _ hz.2)
    have he : (A z.1).1 =ᶠ[𝓝 z.2] pullMetric τ D.1 :=
      Eventually.of_forall fun x => by simp [A, originalMarkedDevelopment, D, τ, pullMetric, hJ]
    rw [fieldEq_germ c he (EventuallyEq.rfl : (A z.1).2 =ᶠ[𝓝 z.2] D.2 ∘ τ)]
    exact hCov

/-- The original mark-translated rate is a homogeneous Einstein--scalar
variation on the original open domain. -/
theorem originalMarkedDevelopment_homogeneous (F : ConstrainedFamily c Z u old new p)
    {q : Four} (hq : q ∈ old) :
    let U := developmentParameterRate (originalMarkedDevelopment F)
    (covariantEulerVariation c Z.1 Z.2 U).1 q = 0 ∧
      (covariantEulerVariation c Z.1 Z.2 U).2 q = 0 := by
  obtain ⟨O, hO, hBase, hg, hφ, _, hDet, hEq⟩ := originalMarkedDevelopment_regularFamily F
  have hRate := covariantEulerVariation_developmentParameterRate (c := c) hO hg hφ hDet hEq (hBase hq)
  simpa only [originalMarkedDevelopment_zero] using hRate

theorem originalMarkedRate_regular (F : ConstrainedFamily c Z u old new p) :
    SmoothSpatialCurrentDirection (developmentParameterRate (originalMarkedDevelopment F)) old := by
  obtain ⟨O, hO, hBase, hg, hφ, hSym, _, _⟩ := originalMarkedDevelopment_regularFamily F
  refine ⟨fun i j => parameterRate_smooth hO (hg i j) hBase,
    parameterRate_smooth hO hφ hBase, fun q hq => ?_⟩
  have hn : ∀ᶠ a : ℝ in 𝓝 0, (a,q) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (hO.mem_nhds (hBase hq))
  apply Matrix.ext
  intro i j
  exact Filter.EventuallyEq.deriv_eq (hn.mono fun a ha => (hSym (a,q) ha).apply i j)

/-- Translating the original line adds its own mark speed times the
original coordinate-time derivative. -/
theorem originalMarkedRate_eq_add_time (F : ConstrainedFamily c Z u old new p)
    {q : Four} (hq : q ∈ old) :
    let V := developmentParameterRate F.developments
    let U := developmentParameterRate (originalMarkedDevelopment F)
    let D := coordinateTimeRate Z
    let m := deriv (fun a => (F.marks a).1) 0
    (∀ i j, U.1 q i j = V.1 q i j + m * D.1 q i j) ∧
    U.2 q = V.2 q + m * D.2 q := by
  intro V U D m
  have hO := ProperGauge.baseOverlap F
  have hn := (F.domainOpen.prod hO.oldOpen).mem_nhds
    (show ((0 : ℝ),q) ∈ F.domain ×ˢ old from ⟨F.zero_mem,hq⟩)
  constructor
  · intro i j
    have hf := ((F.metricSmooth i j 1).contDiffAt hn).differentiableAt_one
    simpa only [originalMarkedDevelopment, developmentParameterRate, Function.comp_apply,
      coordinateTimeRate, Matrix.of_apply, F.base.1, U, V, D, m] using frozenMarkRate F hf
  · have hf := ((F.scalarSmooth 1).contDiffAt hn).differentiableAt_one
    simpa only [originalMarkedDevelopment, developmentParameterRate, Function.comp_apply,
      coordinateTimeRate, F.base.1, U, V, D, m] using frozenMarkRate F hf

/-- The scaled Lie variation of the central development along the relative
coordinate-time vector. -/
def markedTimeLieDirection (F : ConstrainedFamily c Z u old new p) : Source :=
  let K := pullback u Z
  let X := markTimeCorrection u
  (deriv (fun a => (F.marks a).1) 0) •
    (Null.lie K.1 X, fun q => fderiv ℝ K.2 q (X q))

/-- After subtracting the Lie variation, the central frozen rate is the
fixed-chart pullback of the original mark-translated rate. -/
theorem frozenMarkedRate_sub_lie_eq_pull (F : ConstrainedFamily c Z u old new p) :
    AgreesOn new
      (developmentParameterRate (frozenMarkedDevelopment F) - markedTimeLieDirection F)
      (pullback u (developmentParameterRate (originalMarkedDevelopment F))) := by
  let U := developmentParameterRate (frozenMarkedDevelopment F)
  let V := developmentParameterRate (originalMarkedDevelopment F)
  let W := developmentParameterRate F.developments
  let K := pullback u Z
  let D := coordinateTimeRate Z
  let m := deriv (fun a => (F.marks a).1) 0
  have hF := ProperGauge.baseOverlap F
  have hPull {q : Four} (hq : q ∈ new) :
      pullMetric u V.1 q = pullMetric u W.1 q + m • pullMetric u D.1 q := by
    have hRate := (originalMarkedRate_eq_add_time F (hF.maps hq)).1
    have he : V.1 (u q) = W.1 (u q) + m • D.1 (u q) := by
      ext i j
      exact hRate i j
    rw [pullMetric, he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  constructor
  · intro q hq
    have hRate := (frozenMarkedRate_eq_pull_add_lie F hq).1
    ext i j
    change U.1 q i j - m * Null.lie K.1 (markTimeCorrection u) q i j = (pullback u V).1 q i j
    rw [show (pullback u V).1 q = pullMetric u V.1 q from (pullMetric_eq _ _ _).symm,
      hPull hq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hRate,
      show (pullback u (coordinateTimeRate Z)).1 q = pullMetric u D.1 q from
        (pullMetric_eq _ _ _).symm]
    ring
  · intro q hq
    have hRate := (frozenMarkedRate_eq_pull_add_lie F hq).2
    have hOrig := (originalMarkedRate_eq_add_time F (hF.maps hq)).2
    change U.2 q - m * fderiv ℝ K.2 q (markTimeCorrection u q) = V.2 (u q)
    rw [hRate, hOrig]
    change W.2 (u q) + m * (D.2 (u q) + fderiv ℝ K.2 q (markTimeCorrection u q)) -
      m * fderiv ℝ K.2 q (markTimeCorrection u q) = W.2 (u q) + m * D.2 (u q)
    ring

/-- The two mark-translated original rates determine a conserved current in
the common original portion of the spacetime chart. -/
theorem originalMarkedCurrent_conserved {old' new' : Set Four}
    (F : ConstrainedFamily c Z u old new p) (T : ConstrainedFamily c Z u old' new' p) :
    let V := developmentParameterRate (originalMarkedDevelopment F)
    let W := developmentParameterRate (originalMarkedDevelopment T)
    let J := einsteinScalarLagrangeCurrent c Z.1 Z.2 V W
    (∀ a, ContDiffOn ℝ ∞ (J a) (old ∩ old')) ∧
      ∀ q ∈ old ∩ old', (∑ a, d4 (J a) a q) = 0 := by
  intro V W J
  have hF := ProperGauge.baseOverlap F
  have hT := ProperGauge.baseOverlap T
  have hO := hF.oldOpen.inter hT.oldOpen
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => Z.1 q i j) (old ∩ old') :=
    contDiffOn_infty.mpr fun n => (hF.original.metric i j n).mono inter_subset_left
  have hφ : ContDiffOn ℝ ∞ Z.2 (old ∩ old') :=
    contDiffOn_infty.mpr fun n => (hF.original.scalar n).mono inter_subset_left
  have hSig (q : Four) (hq : q ∈ old ∩ old') := hF.original.signature q hq.1
  obtain ⟨hV, hVφ, hVs⟩ := originalMarkedRate_regular F
  obtain ⟨hW, hWφ, hWs⟩ := originalMarkedRate_regular T
  have hVg (i j : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q i j) (old ∩ old') :=
    (hV i j).mono inter_subset_left
  have hWg (i j : Index) : ContDiffOn ℝ ∞ (fun q => W.1 q i j) (old ∩ old') :=
    (hW i j).mono inter_subset_right
  have hVφ' : ContDiffOn ℝ ∞ V.2 (old ∩ old') := hVφ.mono inter_subset_left
  have hWφ' : ContDiffOn ℝ ∞ W.2 (old ∩ old') := hWφ.mono inter_subset_right
  refine ⟨fun a => einsteinScalarLagrangeCurrent_smooth hO hg
    (fun q hq => (hSig q hq).2.2) hφ hVg hVφ' hWg hWφ' a, ?_⟩
  intro q hq
  have hE := einsteinScalar_euler_lagrange_at_solution (c := c) hO hg
    (fun z hz => (hSig z hz).1) (fun z hz => (hSig z hz).2.2) hφ
    hVg hVφ' (fun z hz => hVs z hz.1) hWg hWφ' (fun z hz => hWs z hz.2)
    hq (hF.constrained q hq.1)
  have hEv := originalMarkedDevelopment_homogeneous F hq.1
  have hEw := originalMarkedDevelopment_homogeneous T hq.2
  simpa [reciprocityPairDensity, contract, hEv.1, hEv.2, hEw.1, hEw.2, J, V, W] using hE.symm

private theorem smoothOn_d4 {S : Set Four} (hS : IsOpen S) {f : Function4}
    (hf : ContDiffOn ℝ ∞ f S) (i : Index) :
    ContDiffOn ℝ ∞ (d4 f i) S := by
  apply contDiffOn_infty.mpr
  intro n
  have hD : ContDiffOn ℝ n (fderiv ℝ f) S :=
    (contDiffOn_infty.mp hf (n + 1)).fderiv_of_isOpen hS (by norm_cast)
  exact hD.clm_apply contDiffOn_const

private theorem markedTimeLieDirection_regular (F : ConstrainedFamily c Z u old new p) :
    SmoothSpatialCurrentDirection (markedTimeLieDirection F) new := by
  let K := pullback u Z
  let X := markTimeCorrection u
  let m := deriv (fun a => (F.marks a).1) 0
  have hO := ProperGauge.baseOverlap F
  have hu := (F.overlap 0 F.zero_mem).1.toSmoothChange
  rw [F.base.2.1] at hu
  have hX := (markTimeCorrection_smooth hu).mono hO.newSubset
  have hXc (a : Index) : ContDiffOn ℝ ∞ (fun q => at4 (X q) a) new := by
    have hCoordinate : (fun q => at4 (X q) a) = coordinate a ∘ X :=
      funext fun q => (coordinate_apply a (X q)).symm
    rw [hCoordinate]
    exact (coordinate a).contDiff.comp_contDiffOn hX
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => K.1 q i j) new :=
    contDiffOn_infty.mpr (hO.moved.metric i j)
  have hφ : ContDiffOn ℝ ∞ K.2 new := contDiffOn_infty.mpr hO.moved.scalar
  have hSym {q : Four} (hq : q ∈ new) (i j : Index) : K.1 q j i = K.1 q i j :=
    (hO.moved.signature q hq).1.apply i j
  have hDSym {q : Four} (hq : q ∈ new) (i j k : Index) :
      d4 (fun x => K.1 x j i) k q = d4 (fun x => K.1 x i j) k q := by
    have he : (fun x => K.1 x j i) =ᶠ[𝓝 q] fun x => K.1 x i j := by
      filter_upwards [hO.newOpen.mem_nhds hq] with x hx
      exact hSym hx i j
    unfold d4
    rw [he.fderiv_eq]
  refine ⟨fun i j => ?_, ?_, fun q hq => ?_⟩
  · change ContDiffOn ℝ ∞ (fun q => m * Null.lie K.1 X q i j) new
    simp only [Null.lie, Matrix.of_apply]
    exact contDiffOn_const.mul (ContDiffOn.sum fun k _ =>
      (((hXc k).mul (smoothOn_d4 hO.newOpen (hg i j) k)).add
        ((hg k j).mul (smoothOn_d4 hO.newOpen (hXc k) i))).add
        ((hg i k).mul (smoothOn_d4 hO.newOpen (hXc k) j)))
  · have he (q : Four) : fderiv ℝ K.2 q (X q) =
        ∑ a, at4 (X q) a * d4 K.2 a q := linear_expansion (fderiv ℝ K.2 q) (X q)
    change ContDiffOn ℝ ∞ (fun q => m * fderiv ℝ K.2 q (X q)) new
    simp only [he]
    exact contDiffOn_const.mul (ContDiffOn.sum fun a _ => (hXc a).mul (smoothOn_d4 hO.newOpen hφ a))
  · ext i j
    change m * Null.lie K.1 X q j i = m * Null.lie K.1 X q i j
    simp only [Null.lie, Matrix.of_apply, hDSym hq i j]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSym hq i k, hSym hq k j]
    ring

open private lagrangeCurrent_sub_right from QG.Scalar.Integration.Charts.CompensatedSpatialCurrent
open private current_germ from QG.Scalar.Integration.Charts.CurrentCovariance

/-- The signed chart pullback accounts for the current with the two Lie
directions subtracted. The remaining local time density is the sum of the
two displayed mixed currents, each with its actual mark-speed Lie argument. -/
theorem frozenMarkedCurrent_time_eq_transport_add_lie {old' new' : Set Four}
    (F : ConstrainedFamily c Z u old new p) (T : ConstrainedFamily c Z u old' new' p)
    {q : Four} (hq : q ∈ new ∩ new') (hJ : 0 < (jacobian u q).det) :
    let K := pullback u Z
    let U := developmentParameterRate (frozenMarkedDevelopment F)
    let V := developmentParameterRate (frozenMarkedDevelopment T)
    let U₀ := developmentParameterRate (originalMarkedDevelopment F)
    let V₀ := developmentParameterRate (originalMarkedDevelopment T)
    let L := markedTimeLieDirection F
    let M := markedTimeLieDirection T
    einsteinScalarLagrangeCurrent c K.1 K.2 U V 0 q =
      ((jacobian u q).adjugate *ᵥ
          (fun a => einsteinScalarLagrangeCurrent c Z.1 Z.2 U₀ V₀ a (u q))) 0 +
        einsteinScalarLagrangeCurrent c K.1 K.2 U M 0 q +
        einsteinScalarLagrangeCurrent c K.1 K.2 L (V - M) 0 q := by
  intro K U V U₀ V₀ L M
  let O := new ∩ new'
  let S := old ∩ old'
  have hF := ProperGauge.baseOverlap F
  have hT := ProperGauge.baseOverlap T
  have hOpen : IsOpen O := hF.newOpen.inter hT.newOpen
  have hOrig : IsOpen S := hF.oldOpen.inter hT.oldOpen
  have hSmooth := (F.overlap 0 F.zero_mem).1.toSmoothChange
  rw [F.base.2.1] at hSmooth
  have hG : K.1 =ᶠ[𝓝 q] pullMetric u Z.1 :=
    Eventually.of_forall fun y => (pullMetric_eq u Z.1 y).symm
  have hVgerm {A B : Source} {P : Set Four} (hP : IsOpen P) (hQ : q ∈ P)
      (hEq : AgreesOn P A (pullback u B)) :
      A.1 =ᶠ[𝓝 q] pullMetric u B.1 ∧ A.2 =ᶠ[𝓝 q] B.2 ∘ u := by
    constructor
    · filter_upwards [hP.mem_nhds hQ] with y hy
      exact (hEq.1 hy).trans (pullMetric_eq u B.1 y).symm
    · filter_upwards [hP.mem_nhds hQ] with y hy
      exact hEq.2 hy
  have hU₀germ := hVgerm hF.newOpen hq.1 (frozenMarkedRate_sub_lie_eq_pull F)
  have hV₀germ := hVgerm hT.newOpen hq.2 (frozenMarkedRate_sub_lie_eq_pull T)
  obtain ⟨hU₀, hUφ, hUs⟩ := originalMarkedRate_regular F
  obtain ⟨hV₀, hVφ, hVs⟩ := originalMarkedRate_regular T
  have hTransport := (current_germ hG EventuallyEq.rfl hU₀germ hV₀germ).trans
    (einsteinScalarLagrangeCurrent_pullMetric_on c hOpen hOrig hq ⟨hF.maps hq.1,hT.maps hq.2⟩
      ((hSmooth.smooth 2).mono fun _ hz => hF.newSubset hz.1)
      ⟨fun i j n => (hF.original.metric i j n).mono inter_subset_left,
        fun n => (hF.original.scalar n).mono inter_subset_left, fun y hy => hF.original.signature y hy.1⟩
      (fun i j => (hU₀ i j).mono inter_subset_left) (fun i j => (hV₀ i j).mono inter_subset_right)
      (hUφ.mono inter_subset_left) (hVφ.mono inter_subset_right)
      (fun y hy => hUs y hy.1) (fun y hy => hVs y hy.2) hJ)
  have hAdj : (jacobian u q).det • (jacobian u q)⁻¹ = (jacobian u q).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
  have ht := congrFun hTransport 0
  rw [← Matrix.smul_mulVec, hAdj] at ht
  change einsteinScalarLagrangeCurrent c K.1 K.2 (U-L) (V-M) 0 q =
    ((jacobian u q).adjugate *ᵥ
      (fun a => einsteinScalarLagrangeCurrent c Z.1 Z.2 U₀ V₀ a (u q))) 0 at ht
  have hZ : RegularOn K O :=
    ⟨fun i j n => (hF.moved.metric i j n).mono inter_subset_left,
      fun n => (hF.moved.scalar n).mono inter_subset_left, fun y hy => hF.moved.signature y hy.1⟩
  have hMono {A : Source} {P : Set Four} (h : SmoothSpatialCurrentDirection A P)
      (ho : O ⊆ P) : SmoothSpatialCurrentDirection A O :=
    ⟨fun i j => (h.1 i j).mono ho, h.2.1.mono ho, fun y hy => h.2.2 y (ho hy)⟩
  have hU : SmoothSpatialCurrentDirection U O := hMono (frozenMarkedRate_regular F) inter_subset_left
  have hV : SmoothSpatialCurrentDirection V O := hMono (frozenMarkedRate_regular T) inter_subset_right
  have hL : SmoothSpatialCurrentDirection L O := hMono (markedTimeLieDirection_regular F) inter_subset_left
  have hM : SmoothSpatialCurrentDirection M O := hMono (markedTimeLieDirection_regular T) inter_subset_right
  have hVM : SmoothSpatialCurrentDirection (V-M) O :=
    ⟨fun i j => (hV.1 i j).sub (hM.1 i j), hV.2.1.sub hM.2.1,
      fun y hy => (hV.2.2 y hy).sub (hM.2.2 y hy)⟩
  have hSwap (a b : Source) : einsteinScalarLagrangeCurrent c K.1 K.2 a b 0 q =
      -einsteinScalarLagrangeCurrent c K.1 K.2 b a 0 q := by
    unfold einsteinScalarLagrangeCurrent
    ring
  have h₁ := lagrangeCurrent_sub_right hOpen hq hZ hVM hU hL c 0
  have h₂ := lagrangeCurrent_sub_right hOpen hq hZ hU hV hM c 0
  rw [hSwap (V-M) (U-L), hSwap (V-M) U, hSwap (V-M) L] at h₁
  linear_combination h₁ - h₂ + ht

end QG.Scalar.Integration

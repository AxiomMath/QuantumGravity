import QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

set_option maxHeartbeats 600000

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge QG.Scalar.Integration
open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private gaugeChartDevelopment gaugeOffsetChart gaugeOffsetMomentum_evolution regularGaugeChart
  affineGaugeChart_joint gaugeChart_momentum_smooth from QG.Scalar.Fields.Peierls.WaitGaugeOffsetLocal

/-- On any regular Einstein–scalar chart, the gravitational Legendre momentum
of the affine point changes differentiates to the ADM generator with the
normal and tangential components of the change on the fixed time slice. -/
theorem hasDerivAt_affineGauge_densitized {B : Development} {S : Set Four}
    (hS : IsOpen S) (hB : RegularOn B S) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X S) {t : ℝ} {r : Space3} (hr : (t,r) ∈ S)
    (c : Constants) (hEin : ∀ q ∈ S, fieldEq c B.1 B.2 q = 0)
    (hC : QG.Geometry.SpatialSimilarity.scalarResidual c
      (sliceFields c (sliceData c B t)) slicePotentials r = 0)
    (i j : Axis) :
    HasDerivAt (fun a => densitized c (pullMetric (affineGaugeMap X a) B.1) (t,r) i j)
      ((sliceGenerator c (sliceData c B t) (gaugeSmearingAt B X t)).2.1 r i j) 0 := by
  let p : Four := (t,r)
  let b : ℝ := 1 - (X p).1
  let A := gaugeChartDevelopment B (gaugeOffsetChart X t b)
  let F (a : ℝ) := gaugeChartDevelopment B (affineGaugeMap X a)
  let Y (a : ℝ) : Four := (t + b*a,r)
  have hb : 0 < b + (X p).1 := by dsimp [b]; linarith
  obtain ⟨U,hU,h0U,hMap,hSmooth,hUdet,hA,hOffset⟩ :=
    gaugeOffsetMomentum_evolution hS hB hX hr hb c hEin hC i j
  have hX₀ := (hX.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp)
  have hJ₀ : jacobian (affineGaugeMap X 0) p = 1 := by
    apply Matrix.ext
    intro a k
    rw [jacobian_affineGaugeMap hX₀, zero_mul, add_zero]
  have hg₀ : (F 0).1 p = B.1 p := by
    change (jacobian (affineGaugeMap X 0) p)ᵀ * B.1 (affineGaugeMap X 0 p) *
      jacobian (affineGaugeMap X 0) p = _
    rw [hJ₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, affineGaugeMap_zero]
  have hSig := hB.signature p hr
  obtain ⟨hg,hφ,hJ⟩ := affineGaugeChart_joint hS hB hX (z := (0,p)) hr
    (by simpa only [affineGaugeMap_zero] using hr)
  have hFsp : 0 < (spatialBlock ((F 0).1 p)).det :=
    hg₀.symm ▸ hSig.2.1.det_pos
  have hFdet : ((F 0).1 p).det < 0 := hg₀.symm ▸ hSig.2.2
  have hSmoothP := (admMomentum_smoothAt (c := c) (A := F) (q := (0,p))
    (n := 1) hg hφ hFsp hFdet).1 i j
  have hTime : HasDerivAt (fun a => densitized c B.1 (t+a,r) i j)
      ((sliceGenerator c (sliceData c B t) (sliceCoordinateMultipliers B t)).2.1 r i j) 0 := by
    have he := admDevelopment_momentum_evolution c hS hB hr (hEin _ hr)
      (gaugeChart_momentum_smooth hS hB hr c) hC i j
    have hd := he.comp_of_eq 0 ((hasDerivAt_id 0).const_add t) (add_zero t).symm
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun a => rfl)
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, densitized c A.1 (a,r) = densitized c (F a).1 (Y a) := by
    have hU₂ : ∀ᶠ a : ℝ in 𝓝 0, (a,r) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds h0U)
    let L (a : ℝ) := (a,Y a)
    have hL : Tendsto L (𝓝 0) (𝓝 (0,p)) := by
      have h : ContinuousAt (fun a : ℝ => (a,(t + b * a,r))) 0 :=
        (continuous_id.prodMk ((continuous_const.add
          (continuous_const.mul continuous_id)).prodMk continuous_const)).continuousAt
      simpa [L,Y,p] using h.tendsto
    have hS₂ : ∀ᶠ a in 𝓝 0, Y a ∈ S := hL.eventually
      (continuousAt_snd.eventually (hS.mem_nhds hr))
    have hJ₂ : ∀ᶠ a in 𝓝 0, 0 < (jacobian (affineGaugeMap X a) (Y a)).det :=
      hL.eventually ((continuous_id.matrix_det.continuousAt.comp hJ).eventually
        (Ioi_mem_nhds (by
          change 0 < (jacobian (affineGaugeMap X (0 : ℝ)) p).det
          rw [hJ₀, Matrix.det_one]
          exact one_pos)))
    have hH (u v : Axis) : ContinuousAt
        (fun z : ℝ × Four => spatialBlock ((F z.1).1 z.2) u v) (0,p) :=
      (hg 1 u.succ v.succ).continuousAt
    have hSym : ∀ᶠ z : ℝ × Four in 𝓝 (0,p), (spatialBlock ((F z.1).1 z.2)).IsSymm := by
      have hX' := hX.contDiffAt (hS.mem_nhds hr)
      have hF : ContinuousAt (fun z : ℝ × Four => affineGaugeMap X z.1 z.2) (0,p) :=
        continuousAt_snd.add (continuousAt_fst.smul (hX'.continuousAt.comp' (f := Prod.snd) continuousAt_snd))
      have hImgs : ∀ᶠ z : ℝ × Four in 𝓝 (0,p), affineGaugeMap X z.1 z.2 ∈ S :=
        hF.eventually (hS.mem_nhds (by simpa only [affineGaugeMap_zero] using hr))
      filter_upwards [hImgs] with z hz
      have hG : ((F z.1).1 z.2).IsSymm := by
        change (pullMetric (affineGaugeMap X z.1) B.1 z.2)ᵀ = pullMetric (affineGaugeMap X z.1) B.1 z.2
        simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
          (hB.signature _ hz).1.eq, Matrix.mul_assoc]
      exact hG.submatrix Fin.succ
    have hPos₂ := hL.eventually (posDef_of_eventually_symmetric hH hSym
      (hg₀.symm ▸ hSig.2.1))
    filter_upwards [hU₂,hS₂,hJ₂,hPos₂] with a ha hya hDet hPos
    let f := affineGaugeMap X a
    have hfs (n : ℕ) : ContDiffOn ℝ n f S := by
      have hXs : ContDiffOn ℝ (n : ℕ∞ω) X S := hX.of_le (by simp)
      exact contDiffOn_id.add ((contDiffOn_const (c := a)).smul hXs)
    let T := S ∩ f ⁻¹' S
    have hT : IsOpen T := (hfs 1).continuousOn.isOpen_inter_preimage hS hS
    have hEq : gaugeOffsetChart X t b (a,r) = f (Y a) := rfl
    have hImg : f (Y a) ∈ S := hEq ▸ hMap ha
    have hIn : Y a ∈ T := ⟨hya,hImg⟩
    obtain ⟨V,hV,hInV,hVT,hVdet,hFV⟩ := regularGaugeChart hS hT hB
      (fun n => (hfs n).mono inter_subset_left) (fun _ hz => hz.2) hIn hDet hPos
    exact densitized_eq_of_pullMetric_slice c hU hV hS hA hFV hB ha hInV (hMap ha)
      hImg hSmooth ((hfs 2).mono (hVT.trans inter_subset_left))
      (hUdet _ ha) (hVdet _ hInV) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ => rfl)
  let g (a : ℝ × ℝ) := densitized c (F a.1).1 (t + a.2,r) i j
  have hg' : DifferentiableAt ℝ g (0,0) := by
    let K (a : ℝ × ℝ) : ℝ × Four := (a.1,(t+a.2,r))
    have hK : ContDiffAt ℝ 1 K ((0,0) : ℝ × ℝ) :=
      contDiffAt_fst.prodMk ((contDiffAt_const.add contDiffAt_snd).prodMk contDiffAt_const)
    have hK₀ : K (0,0) = (0,p) := by simp [K,p]
    exact ((hK₀.symm ▸ hSmoothP).comp ((0,0) : ℝ × ℝ) hK).differentiableAt_one
  let D := fderiv ℝ g (0,0)
  have hD : HasFDerivAt g D (0,0) := hg'.hasFDerivAt
  have hT₀ : D (0,1) =
      (sliceGenerator c (sliceData c B t) (sliceCoordinateMultipliers B t)).2.1 r i j := by
    have hd := hD.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)) rfl
    have he : ∀ q, (F 0).1 q = B.1 q := by
      intro q
      have hχ : affineGaugeMap X 0 = id := funext (affineGaugeMap_zero X)
      change pullMetric (affineGaugeMap X 0) B.1 q = B.1 q
      rw [hχ, pullMetric]
      simp only [id_eq,jacobian,fderiv_id,matrixOf_id,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    have hd' : HasDerivAt (fun a => densitized c B.1 (t+a,r) i j) (D (0,1)) 0 := by
      change HasDerivAt (fun a => densitized c (F 0).1 (t+a,r) i j) (D (0,1)) 0 at hd
      rwa [funext he] at hd
    exact hd'.unique hTime
  have hOb : D (1,b) =
      (sliceGenerator c (sliceData c B t) (gaugeSmearingAt B X t)).2.1 r i j +
        b * (sliceGenerator c (sliceData c B t) (sliceCoordinateMultipliers B t)).2.1 r i j := by
    have hB : HasDerivAt (fun a : ℝ => (a,b*a)) (1,b) 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_mul b)
    have hd := hD.comp_hasDerivAt_of_eq 0 hB (by simp)
    have hd' : HasDerivAt (fun a => densitized c A.1 (a,r) i j) (D (1,b)) 0 :=
      hd.congr_of_eventuallyEq (hNear.mono fun a ha => (congrArg (fun P : Mat3 => P i j) ha))
    exact hd'.unique hOffset
  have hSplit : ((1,b) : ℝ × ℝ) = (1,0) + b • (0,1) := by simp
  rw [hSplit,map_add,map_smul,hT₀,smul_eq_mul] at hOb
  have hRate := add_right_cancel hOb
  have hd := hD.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl
  rw [hRate] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun a => by simp only [g,F,gaugeChartDevelopment,Function.comp_apply,id_eq,add_zero])

end QG.Scalar.Fields

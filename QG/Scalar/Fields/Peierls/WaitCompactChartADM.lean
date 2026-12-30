import QG.Scalar.Fields.Peierls.WaitCompactResidualJets
import QG.Scalar.Fields.Peierls.WaitCompactChartRay

/-! Compact integration for a strong chart ray with matching Legendre jets. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet
open private add coordinate coordinate_smooth from QG.Scalar.Fields.Peierls.WaitEulerParameterJets
open private sameTangent_congr from QG.Scalar.Fields.Peierls.WaitLegendreMomentum

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048

private abbrev Param := ℝ × ScalarModel.Four

private theorem continuous_integrable_of_vanishes_off {K : Set Space3} (hK : IsCompact K)
    {F : Space3 → ℝ} (hF : Continuous F) (hOff : ∀ r ∉ K, F r = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK (fun r hr => by
      by_contra h
      exact hr (hOff r h)))

/-- The matching momentum jets on a spacetime patch supply the compact
density comparison, including compact support and the integrability of
the actual kinetic, scalar, and shift tests on the strong chart ray. -/
theorem compactAuxiliaryADMFirstVariation_of_matching_chart_source (c : Constants)
    (y v : ℝ → Amp) (a w : ℝ → Auxiliary 2) (b : TestAux) (hb : compactAux b)
    (t : ℝ) (h : ℝ → ScalarModel.Four → Mat3) (N φ : ℝ → Function4) (V : ℝ → Axis → Function4)
    (W : ℝ → Source) {O : Set Param} (hO : IsOpen O) :
    let Y (s t : ℝ) := y t + s • v t
    let A (s t : ℝ) := a t + s • w t
    let L (s t : ℝ) := realizeAux (A s t)
    let z (s t : ℝ) := Energy.data (Y s t)
    let p (s t : ℝ) := Energy.potentials (L s t)
    let P (q : Param) := (z q.1 q.2.1).momentum c (p q.1 q.2.1) q.2.2
    let Q (q : Param) := tensorLegendreRate c (h q.1) (N q.1) (V q.1) q.2
    let π (q : Param) := scalarLegendreRate (h q.1) (N q.1) (V q.1) (φ q.1) q.2
    let R (s t : ℝ) (r : Space3) : Direction := ⟨Matrix.of (fun j k => d4 (fun q => h s q j k) 0 (t,r)),
      Matrix.of (fun j k => d4 (fun q => P (s,q) j k) 0 (t,r)),0,0⟩
    (∀ r, (0,(t,r)) ∈ O) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r, (s,(t,r)) ∈ O) →
    (∀ i j, ContDiffOn ℝ ∞ (fun q => h q.1 q.2 i j) O) →
    ContDiffOn ℝ ∞ (fun q => N q.1 q.2) O →
    (∀ i, ContDiffOn ℝ ∞ (fun q => V q.1 i q.2) O) →
    ContDiffOn ℝ ∞ (fun q => φ q.1 q.2) O →
    (∀ q ∈ O, (h q.1 q.2).PosDef ∧ 0 < N q.1 q.2) →
    (∀ s τ, τ ∈ Prod.fst '' (Prod.snd '' O) →
      (fun r => h s (τ,r)) = (z s τ).metric c (p s τ) ∧
      (fun r => N s (τ,r)) = 1 + (L s τ).2.1 ∧
      (∀ i, (fun r => V s i (τ,r)) = (L s τ).2.2 i) ∧
      (fun r => φ s (τ,r)) = (z s τ).phi) →
    (∀ i j, SameParameterTangent O (fun q => P q i j) (fun q => Q q i j)) →
    SameParameterTangent O (fun q => (z q.1 q.2.1).pi q.2.2) π →
    (∀ᶠ s : ℝ in 𝓝 0, SmoothEnergy (Y s t) ∧ Energy.RegularPoint c (Y s t) (L s t) ∧
      (∀ f ∈ auxFields (L s t), ∀ n : ℕ, ContDiff ℝ n f) ∧
      Energy.finite c (Y s t) 0 (L s t) ∧ TangentToGauge (R s t)) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r,
      (W s).1 (t,r) = sliceChartMetricTangent c (coordinates 2 (Y s t),A s t) (0,includeAux 2 b) r ∧
      (W s).2 (t,r) = 0) →
    let g (s : ℝ) := admMetric (h s) (N s) (V s)
    CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b g φ W t ∧
    (∀ {D : Space3 → ℝ},
      (∀ r, HasDerivAt (fun s => compactEulerPairDensity c g φ W t (s,r)) (D r) 0) →
      HasDerivAt (fun s => ∫ r, compactEulerPairDensity c g φ W t (s,r)) (∫ r, D r) 0) := by
  intro Y A L z p P Q π R hBase hNear hh hN hV hφ hPos hSlots hP hπ hReg hProbe g
  have hDate : t ∈ Prod.fst '' (Prod.snd '' O) := ⟨(t,0),⟨(0,(t,0)),hBase 0,rfl⟩,rfl⟩
  let e := testAux b
  let K := auxiliarySupport e
  have hK : IsCompact K := auxiliarySupport_compact hb
  let D (q : Param) := compactAuxiliaryDefectDensity c (z q.1 q.2.1) (p q.1 q.2.1)
    (1 + (L q.1 q.2.1).2.1) (L q.1 q.2.1).2.2 (R q.1 q.2.1) b q.2.2
  let E (q : Param) := compactAuxiliaryVelocityDensity c (z q.1 q.2.1) (p q.1 q.2.1)
    (1 + (L q.1 q.2.1).2.1) (L q.1 q.2.1).2.2 (R q.1 q.2.1) b q.2.2
  let G (q : Param) := compactAuxiliaryDefectDensity c
    (fieldsWithMomenta c (z q.1 q.2.1) (p q.1 q.2.1) (fun r => Q (q.1,(q.2.1,r)))
      (fun r => π (q.1,(q.2.1,r)))) (p q.1 q.2.1)
    (fun r => N q.1 (q.2.1,r)) (fun i r => V q.1 i (q.2.1,r))
    (fun r => ⟨0,Matrix.of (fun j k => d4 (fun x => Q (q.1,x) j k) 0 (q.2.1,r)),0,0⟩) b q.2.2
  have hAtDate (q : Param) (hq : q ∈ O) : q.2.1 ∈ Prod.fst '' (Prod.snd '' O) :=
    ⟨q.2,⟨q,hq,rfl⟩,rfl⟩
  have hMetric (q : Param) (hq : q ∈ O) :=
    (hSlots q.1 q.2.1 (hAtDate q hq)).1
  have hMetricAt (q : Param) (hq : q ∈ O) (i j : Axis) :
      (z q.1 q.2.1).metric c (p q.1 q.2.1) q.2.2 i j = h q.1 q.2 i j :=
    congrArg (fun f : Metric3 => f q.2.2 i j) (hMetric q hq).symm
  have hPhiAt (q : Param) (hq : q ∈ O) :
      (z q.1 q.2.1).phi q.2.2 = φ q.1 q.2 :=
    congrFun (hSlots q.1 q.2.1 (hAtDate q hq)).2.2.2.symm q.2.2
  have hD : SameParameterTangent O D G := by
    refine sameTangent_congr hO (sameTangent_compactDefectDensity c hO
      (z := z) (p := p) (N := fun q => N q.1 q.2) (V := fun j q => V q.1 j q.2)
      (Q := Q) (π := π) (R := R) b
      (fun i j => (hh i j).congr fun q hq => hMetricAt q hq i j)
      (hφ.congr hPhiAt) hN hV ?_ hP hπ (fun i j => coordinate hO (hP i j) 0)) ?_ (fun _ _ => rfl)
    · intro q hq
      change 0 < ((z q.1 q.2.1).metric c (p q.1 q.2.1) q.2.2).det
      rw [← hMetric q hq]
      exact (hPos q hq).1.det_pos
    · intro q hq
      obtain ⟨_,hL,hX,_⟩ := hSlots q.1 q.2.1 (hAtDate q hq)
      change D q = compactAuxiliaryDefectDensity c (z q.1 q.2.1) (p q.1 q.2.1)
        (fun r => N q.1 (q.2.1,r)) (fun i r => V q.1 i (q.2.1,r)) (R q.1 q.2.1) b q.2.2
      rw [hL,funext hX]
  have hE : SameParameterTangent O E (fun _ => 0) := by
    have hp (i j : Axis) : SameParameterTangent O (fun q => Q q i j) (fun q => P q i j) := by
      refine ⟨(hP i j).right,(hP i j).left,fun q hq => ((hP i j).base q hq).symm,?_⟩
      intro q hq
      obtain ⟨d,hLeft,hRight⟩ := (hP i j).rate q hq
      exact ⟨d,hRight,hLeft⟩
    refine sameTangent_congr hO (sameTangent_compactVelocityDensity_of_legendre c hO b
      (z := z) (p := p) (R := R) (N := fun q => N q.1 q.2) (V := fun j q => V q.1 j q.2)
      hh hN hV (fun q hq => (hPos q hq).1) (fun q hq => (hPos q hq).2.ne')
      (fun q hq => (hMetric q hq).symm) (fun _ _ _ _ => rfl) hp) ?_ (fun _ _ => rfl)
    intro q hq
    obtain ⟨_,hL,hX,_⟩ := hSlots q.1 q.2.1 (hAtDate q hq)
    change E q = compactAuxiliaryVelocityDensity c (z q.1 q.2.1) (p q.1 q.2.1)
      (fun r => N q.1 (q.2.1,r)) (fun i r => V q.1 i (q.2.1,r)) (R q.1 q.2.1) b q.2.2
    rw [hL,funext hX]
  have hF : SameParameterTangent O (fun q => D q + E q) G := by
    simpa only [add_zero] using add hD hE
  have hCut : ContDiff ℝ ∞ (fun sr : ℝ × Space3 => (sr.1,(t,sr.2)) : ℝ × Space3 → Param) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hRestrict {F : Param → ℝ} (hC : ContDiffOn ℝ ∞ F O) {s : ℝ} {r : Space3}
      (hq : (s,(t,r)) ∈ O) : ContDiffAt ℝ 1 (fun sr : ℝ × Space3 => F (sr.1,(t,sr.2))) (s,r) := by
    have hf : ContDiffAt ℝ ∞ F (s,(t,r)) := hC.contDiffAt (hO.mem_nhds hq)
    have hi : ContDiffAt ℝ ∞ (fun sr : ℝ × Space3 => (sr.1,(t,sr.2)) : ℝ × Space3 → Param) (s,r) :=
      hCut.contDiffAt
    exact (hf.comp (s,r) hi).of_le (by simp)
  have hSpatial {F : Param → ℝ} (hC : ContDiffOn ℝ ∞ F O) {s : ℝ} {r : Space3}
      (hq : (s,(t,r)) ∈ O) : ContDiffAt ℝ 1 (fun r => F (s,(t,r))) r :=
    (hRestrict hC hq).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hOff (s : ℝ) (r : Space3) (hr : r ∉ K) : D (s,(t,r)) = 0 ∧ E (s,(t,r)) = 0 :=
    compactAuxiliaryDensities_offSupport c (z s t) (p s t) _ _ (R s t) b hr
  have hOffG (s : ℝ) (r : Space3) (hr : r ∉ K) : G (s,(t,r)) = 0 :=
    (compactAuxiliaryDensities_offSupport c _ (p s t) _ _ _ b hr).1
  have hGeo : ∀ᶠ s : ℝ in 𝓝 0, (∀ r : Space3, RegularADM (h s) (N s) (V s) (t,r)) ∧
      (fun r => h s (t,r)) = spatialMetric c (Y s t) (L s t) ∧
      (fun r => N s (t,r)) = 1 + (L s t).2.1 ∧
      (∀ i, (fun r => V s i (t,r)) = (L s t).2.2 i) ∧
      (fun r => φ s (t,r)) = (z s t).phi ∧
      (∀ r : Space3, DifferentiableAt ℝ (φ s) (t,r)) ∧
      (∀ (r : Space3) (i j : Axis), ContDiffAt ℝ 1
        (fun q => tensorLegendreRate c (h s) (N s) (V s) q i j) (t,r)) ∧
      (∀ r, (W s).1 (t,r) = sliceChartMetricTangent c (coordinates 2 (Y s t),A s t)
        (0,includeAux 2 b) r) ∧ (∀ r : Space3, (W s).2 (t,r) = 0) := by
    filter_upwards [hNear,hProbe] with s hs hProbe
    obtain ⟨hH,hL,hX,hΨ⟩ := hSlots s t hDate
    have hCut4 {F : Param → ℝ} (hC : ContDiffOn ℝ ∞ F O) (r : Space3) :
        ContDiffAt ℝ ∞ (fun q => F (s,q)) (t,r) :=
      (hC.contDiffAt (hO.mem_nhds (hs r))).comp _ (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨fun r => ⟨fun i j => (hCut4 (hh i j) r).of_le (by simp), (hCut4 hN r).of_le (by simp),
        fun i => (hCut4 (hV i) r).of_le (by simp),?_⟩,
      hH.trans (Energy.metric_data ..),hL,hX,hΨ,
      fun r => (hCut4 hφ r).differentiableAt (by simp),
      fun r i j => (hCut4 (hP i j).right r).of_le (by simp),
      fun r => (hProbe r).1,fun r => (hProbe r).2⟩
    have hNd : ∀ᶠ q : ScalarModel.Four in 𝓝 (t,r), (s,q) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hO.mem_nhds (hs r))
    exact hNd.mono fun q hq => hPos (s,q) hq
  have hBasic : CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b g φ W t := by
    apply compactAuxiliaryADMFirstVariation_of_chartRay c (y t) (v t) (a t) (w t) b hb
      t h N φ V (fun s => R s t) W hK
    · filter_upwards [hNear,hReg] with s hs hReg
      obtain ⟨hy,hr,ha,hf,hGauge⟩ := hReg
      have hRs (i j : Axis) : ContDiffOn ℝ ∞ (fun q => (R q.1 q.2.1 q.2.2).metric i j) O :=
        coordinate_smooth hO (hh i j) 0
      have hRM : MatSmooth 1 (fun r => (R s t r).metric) :=
        fun i j => contDiff_iff_contDiffAt.mpr fun r => hSpatial (hRs i j) (hs r)
      have hSym (r : Space3) : (R s t r).metric.IsSymm := by
        apply Matrix.IsSymm.ext
        intro i j
        have hNd : ∀ᶠ r' : ScalarModel.Four in 𝓝 (t,r), (s,r') ∈ O :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually (hO.mem_nhds (hs r))
        have hEq : (fun q => h s q j i) =ᶠ[𝓝 (t,r)] (fun q => h s q i j) :=
          hNd.mono fun q hq => (isHermitian_iff_isSymm.mp (hPos (s,q) hq).1.1).apply i j
        exact congrArg (fun f : ScalarModel.Four →L[ℝ] ℝ => f (unit4 0)) hEq.fderiv_eq
      have hContR (i j : Axis) : Continuous (fun r => (R s t r).momentum i j) :=
        continuous_iff_continuousAt.mpr fun r =>
          (hSpatial (coordinate_smooth hO (hP i j).left 0) (hs r)).continuousAt
      have hLong (i j : Axis) : Continuous (fun r => longitudinalAt e.1.2 r i j) := by
        have hPart (i j : Axis) : Continuous (partialD (e.1.2 i) j) :=
          (partialD_smooth ((b.1.2 i).smooth 1) j : ContDiff ℝ 0 _).continuous
        change Continuous (fun r => partialD (e.1.2 j) i r + partialD (e.1.2 i) j r -
          (2 / 3 * kr i j) * ∑ k, partialD (e.1.2 k) k r)
        exact ((hPart j i).add (hPart i j)).sub (continuous_const.mul (continuous_finsetSum _ fun k _ => hPart k k))
      have hConf (i j : Axis) : Continuous (fun r => (e.1.1 r • (1 : Mat3)) i j) := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact (b.1.1.smooth 0).continuous.mul continuous_const
      have hKin : Integrable (fun r =>
          Hamiltonian.pairing (R s t r) ⟨e.1.1 r • (1 : Mat3),longitudinalAt e.1.2 r,0,0⟩) := by
        apply continuous_integrable_of_vanishes_off hK
        · simp only [Hamiltonian.pairing, dot3, mul_zero, add_zero, sub_zero]
          exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            (hRM i j).continuous.mul (hLong i j)).sub
            (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hContR i j).mul (hConf i j))
        · intro r hOff
          have hz (k : AuxiliarySlot) : auxiliarySlot e k =ᶠ[𝓝 r] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun h => hOff (mem_iUnion.mpr ⟨k,h⟩)
          have hu : e.1.1 r = 0 := (hz (false,none)).eq_of_nhds
          have hd (i j : Axis) : partialD (e.1.2 i) j r = 0 := by
            have he : e.1.2 i =ᶠ[𝓝 r] 0 := hz (false,some i)
            unfold partialD
            rw [he.fderiv_eq (𝕜 := ℝ)]
            exact congrFun (partialD_zero j) r
          simp [Hamiltonian.pairing, dot3, longitudinalAt, longitudinal, divergence, hu, hd]
      exact ⟨hy,hr,ha,hf,hRM,hSym,hGauge,hKin,
        continuous_integrable_of_vanishes_off hK
          (continuous_iff_continuousAt.mpr fun r => (hSpatial hD.left (hs r)).continuousAt)
          (fun r hr => (hOff s r hr).1),
        continuous_integrable_of_vanishes_off hK
          (continuous_iff_continuousAt.mpr fun r => (hSpatial hE.left (hs r)).continuousAt)
          (fun r hr => (hOff s r hr).2)⟩
    · exact hGeo
    · exact hNear.mono fun _ hs r => hRestrict hF.left (hs r)
    · exact hNear.mono fun _ hs r => hRestrict hF.right (hs r)
    · intro s r hr
      change D (s,(t,r)) + E (s,(t,r)) = 0
      rw [(hOff s r hr).1,(hOff s r hr).2,add_zero]
    · exact hOffG
    · exact fun r => hF.rate (t,r) (hBase r)
  refine ⟨hBasic,?_⟩
  intro D' hPoint
  have hEq : ∀ᶠ s : ℝ in 𝓝 0, ∀ r : Space3,
      compactEulerPairDensity c g φ W t (s,r) = -G (s,(t,r)) := by
    filter_upwards [hReg,hGeo] with s hs hd r
    obtain ⟨hReg,hH,hN,hX,hΨ,hΨd,hPd,hWm,hWs⟩ := hd
    have h := sliceChartEulerPair_eq_legendreDefects c hs.1 (A s t) b hReg hH hN hX hΨ hΨd hPd r
    change _ = -G (s,(t,r)) at h
    simp only [compactEulerPairDensity, hWm r, hWs r, mul_zero, add_zero]
    exact h
  have hRate (r : Space3) : HasDerivAt (fun s => G (s,(t,r))) (-(D' r)) 0 := by
    have hNeg := (hPoint r).neg
    exact hNeg.congr_of_eventuallyEq (hEq.mono fun s hs => by
      change G (s,(t,r)) = -compactEulerPairDensity c g φ W t (s,r)
      rw [hs r,neg_neg])
  have hInt := integral_joint_derivative hK
    (hNear.mono fun _ hs r => hRestrict hF.right (hs r)) hOffG hRate
  have hNeg := hInt.neg
  rw [integral_neg,neg_neg] at hNeg
  exact hNeg.congr_of_eventuallyEq (hEq.mono fun s hs => by
    change (∫ r, compactEulerPairDensity c g φ W t (s,r)) = -(∫ r, G (s,(t,r)))
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall hs))

/-- The homogeneous specialization of the compact comparison. -/
theorem compactAuxiliaryADMFirstVariation_of_matching_chart (c : Constants)
    (y v : ℝ → Amp) (a w : ℝ → Auxiliary 2) (b : TestAux) (hb : compactAux b)
    (t : ℝ) (h : ℝ → ScalarModel.Four → Mat3) (N φ : ℝ → Function4) (V : ℝ → Axis → Function4)
    (W : ℝ → Source) {O : Set Param} (hO : IsOpen O) :
    let Y (s t : ℝ) := y t + s • v t
    let A (s t : ℝ) := a t + s • w t
    let L (s t : ℝ) := realizeAux (A s t)
    let z (s t : ℝ) := Energy.data (Y s t)
    let p (s t : ℝ) := Energy.potentials (L s t)
    let P (q : Param) := (z q.1 q.2.1).momentum c (p q.1 q.2.1) q.2.2
    let Q (q : Param) := tensorLegendreRate c (h q.1) (N q.1) (V q.1) q.2
    let π (q : Param) := scalarLegendreRate (h q.1) (N q.1) (V q.1) (φ q.1) q.2
    let R (s t : ℝ) (r : Space3) : Direction := ⟨Matrix.of (fun j k => d4 (fun q => h s q j k) 0 (t,r)),
      Matrix.of (fun j k => d4 (fun q => P (s,q) j k) 0 (t,r)),0,0⟩
    (∀ r, (0,(t,r)) ∈ O) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r, (s,(t,r)) ∈ O) →
    (∀ i j, ContDiffOn ℝ ∞ (fun q => h q.1 q.2 i j) O) →
    ContDiffOn ℝ ∞ (fun q => N q.1 q.2) O →
    (∀ i, ContDiffOn ℝ ∞ (fun q => V q.1 i q.2) O) →
    ContDiffOn ℝ ∞ (fun q => φ q.1 q.2) O →
    (∀ q ∈ O, (h q.1 q.2).PosDef ∧ 0 < N q.1 q.2) →
    (∀ s τ, τ ∈ Prod.fst '' (Prod.snd '' O) →
      (fun r => h s (τ,r)) = (z s τ).metric c (p s τ) ∧
      (fun r => N s (τ,r)) = 1 + (L s τ).2.1 ∧
      (∀ i, (fun r => V s i (τ,r)) = (L s τ).2.2 i) ∧
      (fun r => φ s (τ,r)) = (z s τ).phi) →
    (∀ i j, SameParameterTangent O (fun q => P q i j) (fun q => Q q i j)) →
    SameParameterTangent O (fun q => (z q.1 q.2.1).pi q.2.2) π →
    (∀ᶠ s : ℝ in 𝓝 0, SmoothEnergy (Y s t) ∧ Energy.RegularPoint c (Y s t) (L s t) ∧
      (∀ f ∈ auxFields (L s t), ∀ n : ℕ, ContDiff ℝ n f) ∧
      Energy.finite c (Y s t) 0 (L s t) ∧ TangentToGauge (R s t)) →
    (∀ᶠ s : ℝ in 𝓝 0, ∀ r,
      (W s).1 (t,r) = sliceChartMetricTangent c (coordinates 2 (Y s t),A s t) (0,includeAux 2 b) r ∧
      (W s).2 (t,r) = 0) →
    let g (s : ℝ) := admMetric (h s) (N s) (V s)
    CompactAuxiliaryADMFirstVariation c (y t) (v t) (a t) (w t) b g φ W t ∧
    ((∀ r : Space3, HasDerivAt (fun s => compactEulerPairDensity c g φ W t (s,r)) 0 0) →
      HasDerivAt (fun s => ∫ r, compactEulerPairDensity c g φ W t (s,r)) 0 0) := by
  intro Y A L z p P Q π R hBase hNear hh hN hV hφ hPos hSlots hP hπ hReg hProbe g
  obtain ⟨hCmp,hEuler⟩ := compactAuxiliaryADMFirstVariation_of_matching_chart_source
    c y v a w b hb t h N φ V W hO hBase hNear hh hN hV hφ hPos hSlots hP hπ hReg hProbe
  refine ⟨hCmp,fun hD => ?_⟩
  simpa only [integral_zero] using hEuler (D := fun _ => 0) hD

end QG.Scalar.Fields

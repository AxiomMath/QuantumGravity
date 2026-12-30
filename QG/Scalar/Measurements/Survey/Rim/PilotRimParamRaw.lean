import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChart
import QG.Scalar.Measurements.Survey.Rim.PilotRimParamIntegral
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Fields.Peierls.WaitMarkedTangent

/-! The short flight bound for the actual ordered phase of a fixed rim axis. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry.DifferenceProof (normCongr)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Laboratory.PilotGrazingPhaseHessian QG.Scalar.Laboratory.PilotGrazingSecantExtension
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open QG.Scalar.Fields (energy_toAmp_ae)
open scoped Classical Topology ContDiff
open private tangent_inverse_agrees from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private candidateLine_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 6000000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimParam_raw (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > 0, ∀ {χ : Test} {hχ : Completion χ} {center : Param} {b : ℝ}
      (B : SeedBox e hχ b τ center), (∀ β ∈ closedBall center B.r,
        xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {H : Harmonics} {C₀ : ℝ}
      (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {M : ℝ}, 0 ≤ M → ∃ O : Set Param, IsOpen O ∧ (↑P.box : Set Param) ⊆ O ∧
    ∃ U ≥ (1:ℝ), ∀ {w : Field x} {L : ℝ} (a : Arm w L) (f : Label) {K : ℝ}, 0 ≤ K →
      (∀ t, a.axis t = amplitude c.hbar f) → 0 ≤ a.start → a.stop ≤ P.time →
      normAmp (amplitude c.hbar f) ≤ M →
      normAmp (energyData c f) ≤ M * Real.sqrt K →
      xNorm 1 (energyData c f) ≤ M * (K * Real.sqrt K) →
      let g := Canonical.Stations.phase S P a
      ∀ β ∈ O, DifferentiableAt ℝ g β ∧ DifferentiableAt ℝ (fderiv ℝ g) β ∧
        ‖fderiv ℝ (fderiv ℝ g) β‖ ≤ U * (K*a.stop + (K*a.stop)^2) * (∫ t, ‖a.h t‖)^2 := by
  obtain ⟨d,A,δ,cap,A₁,W,hδ,hWindow,hcap,hA₁,chart⟩ := pilotGrazingChart F hτ
  have hA := zero_le_one.trans W.bound
  have hℏ := c.quantum.le
  obtain ⟨R,hR,hSingleton⟩ := hF.singletons
  refine ⟨cap,hcap,?_⟩
  intro χ hχ center b B hSize H C₀ V I hI P M hM
  obtain ⟨O,hO,hOCover,hInside,hPos,hKernel,hCoord,hFlight,B₀,hB₀,V₀,hV₀,hRates⟩ :=
    chart B hSize
  let z := fun β => energyData c (seedLabel c χ β)
  let C₁ := c.hbar⁻¹ * ((2 * B₀ * A * M) * (A * M))
  let C₂ := Real.sqrt (Fintype.card Component) * (A * V₀ * A₁)
  let C₃ := c.hbar⁻¹ * ((B₀ * A * M) * (C₂ * M) + (B₀ * C₂ * M) * (A * M))
  let U := max 1 (max C₁ C₃)
  have hTime : P.time = τ/2 := rfl
  have hLabel (p : Param) (hp : p ∈ O) : energyData c (P.z p) = z p :=
    congrArg (energyData c) (B.label p (hInside hp))
  have singleton (p : Param) (hp : p ∈ O) (t : ℝ) (ht : t ∈ Icc 0 P.time) :
      TangentBound R (S [(P.z p,t)]) ∧
      ∀ v, AmpCore c v → (S [(P.z p,t)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (z p) v t) := by
    have hDate : P.time ∈ (B.D p).slab := by
      rw [B.slab,hTime]
      exact ⟨by linarith,half_lt_self hτ⟩
    obtain ⟨Q,hQ,_⟩ := hSingleton ((B.D p).regular.2.2.2.2.2.2.2 _ hDate)
    rw [uIcc_of_le P.future.1.le] at hQ
    obtain ⟨hBound,hDirect,hMatched⟩ := hQ t ht
    refine ⟨⟨hR,fun v hv => ?_⟩,fun v hv => ?_⟩
    · have hInv := tangent_inverse_agrees (fun z => hDirect _ (amplitude_valid c.quantum z)) hv
      exact ⟨(normCongr (hDirect v hv)).le.trans (hBound.2 v hv).1,
        (normCongr hInv).le.trans (hBound.2 v hv).2⟩
    · rw [← hLabel p hp]
      exact hMatched v hv
  refine ⟨O,hO,hOCover,U,le_max_left ..,?_⟩
  intro w L a f K hK hAxis hStart hStop hAmp hOrder₀ hOrder₁ g β hβ
  let J := a.stop
  let dates := Icc (0:ℝ) J
  let kernel (q : Param × DatePair) :=
    coordinates 0 (energyFlight F (z q.1) q.2.1 q.2.2 (energyData c f))
  let read (p : Param) (q : DatePair) := endpointRead c f (kernel (p,q.2,q.1))
  let Wt := orderedWeight a.h
  have hJ : 0 ≤ J := hStart.trans a.forward.le
  have dateSub : dates ⊆ Icc 0 P.time := Icc_subset_Icc_right hStop
  have dateSigned : dates ⊆ Ioo (-τ) τ := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr hτ).trans_le ht.1,
      ((dateSub ht).2.trans_eq hTime).trans_lt (half_lt_self hτ)⟩
  have powered (q : DatePair) (hq : Wt q ≠ 0) :
      q.2 < q.1 ∧ q.1 ∈ dates ∧ q.2 ∈ dates := by
    have ha (t : ℝ) (ht : a.h t ≠ 0) : t ∈ dates :=
      Icc_subset_Icc_left hStart (a.valid.2.1 (subset_tsupport _ ht))
    unfold Wt orderedWeight at hq
    split at hq
    · exact ⟨‹q.2 < q.1›,ha _ (left_ne_zero_of_mul hq),ha _ (right_ne_zero_of_mul hq)⟩
    · exact (hq rfl).elim
  have kSmooth : ContDiffOn ℝ ∞ kernel (O ×ˢ (Ioo (-τ) τ ×ˢ Ioo (-τ) τ)) :=
    W.kernel_smooth_family_on hδ hτ hWindow hO hKernel
      (seed_smooth_on c χ O hPos) (v := fun _ => energyData c f)
      ⟨fun _ _ => CarrierLabels.smoothLabels _ _, fun _ => contDiffOn_const⟩ hCoord 0
  have readout (q : DatePair) (hqt : q.1 ∈ dates) (hqs : q.2 ∈ dates) :
      EqOn (fun p => returnedSkew S P a p q) (fun p => read p q) O := by
    intro p hp
    obtain ⟨hSmooth,hEntrance,hSlab⟩ := hKernel p hp
    have hs := abs_lt.mpr (dateSigned hqs)
    have ht := abs_lt.mpr (dateSigned hqt)
    have hdist := abs_sub q.1 q.2
    have hx := literal_skew_readout F S (P := P) a p q (zₛ := f) (zₜ := f)
      (A := A) (A' := A) (D := F.time / δ) (D' := F.time / δ)
    simpa only [read, kernel, hLabel p hp] using
      (hx ((energy_toAmp_ae c f).trans (Eventually.of_forall (congrFun (hAxis _).symm)))
        (Eventually.of_forall (congrFun (hAxis _).symm))
        (by simpa only [hLabel p hp] using W.interval hδ hSmooth hEntrance)
        (by simpa only [hLabel p hp] using W.at_date hδ hSmooth hEntrance hWindow hSlab hs.le)
        (by linarith only [hs,ht,hdist,hWindow,hτ])
        (by linarith only [hs,ht,hdist,hWindow,hτ]) (by linarith only [hs,hWindow,hτ])
        (fun t ht v hv => by
          simp only [mem_insert_iff, mem_singleton_iff] at ht
          rcases ht with rfl | rfl
          · simpa only [hLabel p hp] using (singleton p hp _ (dateSub hqs)).2 v hv
          · simpa only [hLabel p hp] using (singleton p hp _ (dateSub hqt)).2 v hv))
  have smooth (q : DatePair) (hq : Wt q ≠ 0) :
      ContDiffOn ℝ 2 (fun β => returnedSkew S P a β q) O := by
    obtain ⟨_,ht,hs⟩ := powered q hq
    have hk := kSmooth.comp (f := fun p => (p,q.2,q.1))
      (contDiffOn_id.prodMk contDiffOn_const) (fun p hp => ⟨hp,dateSigned hs,dateSigned ht⟩)
    exact (((endpointRead c f).contDiff.comp_contDiffOn hk).of_le (by simp)).congr
      (fun p hp => readout q ht hs hp)
  have meas (p : Param) (hp : p ∈ O) :
      Measurable (fun q => Wt q • returnedSkew S P a p q) := by
    let E := dates ×ˢ dates
    have hr : ContinuousOn (read p) E := by
      let liftDate (q : DatePair) : Param × DatePair := (p,q.2,q.1)
      have hMap : Continuous liftDate :=
        continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
      have hMapOn : MapsTo liftDate E (O ×ˢ (Ioo (-τ) τ ×ˢ Ioo (-τ) τ)) :=
        fun q hq => ⟨hp,dateSigned hq.2,dateSigned hq.1⟩
      have hRead : ContinuousOn (kernel ∘ liftDate) E :=
        kSmooth.continuousOn.comp hMap.continuousOn hMapOn
      exact (endpointRead c f).continuous.comp_continuousOn hRead
    have hm := hr.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const
      (measurableSet_Icc.prod measurableSet_Icc)
    have hh := (a.valid.1 0).continuous.measurable
    have hW : Measurable Wt :=
      ((hh.comp measurable_fst).mul (hh.comp measurable_snd)).ite
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
    have heq : (fun q => Wt q • returnedSkew S P a p q) = Wt • E.piecewise (read p) (fun _ => 0) := by
      funext q
      change Wt q • returnedSkew S P a p q = Wt q • E.piecewise (read p) (fun _ => 0) q
      by_cases hq : Wt q = 0
      · simp [hq]
      · obtain ⟨_,ht,hs⟩ := powered q hq
        rw [Set.piecewise_eq_of_mem E _ _ ⟨ht,hs⟩]
        exact congrArg (Wt q • ·) (readout q ht hs hp)
    rw [heq]
    exact hW.smul hm
  let M₁ := c.hbar⁻¹ * (B₀ * A * M * (A * M)) * K * J
  let M₂ := U * (K*J + (K*J)^2)
  have hU : 0 ≤ U := zero_le_one.trans (le_max_left ..)
  have hFirst : C₁ ≤ U := (le_max_left ..).trans (le_max_right ..)
  have hSecond : C₃ ≤ U := (le_max_right ..).trans (le_max_right ..)
  apply pilotRimParam_integral a hO hβ (M₀ := (R*M)^2) (M₁ := M₁) (M₂ := M₂)
    (sq_nonneg _) (by dsimp [M₁]; positivity) (by dsimp [M₂]; positivity) meas smooth
  intro q p hp hq
  obtain ⟨ho,ht,hs⟩ := powered q hq
  let sub : Icc q.2 q.1 ⊆ dates := Icc_subset_Icc hs.1 ht.2
  have hs' := abs_lt.mpr (dateSigned hs)
  have ht' := abs_lt.mpr (dateSigned ht)
  have hLen : q.1-q.2 ≤ J := by linarith [hs.1,ht.2]
  have flight (p : Param) (hp : p ∈ O) (s : ℝ) (hs : s ∈ dates)
      (t : ℝ) (ht : t ∈ dates) (w : Amp) (hw : SmoothEnergy w) :=
    hFlight p hp s (hTime ▸ dateSub hs) t (hTime ▸ dateSub ht) w hw
  have he := CarrierLabels.smoothLabels c f
  have hr := readout q ht hs
  have cs := smooth q hq
  refine ⟨returnedSkew_norm_bound a p q (singleton p hp _ (dateSub ht)).1
    (singleton p hp _ (dateSub hs)).1 (by rwa [hAxis]) (by rwa [hAxis]), ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by dsimp [M₁]; positivity)
    intro a ha
    obtain ⟨Yₐ,_,_,_,hrates⟩ := hRates a a ha ha
    have hfirst := registered_first_tested F W hδ hWindow hs' ht' hO hp a f hKernel he hCoord
      (Yₐ := fun t => Yₐ.value (p,t))
      (fun t ht => ⟨Yₐ.smooth _ ⟨hp,ht⟩,Yₐ.derivative p hp t ht⟩)
      (fun m => (Yₐ.joint m).continuousOn.comp (f := fun t => (p,t))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp,ht⟩)) hr
    have hd := (cs.differentiableOn (by decide) p hp).differentiableAt (hO.mem_nhds hp)
    rw [(hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (candidateLine_hasDerivAt p a) (by simp)).unique hfirst]
    have hb := first_tested_integral_bound F ho.le hK hA hB₀
      (z := z p) (Yₐ := fun t => Yₐ.value (p,t)) hOrder₀ hOrder₀
      (fun t hqt => by
        have he' := flight p hp _ hs _ (sub hqt) _ he
        have ht' := flight p hp _ ht _ (sub hqt) _ he
        exact ⟨he'.1,ht'.1,he'.2.1,ht'.2.1⟩)
      (fun t hqt => by
        have he' := flight p hp _ hs _ (sub hqt) _ he
        have h := hrates p hp _ (hTime ▸ dateSub (sub hqt)) _ he'.1
        exact ⟨h.1,h.2.2.1⟩)
    exact hb.trans (mul_le_mul_of_nonneg_left hLen (by positivity))
  · apply (ambient_hessian_bound_of_directions hO hp cs (by dsimp [M₂]; positivity) ?_).2.2
    intro a b ha hb
    obtain ⟨Yₐ,Yᵦ,Yₐᵦ,hmixed,hrates⟩ := hRates a b ha hb
    obtain ⟨v,hv,hvb⟩ := registered_mixed_tested F W hδ hWindow hs' ht' ho.le hLen hA₁ hB₀
      hV₀ hK hM hM hO hp f hKernel he hOrder₀ hOrder₁ hOrder₀ hOrder₁ hCoord Yₐ Yᵦ Yₐᵦ
      hmixed hr cs (fun p hp s hs t ht => flight p hp s (sub hs) t (sub ht))
      (fun p hp t ht => hrates p hp t (hTime ▸ dateSub (sub ht)))
    refine ⟨v,hv,hvb.trans ?_⟩
    calc
      _ ≤ c.hbar⁻¹ * ((2 * B₀ * A * M) * (A * M) * K +
          ((B₀ * A * M) * ((C₂ * J) * M) + (B₀ * (C₂ * J) * M) * (A * M)) * K^2) * J := by
        have hC : Real.sqrt (Fintype.card Component) * (A * V₀ * A₁ * J) = C₂ * J := by
          dsimp only [C₂]
          ring
        rw [hC]
        gcongr
      _ = C₁ * (K*J) + C₃ * (K*J)^2 := by dsimp only [C₁,C₃]; ring
      _ ≤ M₂ := by
        dsimp only [M₂]
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hFirst (mul_nonneg hK hJ))
          (mul_le_mul_of_nonneg_right hSecond (sq_nonneg _))

end QG.Scalar.Measurements.Stations

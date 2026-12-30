import QG.Scalar.Geometry.ForwardRates.ForwardFourSignedConnection
import QG.Scalar.Geometry.ForwardRates.ForwardCentralRate
import QG.Scalar.Geometry.ForwardRates.ForwardForcedRows
import QG.Scalar.Geometry.ForwardRates.ForwardChartCentreTime
import QG.Scalar.Geometry.Radial.Evolution.RadialInstalledEntranceReading

/-! Identify the fixed-date derivative of the original buffered flow
with the selected signed path, and use it for the inverse prior. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private RadialForwardWeakSlope.congr_of_eventuallyEq from QG.Scalar.Geometry.ForwardRates.ForwardChartCentreTime
open private radialSelectedAnnularPath_spec radialSelectedSmoothPath_spec from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedInversePairing
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private abbrev Slot := RadialEnergySlot 3

private theorem RadialForwardWeakSlope.translate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {D : H} {a s : ℝ} (h : RadialForwardWeakSlope f D (a+s)) :
    RadialForwardWeakSlope (fun v => f (a+v)) D s := by
  obtain ⟨C,hC,hB⟩ := h.bounded
  refine ⟨fun W => ?_,C,hC,?_⟩
  · simpa only [Function.comp_def,mul_one] using
      (h.tested W).comp s ((hasDerivAt_id' s).const_add a)
  · have hCont : Continuous (fun r : ℝ => a+r) := continuous_const.add continuous_id
    have hT : Tendsto (fun r : ℝ => a+r) (𝓝[≠] s) (𝓝[≠] (a+s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun r hr => by simpa only [mem_compl_iff,mem_singleton_iff,
          add_right_inj] using hr)
    filter_upwards [hT.eventually hB] with v hv
    simpa only [slope_def_module,add_sub_add_left_eq_sub] using hv

private theorem radial_forward_slope_of_accepted_chart
    (A : Canonical.BH.Continuation g J) (a : ℝ) {T : ℝ}
    {I : Set ℝ} (hI : IsOpen I) {d : ℝ} {f : ℝ → Amp}
    (hKI : Icc (a-(T+1)) (a+(T+1)) ⊆ I) (hSlab : slab I A.y d f A.solve)
    {R C : ℝ} {K : Set ℝ} (hK : K = Icc (a-(T+1)) (a+(T+1)))
    {F : K → Phase → Slot → PhysicalL2}
    (hF : UniformFrechetBounds 2 (ball 0 R) F)
    (hGerm : ∃ η > (0 : ℝ), ∀ (t : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y-A.y t) < η →
      let p := coordinates 4 (Y-A.y t)
      p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F t p) Y (A.solve t Y) ∧
      PhaseFourNativeTensorBound C Y (A.solve t Y))
    {s : ℝ} (hs : s ∈ Icc (-T) T)
    (hLive : ∀ᶠ v in 𝓝 s, ∃ h : a+v ∈ K,
      let p := coordinates 4 (f (a+v)-A.y (a+v))
      p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F ⟨a+v,h⟩ p) (f (a+v)) (A.solve (a+v) (f (a+v))) ∧
        PhaseFourNativeTensorBound C (f (a+v)) (A.solve (a+v) (f (a+v)))) :
    let h := (Eventually.self_of_nhds hLive).choose
    let F₀ := F ⟨a+s,h⟩
    let u (r : ℝ) := f (a+r)-A.y (a+r)
    ∀ i : Slot, RadialForwardWeakSlope (fun r => radialRawProfileCLM i (coordinates 3 (u r)))
      ((F₀ (coordinates 4 (u s)) - F₀ 0) i) s := by
  subst K
  let K := Icc (a-(T+1)) (a+(T+1))
  have hN : K ∈ 𝓝 (a+s) := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hIs : a+s ∈ I := hKI (mem_of_mem_nhds hN)
  let F₀ := F ⟨a+s,mem_of_mem_nhds hN⟩
  let u (r : ℝ) := f (a+r)-A.y (a+r)
  have hLiveAbs : ∀ᶠ r in 𝓝 (a+s), ∃ h : r ∈ K,
      let p := coordinates 4 (f r-A.y r)
      p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F ⟨r,h⟩ p) (f r) (A.solve r (f r)) ∧
        PhaseFourNativeTensorBound C (f r) (A.solve r (f r)) := by
    have hCont : Continuous (fun r : ℝ => r-a) := continuous_id.sub continuous_const
    have hMap : Tendsto (fun r : ℝ => r-a) (𝓝 (a+s)) (𝓝 s) := by
      have hAt : ContinuousAt (fun r : ℝ => r-a) (a+s) := hCont.continuousAt
      simpa only [add_sub_cancel_left] using hAt.tendsto
    filter_upwards [hMap.eventually hLive] with r hr
    simpa only [add_sub_cancel] using hr
  have hHere := hLiveAbs.self_of_nhds.choose_spec
  have hFlow (i : Slot) : RadialForwardWeakSlope
      (fun r => radialRawProfileCLM i (coordinates 3 (f r))) (F₀ (coordinates 4 (u s)) i) (a+s) := by
    rcases i with ⟨⟨l,⟨i,j⟩ | ⟨⟩⟩,q⟩
    · exact radial_forward_slab_tensor_word_slope_of_chart hI hIs hSlab
        (hLiveAbs.mono fun _ h => h.choose_spec.2.2) hHere.2.1 l i j q
    · exact radial_forward_slab_scalar_word_slope_of_chart hI hIs hSlab hF
        (hLiveAbs.mono fun r h => ⟨⟨r,h.choose⟩,_,h.choose_spec.1,h.choose_spec.2.1⟩) hHere.2.1 l q
  change ∀ i : Slot, RadialForwardWeakSlope (fun r => radialRawProfileCLM i (coordinates 3 (u r)))
    ((F₀ (coordinates 4 (u s)) - F₀ 0) i) s
  intro i
  have hBase : RadialForwardWeakSlope
      (fun r => radialRawProfileCLM i (coordinates 3 (A.y r))) (F₀ 0 i) (a+s) :=
    radial_forward_centre_chart_word_slope A isCompact_Icc hN hF hGerm i
  have hBoth := (hFlow i).translate.sub hBase.translate
  apply RadialForwardWeakSlope.congr_of_eventuallyEq hBoth
  have hNear : ∀ᶠ r in 𝓝 s, a+r ∈ I :=
    (continuous_const.add continuous_id : Continuous (fun r : ℝ => a+r)).continuousAt.tendsto.eventually
      (hI.mem_nhds hIs)
  filter_upwards [hNear] with r hr
  exact (by rw [show u r = f (a+r) - A.y (a+r) from rfl, coordinates_sub
    ((hSlab.2 (a+r) hr).1.1 3) ((A.lift (a+r)).2.1 3), map_sub])

/-- The selected first variation and full difference satisfy both accepted
order-three energies on the entire signed slab. -/
theorem radial_forward_smooth_energies_of_noLoss
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp} (hBE : SmoothEnergy (toEnergy units b))
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hEnd : |d-a| ≤ T)
    (hLow : ∀ K : Set ℝ, IsCompact K → ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ u, SmoothEnergy u →
      ∀ c q (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E Eerr,
      let S := |d-a|
      let u := radialForwardDifference A a b z
      let w := fun s => toEnergy units (radialSelectedSmoothPath A a hT hTH b s)
      RadialForwardEnergyOn 3 S C u E (fun s => xNorm 4 (u s)^4) ∧
      RadialForwardEnergyOn 3 S C (fun s => u s - z • w s) Eerr (fun s => xNorm 4 (u s)^4) := by
  let S := |d-a|
  let K := Icc (a-(S+1)) (a+(S+1))
  have hS : 0 ≤ S := abs_nonneg _
  have ha : a ∈ K := ⟨by linarith,by linarith⟩
  let w (s : ℝ) := toEnergy units (radialSelectedSmoothPath A a hT hTH b s)
  obtain ⟨_,_,hW⟩ := radialSelectedSmoothPath_spec A a hT hTH
  obtain ⟨_,hSmooth,hDeriv⟩ := hW b hBE
  have hwSmooth (s : ℝ) (hs : s ∈ Icc (-S) S) : SmoothEnergy (w s) :=
    (hSmooth s (Icc_subset_Icc (by linarith) (hEnd.trans hTH.le) hs)).1
  have hwDeriv (s : ℝ) (hs : s ∈ Icc (-S) S) : HasDerivAt (fun r => coordinates 3 (w r))
      (coordinates 3 (radialSignedGenerator A (a+s) (w s))) s :=
    hDeriv s (Icc_subset_Icc (neg_le_neg hEnd) hEnd hs) 3
  apply radial_forward_order_three_energies_of_accepted_rows A a d
    hBE hwSmooth
  intro T' K' r hr Cr hCr F hF hGerm
  have hDisc : ∀ v p, p ∈ ball (0 : Phase) r →
      DifferentiableAt ℝ (F v) p ∧ DifferentiableAt ℝ (fderiv ℝ (F v)) p := by
    intro v p hp
    have h := (hF.smooth v).contDiffAt (isOpen_ball.mem_nhds hp)
    exact ⟨h.differentiableAt (by decide), (h.fderiv_right_succ (n := 1)).differentiableAt_one⟩
  obtain ⟨C,hC,hCbound⟩ := hF.bounds
  have hSecond (v : K) (p : Phase) (hp : p ∈ ball (0 : Phase) r) :
      ‖fderiv ℝ (fderiv ℝ (F v)) p‖ ≤ C := by
    have h := hCbound v p hp 2 le_rfl
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hp,
      ← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  obtain ⟨B,hB,hLin⟩ := hLow (Icc (a-S) (a+S)) isCompact_Icc
  let Cforce := (Fintype.card Slot : ℝ) * C ^ 2
  obtain ⟨L,hL,hRows⟩ := radial_forward_forced_rows_of_weak_time A a S (C := Cforce) hB hLin
  refine ⟨L,hL,?_⟩
  obtain ⟨I,hI,_,hKI,_,_,_,d₀,_,ε,hε,_,_,_,_,hMove⟩ := A.moves K isCompact_Icc
  have hNear : ∀ᶠ z : ℝ in 𝓝 0, |z| * xNorm 6 (toEnergy units b) < ε :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 (toEnergy units b) < ε by simpa only [abs_zero,zero_mul] using hε)
  filter_upwards [nhdsWithin_le_nhds hNear] with z hz
  dsimp only
  intro t ht hAccepted
  let f (s : ℝ) := A.flow a s (ray (A.y a) b z)
  have hAd : admissible (A.y a) ε (ray (A.y a) b z) := by
    refine ⟨fun m => x_add ((A.lift a).2.1 m) (x_smul z (hBE m)),?_⟩
    simpa only [ray,add_sub_cancel_left,xNorm_smul z (hBE 6)] using hz
  have hSlab : slab I A.y d₀ f A.solve := ((hMove a ha).2.2.2.1 _ hAd).2
  let u := radialForwardDifference A a b z
  let err (s : ℝ) := u s - z • w s
  let source (s : ℝ) := xNorm 4 (u s)^4
  have hSub : Icc (-t) t ⊆ Icc (-S) S := Icc_subset_Icc (neg_le_neg ht.2) ht.2
  have hKdate (s : ℝ) (hs : s ∈ Icc (-t) t) : a+s ∈ K :=
    ⟨by linarith [(hSub hs).1],by linarith [(hSub hs).2]⟩
  let F₀ (s : ℝ) : Phase → Slot → PhysicalL2 := if h : a+s ∈ K then F ⟨a+s,h⟩ else 0
  let p (s : ℝ) := coordinates 4 (u s)
  let force (s : ℝ) := F₀ s (p s) - F₀ s 0 - fderiv ℝ (F₀ s) 0 (p s)
  have hu (s : ℝ) (hs : s ∈ Icc (-t) t) : SmoothEnergy (u s) :=
    fun m => x_sub ((hSlab.2 (a+s) (hKI (hKdate s hs))).1.1 m) ((A.lift (a+s)).2.1 m)
  have he (s : ℝ) (hs : s ∈ Icc (-t) t) : SmoothEnergy (err s) :=
    fun m => x_sub (hu s hs m) (x_smul z (hwSmooth s (hSub hs) m))
  have hChart (s : ℝ) (hs : s ∈ Icc (-t) t) : p s ∈ ball (0 : Phase) r :=
    ((hAccepted s hs).self_of_nhds.choose_spec).1
  have hForce (s : ℝ) (hs : s ∈ Icc (-t) t) : (∑ i, ‖force s i‖^2) ≤ Cforce * source s := by
    simpa only [force,F₀,dite_eq_left (hKdate s hs)] using radial_forward_taylor_force_le (hu s hs 4)
      (convex_ball _ _) (mem_ball_self hr) (hChart s hs)
      (fun q hq => (hDisc ⟨a+s,hKdate s hs⟩ q hq).1)
      (fun q hq => (hDisc ⟨a+s,hKdate s hs⟩ q hq).2) hC (hSecond ⟨a+s,hKdate s hs⟩)
  have hId (s : ℝ) (hs : s ∈ Icc (-t) t) (v : Amp) (hv : SmoothEnergy v) (i : Slot) :
      fderiv ℝ (F₀ s) 0 (coordinates 4 v) i =
        radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A (a+s) v)) := by
    rw [show F₀ s = F ⟨a+s,hKdate s hs⟩ from dite_eq_left (hKdate s hs)]
    apply radial_forward_central_rate _ _ _
      (hDisc ⟨a+s,hKdate s hs⟩ 0 (mem_ball_self hr)).1 _ v hv i
    obtain ⟨η,hη,hηf⟩ := hGerm
    exact ⟨η,hη,fun Y hY hNear => (hηf ⟨a+s,hKdate s hs⟩ Y hY hNear).2.1⟩
  have hFull (s : ℝ) (hs : s ∈ Icc (-t) t) (i : Slot) :
      RadialForwardWeakSlope (fun r => radialRawProfileCLM i (coordinates 3 (u r)))
        ((F₀ s (p s) - F₀ s 0) i) s := by
    have h := radial_forward_slope_of_accepted_chart A a hI hKI hSlab rfl hF hGerm
      (hSub hs) (hAccepted s hs)
    simpa only [F₀,dite_eq_left (hKdate s hs),p,u,radialForwardDifference,f] using h i
  have hTest : ∀ s ∈ Icc (-t) t, 0 ≤ source s := fun _ _ => by dsimp only [source]; positivity
  refine ⟨hRows t ht.2 u source force hu hTest hForce (fun s hs i => ?_),
    hRows t ht.2 err source force he hTest hForce (fun s hs i => ?_)⟩
  · have h := hFull s hs i
    rw [← hId s hs (u s) (hu s hs) i]
    have hEq : fderiv ℝ (F₀ s) 0 (coordinates 4 (u s)) i + force s i = (F₀ s (p s) - F₀ s 0) i := by
      dsimp only [force,p,Pi.sub_apply]
      abel
    rwa [hEq]
  · have hLinear := (radialRawProfileCLM i).hasFDerivAt.comp_hasDerivAt s (hwDeriv s (hSub hs))
    have h := (hFull s hs i).sub ((RadialForwardWeakSlope.of_hasDerivAt hLinear).const_smul z)
    have hTime : (fun r => radialRawProfileCLM i (coordinates 3 (u r)) -
        z • radialRawProfileCLM i (coordinates 3 (w r))) =ᶠ[𝓝 s]
          (fun r => radialRawProfileCLM i (coordinates 3 (err r))) := by
      have hNearS : ∀ᶠ r in 𝓝 s, r ∈ Icc (-H) H ∧ a+r ∈ I := by
        have hNearH : ∀ᶠ r in 𝓝 s, r ∈ Icc (-H) H :=
          Icc_mem_nhds (by linarith [(hSub hs).1]) (by linarith [(hSub hs).2])
        exact hNearH.and
          ((continuous_const.add continuous_id : Continuous (fun r : ℝ => a+r)).continuousAt.tendsto.eventually
            (hI.mem_nhds (hKI (hKdate s hs))))
      filter_upwards [hNearS] with r hr
      have hw' := (hSmooth r hr.1).1
      have hu' : SmoothEnergy (u r) := fun m =>
        x_sub ((hSlab.2 (a+r) hr.2).1.1 m) ((A.lift (a+r)).2.1 m)
      rw [show err r = u r - z • w r from rfl,coordinates_sub (hu' 3) (x_smul z (hw' 3)),
        coordinates_smul z (hw' 3),map_sub,map_smul]
    have hEq : (F₀ s (p s) - F₀ s 0) i -
        z • radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A (a+s) (w s))) =
        radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A (a+s) (err s))) + force s i := by
      rw [← hId s hs (err s) (he s hs) i, ← hId s hs (w s) (hwSmooth s (hSub hs)) i,
        show err s = u s - z • w s from rfl, coordinates_sub (hu s hs 4) (x_smul z (hwSmooth s (hSub hs) 4)),
        coordinates_smul z (hwSmooth s (hSub hs) 4),map_sub,map_smul]
      simp only [force,p,Pi.sub_apply,Pi.smul_apply]
      abel
    rw [← hEq]
    exact RadialForwardWeakSlope.congr_of_eventuallyEq h hTime.symm

theorem radial_forward_signed_energies_of_noLoss
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp} (hb : Annular b)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hEnd : |d-a| ≤ T)
    (hLow : ∀ K : Set ℝ, IsCompact K → ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ u, SmoothEnergy u →
      ∀ c q (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E Eerr,
      let S := |d-a|
      let u := radialForwardDifference A a b z
      let w := fun s => toEnergy units (radialSelectedAnnularPath A a hT hTH b s)
      RadialForwardEnergyOn 3 S C u E (fun s => xNorm 4 (u s)^4) ∧
      RadialForwardEnergyOn 3 S C (fun s => u s - z • w s) Eerr (fun s => xNorm 4 (u s)^4) := by
  simpa only [radialSelectedAnnularPath_eq_smooth A a hT hTH hb] using
    radial_forward_smooth_energies_of_noLoss A a d (annular_toEnergy_smooth hb) hT hTH hEnd hLow

set_option maxHeartbeats 8000000 in
/-- A family of order-three linear no-loss estimates supplies the full
fixed-date derivative on the original forward slab. -/
theorem radial_forward_signed_derivative_of_noLoss
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp} (hb : Annular b)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hEnd : |d-a| ≤ T)
    (hLow : ∀ K : Set ℝ, IsCompact K → ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ u, SmoothEnergy u →
      ∀ c q (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (toEnergy units (radialSelectedAnnularPath A a hT hTH b (d-a)))) 0 := by
  obtain ⟨C,hC,hEnergy⟩ := radial_forward_signed_energies_of_noLoss A a d hb hT hTH hEnd hLow
  obtain ⟨_,_,hW⟩ := radialSelectedAnnularPath_spec A a hT hTH
  obtain ⟨hInitial,hSmooth,_⟩ := hW b hb
  have hEnter : toEnergy units (radialSelectedAnnularPath A a hT hTH b 0) =ᵐ[volume] toEnergy units b :=
    hInitial.mono fun k hk => by simp only [toEnergy,weightedAmp,hk]
  have hStop : SmoothEnergy (toEnergy units (radialSelectedAnnularPath A a hT hTH b (d-a))) :=
    (hSmooth (d-a) (abs_le.mp (hEnd.trans hTH.le))).1
  exact radial_forward_phase_derivative_of_order_three_energies A a d (annular_toEnergy_smooth hb)
    (w := fun s => toEnergy units (radialSelectedAnnularPath A a hT hTH b s)) hEnter hStop hC hEnergy

end QG.Scalar.Geometry.Dirichlet

import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalArc
import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalWeak

/-! Both causal frontier tests on the original incoming cone. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Scalar.Fields
open private norm_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

/-- An outward perturbation at a fixed date cannot reach the tip. -/
theorem pilotRadialArrival_incoming_excludes {g : Metric4} {I J : Set ℝ} {a b : ℝ}
    (hJ : IsOpen J) (hDate : Icc a b ⊆ J)
    {ψ N V : ℝ × ℝ → ℝ} {R : ℝ → ℝ}
    (hMetric : ∀ t ∈ Icc a b, ∀ y : Space3, 0 < ‖y‖ →
      g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y))
    (hψ : ∀ t ∈ J, ∀ r, 0 < ψ (t,r)) (hN : ∀ t ∈ J, ∀ r, 0 < N (t,r))
    (hψC : ContDiffOn ℝ 1 ψ (J ×ˢ univ)) (hNC : ContDiffOn ℝ 1 N (J ×ˢ univ))
    (hVC : ContDiffOn ℝ 1 V (J ×ˢ univ))
    (hCont : Continuous R) (hEnd : R b = 0) (hPos : ∀ t ∈ Ico a b, 0 < R t)
    (hRay : ∀ t ∈ Icc a b,
      HasDerivAt R (-(N (t,R t) / ψ (t,R t)^2 + V (t,R t))) t)
    {s r : ℝ} (hs : s ∈ Ico a b) (hr : R s < r) {n : Space3} (hn : ‖n‖ = 1) :
    ¬ Reaches g I (s,r • n) (b,0) := by
  intro h
  let S (x : ℝ × ℝ) := N x / ψ x^2 + V x
  have hSC : ContDiffOn ℝ 1 S (J ×ˢ univ) :=
    (hNC.div (hψC.pow 2) (fun x hx => pow_ne_zero 2 (hψ _ hx.1 _).ne')).add hVC
  have hR (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ R t := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h,hEnd]
    · exact (hPos _ ⟨ht.1,h⟩).le
  have hChain := reaches_Icc_of_endpoints h (show s ∈ Icc a b from ⟨hs.1,hs.2.le⟩)
    (show b ∈ Icc a b from ⟨hs.1.trans hs.2.le,le_rfl⟩)
  have hInv := pilotRadialADM_incoming_exterior hMetric
    (fun t ht r _ => hψ t (hDate ht) r)
    (fun t ht r _ => hN t (hDate ht) r)
    hR hCont hRay
    (fun M _ => by
      obtain ⟨L,hL,hLip⟩ := pilotRadialArrival_radialLipschitz hJ hDate (M := M) hSC
      refine ⟨L,hL,fun t ht u hu => ?_⟩
      have hr₀ := hR t ht
      have h := hLip t ht u ⟨hr₀.trans hu.1,hu.2⟩ (R t) ⟨hr₀,hu.1.trans hu.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at h
      exact (le_abs_self _).trans h)
    hChain (by
      change R s < ‖r • n‖
      rwa [norm_radial hn ((hPos s hs).trans hr)])
  simp [hEnd] at hInv

/-- Every positive sphere on an incoming radial characteristic of the
literal metric satisfies both canonical frontier tests. The open
regular slab contains the whole closed arc, with positive lapse and
conformal factor on its signed radial axis. -/
theorem pilotRadialArrival_incoming_nullBoundary {g : Metric4} {I J : Set ℝ} {a b : ℝ}
    (hJ : IsOpen J) (hDate : Icc a b ⊆ J) (hI : Icc a b ⊆ I)
    {ψ N V : ℝ × ℝ → ℝ} {R : ℝ → ℝ}
    (hMetric : ∀ t ∈ Icc a b, ∀ y : Space3, 0 < ‖y‖ →
      g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y))
    (hψ : ∀ t ∈ J, ∀ r, 0 < ψ (t,r)) (hN : ∀ t ∈ J, ∀ r, 0 < N (t,r))
    (hψC : ContDiffOn ℝ 1 ψ (J ×ˢ univ)) (hNC : ContDiffOn ℝ 1 N (J ×ˢ univ))
    (hVC : ContDiffOn ℝ 1 V (J ×ˢ univ))
    (hSmooth : ContDiff ℝ 1 R) (hEnd : R b = 0) (hPos : ∀ t ∈ Ico a b, 0 < R t)
    (hRay : ∀ t ∈ Icc a b,
      HasDerivAt R (-(N (t,R t) / ψ (t,R t)^2 + V (t,R t))) t)
    {s : ℝ} (hs : s ∈ Ico a b) {n : Space3} (hn : ‖n‖ = 1) :
    QG.Canonical.Null.nullBoundary g I (s,R s • n) (b,0) := by
  let p : Four := (s,R s • n)
  let q : Four := (b,0)
  let S (x : ℝ × ℝ) := N x / ψ x^2 + V x
  have hSC : ContDiffOn ℝ 1 S (J ×ˢ univ) :=
    (hNC.div (hψC.pow 2) (fun x hx => pow_ne_zero 2 (hψ _ hx.1 _).ne')).add hVC
  have hTC : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => 2*x.2*S x) (J ×ˢ univ) :=
    (contDiffOn_const.mul contDiffOn_snd).mul hSC
  have hR (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ R t := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h,hEnd]
    · exact (hPos _ ⟨ht.1,h⟩).le
  have hReach : Reaches g I p q :=
    pilotRadialArrival_incoming_reaches hSmooth hEnd hI hPos
      (fun t ht => hψ t (hDate (Ico_subset_Icc_self ht)) _)
      (fun t ht y hy => by
        have h := hMetric t (Ico_subset_Icc_self ht) y (hy.symm ▸ hPos t ht)
        rwa [hy] at h)
      (fun t ht => hRay t (Ico_subset_Icc_self ht)) (Ico_subset_Icc_self hs) hn
  refine ⟨hReach,?_,?_⟩
  · rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hReach,?_⟩
    let f (t : ℝ) : Four := (t,0)
    let _ : NeBot (𝓝[Ioo s b] b) := right_nhdsWithin_Ioo_neBot hs.2
    have hf : Continuous f := continuous_id.prodMk continuous_const
    refine mem_closure_of_tendsto (b := 𝓝[Ioo s b] b)
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ¬ Reaches g I p (f t)
    intro h
    have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have hSub' : Icc a t ⊆ J := hSub.trans hDate
    obtain ⟨u,hu,hMin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc a t).Nonempty from ⟨s,hs.1,ht.1.le⟩) hSmooth.continuous.continuousOn
    have hpR : 0 < R u := hPos u ⟨hu.1,hu.2.trans_lt ht.2⟩
    have hEnd' : (f t).1 ∈ Icc a t := ⟨hs.1.trans ht.1.le,le_rfl⟩
    have hChain := reaches_Icc_of_endpoints h
      (show p.1 ∈ Icc a t from ⟨hs.1,ht.1.le⟩) hEnd'
    have hInv := pilotRadialADM_incoming_closedExterior hpR
      (fun v hv => hMetric v (hSub hv))
      (fun v hv r _ => hψ v (hSub' hv) r)
      (fun v hv r _ => hN v (hSub' hv) r)
      (fun v hv => hMin hv)
      hSmooth.continuous (fun v hv => hRay v (hSub hv))
      (fun M _ => by
        obtain ⟨L,hL,hLip⟩ := pilotRadialArrival_radialLipschitz hJ hSub' (M := M) hTC
        refine ⟨L,hL,fun v hv r hr hRM => ?_⟩
        have h := hLip v hv r ⟨hr.1,hr.2.trans hRM⟩
          (R v) ⟨hR _ (hSub hv),hRM⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub] at h
        exact (le_abs_self _).trans h)
      hChain (hPos s hs).le
      (by change R s ≤ ‖R s • n‖; rw [norm_radial hn (hPos s hs)]) hEnd'
    exact (not_le_of_gt (hPos t ⟨hEnd'.1,ht.2⟩)) (by simpa [f] using hInv)
  · rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hReach,?_⟩
    let f (r : ℝ) : Four := (s,r • n)
    have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
    refine mem_closure_of_tendsto (b := 𝓝[>] (R s))
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change ¬ Reaches g I (f r) q
    exact pilotRadialArrival_incoming_excludes hJ hDate hMetric hψ hN hψC hNC hVC
      hSmooth.continuous hEnd hPos hRay hs hr hn

end QG.Scalar.Laboratory.NativePilotAdmission

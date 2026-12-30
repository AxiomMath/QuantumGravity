import QG.Scalar.Measurements.Stations.Optics.StationLowRank
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

open scoped Interval
open PilotGrazingAmbient
open private singletonLapse from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ a b : ℝ}

theorem flight_frame_ward_optical_clock (D : StationLowDomain e χ τ a)
    (hb : b ∈ stationOpticalInterval D.ε) :
    ContDiffOn ℝ ∞ (fun p : Param × QuotientPoint => (D.bondi p.1 b p.2).1)
      (D.O ×ˢ {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε}) := by
  let I := stationOpticalInterval D.ε
  let site (p : Param × ℝ) : Param × QuotientPoint := (p.1, (p.2, 0))
  let time (p : Param × ℝ) := (D.F (site p)).1
  let lapseOnSquare (p : Param × QuotientPoint) := singletonLapse e (seedLabel c χ p.1) (D.F p)
  let lapse := lapseOnSquare ∘ site
  let slope (p : Param × ℝ) := fderiv ℝ time p (0, 1)
  let d (p : Param × ℝ) := -lapse p * slope p
  have hI : IsOpen I := isOpen_Ioo
  have hOpen : IsOpen (D.O ×ˢ I) := D.patch.opened.prod hI
  have hZero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr D.patch.width, D.patch.width⟩
  have hSite : ContDiff ℝ ∞ site := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hMaps : MapsTo site (D.O ×ˢ I) (D.O ×ˢ stationOpticalSquare D.ε) :=
    fun _ hp => ⟨hp.1, hp.2, hZero⟩
  have hTime : ContDiffOn ℝ ∞ time (D.O ×ˢ I) :=
    (D.patch.smooth.comp hSite.contDiffOn hMaps).fst
  have hLapseOnSquare : ContDiffOn ℝ ∞ lapseOnSquare (D.O ×ˢ stationOpticalSquare D.ε) :=
    D.patch.lapse
  have hLapse : ContDiffOn ℝ ∞ lapse (D.O ×ˢ I) :=
    hLapseOnSquare.comp hSite.contDiffOn hMaps
  have hSlope : ContDiffOn ℝ ∞ slope (D.O ×ˢ I) :=
    (hTime.fderiv_of_isOpen hOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const
  have hD : ContDiffOn ℝ ∞ d (D.O ×ˢ I) := hLapse.neg.mul hSlope
  have hTimeDeriv (θ : Param) (hθ : θ ∈ D.O) (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun r => time (θ, r)) (slope (θ, s)) s :=
    ((hTime.contDiffAt (hOpen.mem_nhds ⟨hθ, hs⟩)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_const s θ).prodMk (hasDerivAt_id' s))
  have hFTC (θ : Param) (hθ : θ ∈ D.O) (t : ℝ) (ht : t ∈ I) :
      (∫ s in b..t, d (θ, s)) =
        D.K (rimStrengthToAmplitude c θ, t) - D.K (rimStrengthToAmplitude c θ, b) := by
    obtain ⟨A, hAK, _, _⟩ := D.slice θ hθ
    have hAxis (s : ℝ) (hs : s ∈ I) :
        (time (θ, s), (0 : ℝ)) = D.F (θ, (s, 0)) := by
      have hRad : (D.F (θ, (s, 0))).2 = -(D.F (θ, (s, 0))).2 := by
        simpa only [neg_zero] using congrArg Prod.snd (A.reflect (s, 0) ⟨hs, hZero⟩)
      exact Prod.ext rfl (by linarith only [hRad])
    have hEq (s : ℝ) (hs : s ∈ I) : A.K s = A.C (time (θ, s), 0) := by
      rw [hAxis s hs]
      simpa only [add_zero] using (A.clock (s, 0) ⟨hs, hZero⟩).symm
    have hKDeriv (s : ℝ) (hs : s ∈ I) : HasDerivAt A.K (d (θ, s)) s := by
      have hIn : (A.y, time (θ, s), 0) ∈ A.H.source := by
        rw [hAxis s hs]
        exact A.image (s, 0) ⟨hs, hZero⟩
      have hChain := (A.axis (time (θ, s)) hIn).comp s (hTimeDeriv θ hθ s hs)
      rw [hAxis s hs] at hChain
      apply hChain.congr_of_eventuallyEq
      exact (hI.eventually_mem hs).mono fun r hr => hEq r hr
    have hSub : uIcc b t ⊆ I := ordConnected_Ioo.uIcc_subset hb ht
    have hCont : ContinuousOn (fun s => d (θ, s)) I :=
      hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs => ⟨hθ, hs⟩)
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hKDeriv s (hSub hs)) ((hCont.mono hSub).intervalIntegrable)
    simpa only [hAK] using hInt
  have hIntegral : ContDiffOn ℝ ∞ (fun p : Param × ℝ => ∫ s in b..p.2, d (p.1, s))
      (D.O ×ˢ I) := by
    rw [contDiffOn_infty]
    intro k
    exact Geometry.Dirichlet.contDiffOn_signedParameterIntegral (n := k)
      (f := fun q : (Param × ℝ) × ℝ => d (q.1.1, q.2)) hOpen hI ordConnected_Ioo
      ((hD.of_le (by simp)).comp (contDiffOn_fst.fst.prodMk contDiffOn_snd)
        (fun _ hq => ⟨hq.1.1, hq.2⟩)) contDiffOn_const contDiffOn_snd
      (fun _ _ => hb) (fun _ hq => hq.2)
  let base (p : Param × QuotientPoint) : Param × ℝ := (p.1, p.2.1 + p.2.2)
  have hBase : ContDiff ℝ ∞ base := contDiff_fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd)
  apply (hIntegral.comp hBase.contDiffOn (fun _ hp => ⟨hp.1, hp.2⟩)).congr
  intro p hp
  exact (hFTC p.1 hp.1 (p.2.1 + p.2.2) hp.2).symm

end QG.Scalar.Fields

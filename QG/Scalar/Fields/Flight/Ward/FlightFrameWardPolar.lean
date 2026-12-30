import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOpticalInverse
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPullback

noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

open PilotGrazingAmbient (seedLabel)
open scoped InnerProductSpace

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000

theorem flight_frame_ward_polar {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {a τ b : ℝ} (D : StationLowDomain e χ τ a)
    (hb : b ∈ stationOpticalInterval D.ε) :
    let U := stationOpticalSquare D.ε ∩
      {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε}
    (∀ θ ∈ D.O, ∀ R : QuotientPoint → QuotientPoint,
      (∀ q,
        let y := rimStrengthToAmplitude c θ
        R q = D.J (y,q.1+D.K (y,b),q.2)) →
      ∀ q ∈ U, R (D.bondi θ b q) = D.F (θ,q)) ∧
    ∀ (v : QuotientPoint) (u : Space3),
      ∃ G : Param × QuotientPoint × Space3 → ScalarModel.Four,
        (∀ θ ∈ D.O, ∀ q ∈ U, ∀ n, ContDiffAt ℝ ∞ G (θ,q,n)) ∧
          ∀ θ ∈ D.O, ∀ R : QuotientPoint → QuotientPoint,
            (∀ q,
              let y := rimStrengthToAmplitude c θ
              R q = D.J (y,q.1+D.K (y,b),q.2)) →
            ∀ q ∈ U, ∀ n : Space3, polarFrame R (D.bondi θ b q) n v u = G (θ,q,n) := by
  intro U
  have hInterval : IsOpen (stationOpticalInterval D.ε) := isOpen_Ioo
  have hSquare : IsOpen (stationOpticalSquare D.ε) := hInterval.prod hInterval
  have hU : IsOpen U := hSquare.inter (hInterval.preimage (continuous_fst.add continuous_snd))
  let Ω := D.O ×ˢ U
  have hΩ : IsOpen Ω := D.patch.opened.prod hU
  have hRecover : ∀ θ ∈ D.O, ∀ R : QuotientPoint → QuotientPoint,
      (∀ r, R r = D.J (rimStrengthToAmplitude c θ,
        r.1 + D.K (rimStrengthToAmplitude c θ,b),r.2)) →
      ∀ q ∈ U, R (D.bondi θ b q) = D.F (θ,q) := by
    intro θ hθ R hRaw q hq
    obtain ⟨A, hK, hARaw, hRadius⟩ := D.slice θ hθ
    have hBondi : D.bondi θ b q =
        (A.K (q.1 + q.2) - A.K b,
          stationOpticalRadius e (seedLabel c χ θ) (fun r => D.F (θ,r)) q) := by
      rw [hK, hRadius]
      rfl
    rw [hBondi, ← A.clock q hq.1]
    exact (hRaw _).trans ((hARaw b _).symm.trans (A.recover (A.image q hq.1) b))
  refine ⟨hRecover, ?_⟩
  intro v u
  obtain ⟨hQ, hInverse⟩ := flight_frame_ward_optical_inverse D hb
  obtain ⟨V, hV, hRight⟩ := hInverse v
  let I := ContinuousLinearMap.inr ℝ Param QuotientPoint
  let FD (p : Param × QuotientPoint) := (fderiv ℝ D.F p).comp I
  let L (p : Param × QuotientPoint) := FD p (V p)
  have hF : ContDiffOn ℝ ∞ D.F Ω := D.patch.smooth.mono (fun _ hp => ⟨hp.1, hp.2.1⟩)
  have hFD : ContDiffOn ℝ ∞ FD Ω :=
    (hF.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hL : ContDiffOn ℝ ∞ L Ω := hFD.clm_apply hV
  let site (p : Param × QuotientPoint × Space3) : Param × QuotientPoint := (p.1,p.2.1)
  let angle (p : Param × QuotientPoint × Space3) : Space3 := p.2.2
  let G (p : Param × QuotientPoint × Space3) : ScalarModel.Four :=
    ((L (site p)).1, (L (site p)).2 • angle p) +
      (0, (D.F (site p)).2 • (u - ⟪angle p,u⟫_ℝ • angle p))
  refine ⟨G, ?_, ?_⟩
  · intro θ hθ q hq n
    have hp : (θ,q) ∈ Ω := ⟨hθ,hq⟩
    have hSite : ContDiff ℝ ∞ site := contDiff_fst.prodMk contDiff_snd.fst
    have hAngle : ContDiffAt ℝ ∞ angle (θ,q,n) := contDiff_snd.snd.contDiffAt
    have hLAt : ContDiffAt ℝ ∞ (L ∘ site) (θ,q,n) :=
      (hL.contDiffAt (hΩ.mem_nhds hp)).comp (θ,q,n) hSite.contDiffAt
    have hFAt : ContDiffAt ℝ ∞ (D.F ∘ site) (θ,q,n) :=
      (hF.contDiffAt (hΩ.mem_nhds hp)).comp (θ,q,n) hSite.contDiffAt
    have hTangent : ContDiffAt ℝ ∞ (fun p => u - ⟪angle p,u⟫_ℝ • angle p) (θ,q,n) :=
      contDiffAt_const.sub ((hAngle.inner ℝ contDiffAt_const).smul hAngle)
    exact (hLAt.fst.prodMk (hLAt.snd.smul hAngle)).add
      (contDiffAt_const.prodMk (hFAt.snd.smul hTangent))
  · intro θ hθ R hRaw q hq n
    have hp : (θ,q) ∈ Ω := ⟨hθ,hq⟩
    let Q := D.bondi θ b
    let j (r : QuotientPoint) : Param × QuotientPoint := (θ,r)
    have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
    change ContDiffOn ℝ ∞ (fun p : Param × QuotientPoint => D.bondi p.1 b p.2) Ω at hQ
    have hQAt : ContDiffAt ℝ ∞ Q q :=
      (hQ.contDiffAt (hΩ.mem_nhds hp)).comp q hj.contDiffAt
    have hSurj : Function.Surjective (fderiv ℝ Q q) :=
      fun w => by
        obtain ⟨W, _, hW⟩ := hInverse w
        exact ⟨W (θ,q), hW (θ,q) hp⟩
    have hEq : R ∘ Q =ᶠ[𝓝 q] D.F ∘ j :=
      (hU.eventually_mem hq).mono (fun r hr => hRecover θ hθ R hRaw r hr)
    have hFDeriv : HasFDerivAt (D.F ∘ j) (FD (θ,q)) q :=
      ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp q
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ q)
    have hRQ := hFDeriv.congr_of_eventuallyEq hEq
    have h₁ := flight_frame_ward_pullback (Q := Q) (p := q) (f := fun r => (R r).1)
      hQAt hSurj hRQ.fst.differentiableAt
    have h₂ := flight_frame_ward_pullback (Q := Q) (p := q) (f := fun r => (R r).2)
      hQAt hSurj hRQ.snd.differentiableAt
    have hv : fderiv ℝ Q q (V (θ,q)) = v := hRight (θ,q) hp
    have h₁v : fderiv ℝ (fun r => (R r).1) (Q q) v = (L (θ,q)).1 :=
      (h₁.2 hv).trans (congrArg (fun A : QuotientPoint →L[ℝ] ℝ => A (V (θ,q))) hRQ.fst.fderiv)
    have h₂v : fderiv ℝ (fun r => (R r).2) (Q q) v = (L (θ,q)).2 :=
      (h₂.2 hv).trans (congrArg (fun A : QuotientPoint →L[ℝ] ℝ => A (V (θ,q))) hRQ.snd.fderiv)
    have hRadial := h₁.1.hasFDerivAt.prodMk (h₂.1.hasFDerivAt.smul_const n)
    change HasFDerivAt (fun r => radialMap R r n) _ (Q q) at hRadial
    unfold polarFrame
    change fderiv ℝ (fun r => radialMap R r n) (Q q) v +
      (0, (R (Q q)).2 • (u - ⟪n,u⟫_ℝ • n)) = G (θ,q,n)
    rw [hRecover θ hθ R hRaw q hq, hRadial.fderiv]
    change (fderiv ℝ (fun r => (R r).1) (Q q) v, fderiv ℝ (fun r => (R r).2) (Q q) v • n) +
      (0, (D.F (θ,q)).2 • (u - ⟪n,u⟫_ℝ • n)) = G (θ,q,n)
    rw [h₁v, h₂v]

end QG.Scalar.Fields

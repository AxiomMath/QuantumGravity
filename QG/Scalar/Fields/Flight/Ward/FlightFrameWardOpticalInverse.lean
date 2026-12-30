import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOpticalClock
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOpticalRadius

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ a b : ℝ}

theorem flight_frame_ward_optical_inverse (D : StationLowDomain e χ τ a)
    (hb : b ∈ stationOpticalInterval D.ε) :
    let U := D.O ×ˢ (stationOpticalSquare D.ε ∩
      {q : QuotientPoint | q.1+q.2 ∈ stationOpticalInterval D.ε})
    ContDiffOn ℝ ∞ (fun p : Param × QuotientPoint => D.bondi p.1 b p.2) U ∧
    ∀ v : QuotientPoint, ∃ V : Param × QuotientPoint → QuotientPoint,
      ContDiffOn ℝ ∞ V U ∧ ∀ p ∈ U, fderiv ℝ (D.bondi p.1 b) p.2 (V p) = v := by
  intro U
  let Q (p : Param × QuotientPoint) := D.bondi p.1 b p.2
  let E : QuotientPoint := (1, 0)
  let F : QuotientPoint := (1, -1)
  let ι := ContinuousLinearMap.inr ℝ Param QuotientPoint
  let J (p : Param × QuotientPoint) := (fderiv ℝ Q p).comp ι
  have hU : IsOpen U := D.patch.opened.prod
    ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.preimage (continuous_fst.add continuous_snd)))
  obtain ⟨hRadius, hIncoming, _⟩ := flight_frame_ward_optical_radius D b
  have hQ : ContDiffOn ℝ ∞ Q U := by
    have hTime := (flight_frame_ward_optical_clock D hb).mono
      (show U ⊆ D.O ×ˢ {q : QuotientPoint | q.1 + q.2 ∈ stationOpticalInterval D.ε} from
        fun _ hp => ⟨hp.1, hp.2.2⟩)
    have hRad := hRadius.mono (show U ⊆ D.O ×ˢ stationOpticalSquare D.ε from
        fun _ hp => ⟨hp.1, hp.2.1⟩)
    exact hTime.prodMk hRad
  have hJ : ContDiffOn ℝ ∞ J U :=
    (hQ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hDeriv (p : Param × QuotientPoint) (hp : p ∈ U) :
      HasFDerivAt (D.bondi p.1 b) (J p) p.2 := by
    have hQAt : HasFDerivAt Q (fderiv ℝ Q p) p :=
      ((hQ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact hQAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have hRates (p : Param × QuotientPoint) (hp : p ∈ U) :
      (J p E).1 ≠ 0 ∧ (J p F).1 = 0 ∧ (J p F).2 ≠ 0 := by
    obtain ⟨A, hAK, _, _⟩ := D.slice p.1 hp.1
    let σ : QuotientPoint →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hSum : HasFDerivAt (fun q : QuotientPoint => q.1 + q.2) σ p.2 :=
      (hasFDerivAt_fst (p := p.2)).add (hasFDerivAt_snd (p := p.2))
    have hE : σ E = 1 := by change (1 : ℝ) + 0 = 1; simp
    have hF : σ F = 0 := by change (1 : ℝ) + (-1) = 0; simp
    have hSpeed := A.speed p.2 hp.2.1
    have hClock := ((hSpeed.1.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p.2
      hSum).sub_const (A.K b)
    have hEq : (fun q => (D.bondi p.1 b q).1) =
        (fun q : QuotientPoint => A.K (q.1 + q.2) - A.K b) := by
      funext q
      change D.K (_, q.1 + q.2) - D.K (_, b) = _
      rw [hAK]
    have hClock' : HasFDerivAt (fun q => (D.bondi p.1 b q).1)
        (deriv A.K (p.2.1 + p.2.2) • σ) p.2 := by
      rw [hEq]
      exact hClock
    have hFirst (w : QuotientPoint) : (J p w).1 =
        σ w * deriv A.K (p.2.1 + p.2.2) := by
      have h := congrArg (fun L : QuotientPoint →L[ℝ] ℝ => L w)
        ((hDeriv p hp).fst.unique hClock')
      change (J p w).1 = deriv A.K (p.2.1 + p.2.2) * σ w at h
      exact h.trans (mul_comm _ _)
    have hSecond := hIncoming p (show p ∈ D.O ×ˢ stationOpticalSquare D.ε from ⟨hp.1, hp.2.1⟩)
    rw [(hDeriv p hp).snd.fderiv] at hSecond
    refine ⟨?_, ?_, hSecond.ne⟩
    · rw [hFirst, hE, one_mul]
      exact hSpeed.2.ne
    · rw [hFirst, hF, zero_mul]
  refine ⟨hQ, fun v => ?_⟩
  let α (p : Param × QuotientPoint) := v.1 / (J p E).1
  let β (p : Param × QuotientPoint) := (v.2 - α p * (J p E).2) / (J p F).2
  let V (p : Param × QuotientPoint) := α p • E + β p • F
  have hJE := hJ.clm_apply (contDiffOn_const (c := E))
  have hJF := hJ.clm_apply (contDiffOn_const (c := F))
  have hα : ContDiffOn ℝ ∞ α U :=
    contDiffOn_const.div hJE.fst (fun p hp => (hRates p hp).1)
  have hβ : ContDiffOn ℝ ∞ β U :=
    (contDiffOn_const.sub (hα.mul hJE.snd)).div hJF.snd (fun p hp => (hRates p hp).2.2)
  refine ⟨V, (hα.smul contDiffOn_const).add (hβ.smul contDiffOn_const), ?_⟩
  intro p hp
  obtain ⟨he, hf, hr⟩ := hRates p hp
  rw [(hDeriv p hp).fderiv]
  change J p (α p • E + β p • F) = v
  rw [map_add, map_smul, map_smul]
  apply Prod.ext
  · change α p * (J p E).1 + β p * (J p F).1 = v.1
    rw [hf, mul_zero, add_zero]
    exact div_mul_cancel₀ _ he
  · change α p * (J p E).2 + β p * (J p F).2 = v.2
    rw [show β p * (J p F).2 = v.2 - α p * (J p E).2 from div_mul_cancel₀ _ hr]
    ring

end QG.Scalar.Fields

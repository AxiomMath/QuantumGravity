import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponsePhaseSmall
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponsePhaseThird
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadOverlap

/-! `sp:II:dy:fit` and `sp:II:small-columns`. A single common observation on the vacuum
fixes the second derivative throughout the short ball. The wider comparison can use
different fitted centres at each strength. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {A : Shear c}
    {S : Sectors x.H} {U : Unitary x.H x.H} {e : Canonical.Background x}
    {a : TestsAtMarks} {L r q : ℕ → ℝ} {K : ℝ} {Y : ℕ → History → ℝ → Amp}

theorem ResponseControlBall.phase_jets (h : ResponseControlBall a L r Y)
    (hRot : ResponseRotations x A S U a L r K Y)
    (hBroad : ResponseBroadPhase w e a L) (hq : SmallSignal L q)
    (hSlow : subpower atTop L (fun n => (q n)⁻¹) 0) (hqr : ∀ᶠ n in atTop, |q n| ≤ r n)
    (hValue : ∀ᶠ n in atTop, ‖quantumResponse w a (L n) (q n) x.o -
      cis (responseCentrePhase a Y c n (q n)) • x.o‖ ≤ (L n)^(1/2 : ℝ) / L n) :
    ∀ t, SmallSignal L t → (∀ᶠ n in atTop, |t n| ≤ r n) →
      ResponsePhaseJets e a (responseCentrePhase a Y c) t := by
  let p := responseCentrePhase a Y c
  let E := classicalResponsePhase e a
  obtain ⟨smooth,C,third,price⟩ := h.phase_third c
  have first := h.phase_first e hRot
  have segment {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, |b n| ≤ r n) :
      (∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ContDiffAt ℝ 3 (p n) u) ∧
      (∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ‖iteratedDeriv 3 (p n) u‖ ≤ C n) ∧
      Tendsto (fun n => C n * |b n|) atTop (𝓝 0) := by
    have inside : ∀ᶠ n in atTop, uIcc 0 (b n) ⊆ Icc (-r n) (r n) := by
      filter_upwards [hb,h.positive] with n hn hr
      exact uIcc_subset_Icc ⟨neg_nonpos.mpr hr.le,hr.le⟩ (abs_le.mp hn)
    refine ⟨(smooth.and inside).mono (fun _ hn u hu => hn.1 u (hn.2 hu)),
      (third.and inside).mono (fun _ hn u hu => hn.1 u (hn.2 hu)),?_⟩
    apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using price.norm)
    filter_upwards [hb,h.positive] with n hn hr
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (abs_nonneg _),Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  obtain ⟨sq,tq,cq⟩ := segment hqr
  have value := response_broad_overlap hBroad hq hSlow (hRot.phase_small hqr) hValue
  have error := response_jet_quadratic_error (Y := p) (C := C) (v := deriv E 0)
    (hq.2.eventually self_mem_nhdsWithin) sq (first.mono fun _ hn => hn.1)
    (first.mono fun _ hn => hn.2) tq cq
  have half : Tendsto (fun n => (1/2:ℝ) • iteratedDeriv 2 (p n) 0) atTop
      (𝓝 ((1/2:ℝ) • iteratedDeriv 2 E 0)) := by
    simp only [div_eq_inv_mul] at value
    simpa only [p,E,smul_eq_mul,one_div,sub_sub_cancel,sub_zero] using value.sub error
  have second : Tendsto (fun n => iteratedDeriv 2 (p n) 0) atTop (𝓝 (iteratedDeriv 2 E 0)) := by
    simpa only [smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul] using
      half.const_smul (2:ℝ)
  intro t ht htr z hz
  obtain ⟨st,tt,ct⟩ := segment htr
  obtain ⟨sd,jets⟩ := response_centre_small_jets (Y := p) (E := E) (C := C)
    (ht.2.mono_right nhdsWithin_le_nhds) st
    (first.mono fun _ hn => hn.1.trans (classicalResponsePhase_zero e a).symm)
    (first.mono fun _ hn => hn.2) second tt ct z hz
  refine ⟨sd,?_,?_,jets 2 le_rfl⟩
  · simpa only [iteratedDeriv_zero,E,classicalResponsePhase_zero] using jets 0 (by decide)
  · simpa only [iteratedDeriv_one] using jets 1 (by decide)

end QG.Scalar.Fields

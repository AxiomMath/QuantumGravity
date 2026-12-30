import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreJets
import QG.Scalar.Dynamics.Einstein.Rotations.RotationFit

/-! The third-order price and exact first derivative of the marked response phase. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open private ellPhase_iteratedDeriv ellPhase_scaled_history_jet
  from QG.Scalar.Dynamics.Einstein.Fluctuations.CentreJets

set_option autoImplicit false

/-- The third-order price of each fitted centre gives a third-order price
for the phase on the same ball. -/
theorem ResponseControlBall.phase_third {s : TestsAtMarks} {L r : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp} (h : ResponseControlBall s L r Y) (c : Constants) :
    let p := responseCentrePhase s Y c
    (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ContDiffAt ℝ 3 (p n) u) ∧
      ∃ C : ℕ → ℝ, (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ‖iteratedDeriv 3 (p n) u‖ ≤ C n) ∧
        Tendsto (fun n => C n * r n) atTop (𝓝 0) := by
  dsimp only
  induction s with
  | nil =>
    change (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n), ContDiffAt ℝ 3 (fun _ : ℝ => (0 : ℝ)) u) ∧
      ∃ C : ℕ → ℝ,
        (∀ᶠ n in atTop, ∀ u ∈ Icc (-r n) (r n),
          ‖iteratedDeriv 3 (fun _ : ℝ => (0 : ℝ)) u‖ ≤ C n) ∧
        Tendsto (fun n => C n * r n) atTop (𝓝 0)
    refine ⟨.of_forall (fun _ _ _ => contDiffAt_const), fun _ => 0, .of_forall (fun _ u _ => ?_), ?_⟩
    · rw [iteratedDeriv_fun_const_zero, norm_zero]
    · simpa only [zero_mul] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | cons a s ih =>
    have hs : ResponseControlBall s L r Y :=
      ⟨h.positive, h.shrinks, h.slow, fun d hd => h.third d (List.mem_cons_of_mem _ hd)⟩
    obtain ⟨hSmooth, C, hBound, hCost⟩ := h.third a List.mem_cons_self
    obtain ⟨hRest, D, hRestBound, hRestCost⟩ := ih hs
    let Z (n : ℕ) (u : ℝ) := coordinates 0 (Y n a.1 u)
    let f (n : ℕ) (u : ℝ) := ellPhase c a.2 (Z n u)
    have hPhaseSmooth {n : ℕ} {u : ℝ} (hz : ContDiffAt ℝ 3 (Z n) u) :
        ContDiffAt ℝ 3 (f n) u :=
      (ellPhase c a.2).contDiff.contDiffAt.comp u hz
    refine ⟨?_, fun n => ‖ellPhase c a.2‖ * C n + D n, ?_, ?_⟩
    · filter_upwards [hSmooth, hRest] with n hz hp u hu
      exact (hPhaseSmooth (hz u hu)).add (hp u hu)
    · filter_upwards [hSmooth, hBound, hRest, hRestBound] with n hz hC hp hD u hu
      have hMap : iteratedDeriv 3 (f n) u = ellPhase c a.2 (iteratedDeriv 3 (Z n) u) := by
        change iteratedDeriv 3 (ellPhase c a.2 ∘ Z n) u = _
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
          (ellPhase c a.2).iteratedFDeriv_comp_left (hz u hu) le_rfl,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
      change ‖iteratedDeriv 3 (fun t => f n t + responseCentrePhase s Y c n t) u‖ ≤ _
      rw [iteratedDeriv_fun_add (hPhaseSmooth (hz u hu)) (hp u hu), hMap]
      exact (norm_add_le _ _).trans (add_le_add
        (((ellPhase c a.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg _)))
        (hD u hu))
    · simpa only [add_mul, mul_assoc, mul_zero, add_zero] using
        (hCost.const_mul ‖ellPhase c a.2‖).add hRestCost

/-- The rotations fix the vacuum phase and give the classical first derivative
at zero for the entire ordered list of marks. -/
theorem ResponseControlBall.phase_first {c : Constants} {s : TestsAtMarks} {L r : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp} (h : ResponseControlBall s L r Y) {x : Realized c}
    {A : Shear c} {S : Sectors x.H} {U : Unitary x.H x.H} {K : ℝ}
    (e : Canonical.Background x) (hRot : ResponseRotations x A S U s L r K Y) :
    ∀ᶠ n in atTop, responseCentrePhase s Y c n 0 = 0 ∧
      deriv (responseCentrePhase s Y c n) 0 = deriv (classicalResponsePhase e s) 0 := by
  induction s with
  | nil => exact .of_forall fun _ => ⟨rfl, rfl⟩
  | cons a s ih =>
    have hs : ResponseControlBall s L r Y :=
      ⟨h.positive, h.shrinks, h.slow, fun d hd => h.third d (List.mem_cons_of_mem _ hd)⟩
    have hRotRest : ResponseRotations x A S U s L r K Y :=
      ⟨hRot.1, fun d hd => hRot.2 d (List.mem_cons_of_mem _ hd)⟩
    obtain ⟨hSmooth, _⟩ := h.third a List.mem_cons_self
    filter_upwards [hRot.first e h.positive a List.mem_cons_self, h.positive, hSmooth,
      (hs.phase_third c).1, ih hs hRotRest] with n hFirst hr hZ hRestSmooth hRest
    let Z (t : ℝ) := coordinates 0 (Y n a.1 t)
    let E (t : ℝ) := coordinates 0 (Canonical.follow e (scaled t a.1))
    let f (t : ℝ) := ellPhase c a.2 (Z t)
    let F (t : ℝ) := ell c (amplitude c.hbar a.2) (Canonical.follow e (scaled t a.1))
    have hZero : (0 : ℝ) ∈ Icc (-r n) (r n) := ⟨neg_nonpos.mpr hr.le, hr.le⟩
    have hZ₂ : ContDiffAt ℝ 2 Z 0 := (hZ 0 hZero).of_le (by norm_num)
    have hf₀ : f 0 = 0 := by
      change ellPhase c a.2 (Z 0) = 0
      rw [show Z 0 = E 0 from hFirst.1, show E 0 = 0 from response_history_zero e a.1, map_zero]
    have hf₁ : deriv f 0 = deriv F 0 := calc
      _ = ellPhase c a.2 (deriv Z 0) := by
        simpa only [iteratedDeriv_one] using ellPhase_iteratedDeriv c a.2 hZ₂ (k := 1) (by norm_num)
      _ = ellPhase c a.2 (deriv E 0) := congrArg _ hFirst.2
      _ = _ := by
        simpa only [iteratedDeriv_one] using ellPhase_scaled_history_jet e a (k := 1) (by norm_num)
    have hfDiff : DifferentiableAt ℝ f 0 :=
      (ellPhase c a.2).differentiableAt.comp 0 (hZ₂.differentiableAt (by norm_num))
    have hRestDiff := (hRestSmooth 0 hZero).differentiableAt (by norm_num)
    refine ⟨?_, ?_⟩
    · change f 0 + responseCentrePhase s Y c n 0 = 0
      rw [hf₀, hRest.1, add_zero]
    · change deriv (fun t => f t + responseCentrePhase s Y c n t) 0 =
        deriv (fun t => F t + classicalResponsePhase e s t) 0
      rw [deriv_fun_add hfDiff hRestDiff, deriv_fun_add
        ((scaled_history_ell_contDiffAt e a.1 a.2).differentiableAt (by simp))
        ((classicalResponsePhase_contDiffAt e s).differentiableAt (by simp)), hf₁, hRest.2]

end QG.Scalar.Fields

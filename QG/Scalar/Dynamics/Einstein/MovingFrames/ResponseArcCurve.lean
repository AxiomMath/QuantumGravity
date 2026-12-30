import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcVelocity
import QG.Scalar.Dynamics.Einstein.Response.ResponsePathPrice
import QG.Scalar.Dynamics.Einstein.Response.ResponseLabelDerivative

/-! Three derivatives of each signed colour in the weighted topology.
Only the fixed-order estimates can start at different scales. The
smooth representatives themselves work at every order on one tail. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_lower_label)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {I : ℕ → Finset ℕ} {L : ℕ → ℝ}
    {x : ℕ → ℝ → Amp} {f : ℕ → ℝ → ℝ → Amp}

theorem ResponseArc.price (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) {m : ℕ} (hm : 2 ≤ m) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (responseRoot W (L n)) →
      ∀ s ∈ Icc (-1:ℝ) 1, ResponseCurveBound (responseRoot W (L n)) K
        (fun t => responseLabel m (f n t s)) u := by
  obtain ⟨D,hD,hx⟩ := h.entry.price m
  obtain ⟨K,hK,hPath⟩ := response_path_price (E := RealFrameAmbient) hD
  let G := responseRoot W ∘ L
  have hsmall : Tendsto (fun n => 8*D*(G n * responseWidth (G n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (response_width_root (G := G) (response_root_large W hL)).const_mul (8*D)
  refine ⟨K,hK,?_⟩
  filter_upwards [h.equation hw hL hm,hx,hsmall.eventually_lt_const zero_lt_one]
    with n ⟨B,hB,hb⟩ hx hsmall u hu
  refine hPath B (f := fun t s => responseLabel m (f n t s)) hB (hx u hu) ?_
  filter_upwards [response_near hu] with t ht
  obtain ⟨h₀,hd⟩ := hb t ht
  refine ⟨h₀,?_,fun s hs => ⟨(hd s hs).1.trans ?_,(hd s hs).2⟩⟩
  · rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg _)) (by positivity)) hsmall
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx t ht).value (by norm_num)

private theorem response_bound_lower {p : ℝ → Amp} {G D u : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hp : ∀ᶠ t in 𝓝 u, Amplitude (p t) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (p t)))
    (hs : ∀ m, ContDiffAt ℝ 3 (fun t => responseLabel m (p t)) u)
    (h : ResponseCurveBound G D (fun t => responseLabel j (p t)) u) :
    ResponseCurveBound G D (fun t => responseLabel i (p t)) u := by
  have hMono (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedDeriv k (fun t => responseLabel i (p t)) u‖ ≤
        ‖iteratedDeriv k (fun t => responseLabel j (p t)) u‖ := by
    obtain ⟨d,hd,hw⟩ := response_label_derivative hp hs hk
    unfold responseLabel
    rw [← (hw i).2,← (hw j).2,ampLp_norm (hw i).1,ampLp_norm (hw j).1]
    exact (newton_lower_label hij hd (hw j).1).2
  refine ⟨hs i,?_,(hMono 1 (by decide)).trans h.first,
    (hMono 2 (by decide)).trans h.second,(hMono 3 le_rfl).trans h.third⟩
  simpa only [iteratedDeriv_zero] using (hMono 0 (by decide)).trans
    (by simpa only [iteratedDeriv_zero] using h.value : ‖iteratedDeriv 0
      (fun t => responseLabel j (p t)) u‖ ≤ D * |u|)

theorem ResponseArc.curve (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    ResponseCurve (responseRoot W ∘ L) (fun n u => f n u s) := by
  obtain ⟨_,_,h₂⟩ := h.price hw hL (m := 2) le_rfl
  have hReg : ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (responseRoot W (L n)) →
      Amplitude (f n u s) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (f n u s)) ∧
        ContDiffAt ℝ 3 (fun t => responseLabel m (f n t s)) u := by
    filter_upwards [h.motion,h.lift,h₂,h.entry.regular] with n ⟨_,hn⟩ lift price hx u hu
    obtain ⟨hf,_,hfW,_⟩ := hn u hu
    refine ⟨hf s,fun m => ⟨hfW s m,?_⟩⟩
    obtain ⟨T,hT⟩ := lift m
    have hx' := (hx u hu).2
    have hDiff := (price u hu s hs).smooth.sub (hx' 2).2
    apply ((hx' m).2.add (T.contDiff.contDiffAt.comp u hDiff)).congr_of_eventuallyEq
    exact (response_near hu).mono fun t ht => hT t ht s hs
  refine ⟨hReg,fun m => ?_⟩
  obtain ⟨D,hD,hp⟩ := h.price hw hL (le_max_left 2 m)
  refine ⟨D,hD,?_⟩
  filter_upwards [hReg,hp] with n reg price u hu
  exact response_bound_lower (p := fun t => f n t s) (le_max_right ..)
    ((response_near hu).mono fun t ht => ⟨(reg t ht).1,fun j => ((reg t ht).2 j).1⟩)
    (fun j => ((reg u hu).2 j).2) (price u hu s hs)

end QG.Scalar.Dynamics.Einstein

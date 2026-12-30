import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentres
import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadCut
import QG.Scalar.Dynamics.Einstein.MovingFrames.UniformFree
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingBand
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! The broad comparison on the actual ordered response. The forward
run is tested separately at each probe on the same incident vector. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {L r b R : ℕ → ℝ} {w : Field x}
    {e : Canonical.Background x} {s : TestsAtMarks} {y : ℕ → History → ℝ → Amp}

theorem response_price_max {C K : ℕ → ℝ}
    (hC : subpower atTop L C 0) (hK : subpower atTop L K 0) :
    subpower atTop L (fun n => max (C n) (K n)) 0 := by
  intro p hp
  filter_upwards [hC p hp,hK p hp] with n hc hk
  rcases le_total (C n) (K n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem response_list_price (hL : Tendsto L atTop atTop)
    (P : History × Label → ℕ → ℝ → Prop) (hP : ∀ a n, Monotone (P a n))
    (h : ∀ a ∈ s, ∃ C : ℕ → ℝ, subpower atTop L C 0 ∧
      ∀ᶠ n in atTop, 0 ≤ C n ∧ P a n (C n)) :
    ∃ C : ℕ → ℝ, subpower atTop L C 0 ∧ ∀ᶠ n in atTop, 0 ≤ C n ∧ ∀ a ∈ s, P a n (C n) := by
  induction s with
  | nil => exact ⟨_,response_constant_cost hL 0,.of_forall (by simp)⟩
  | cons a s ih =>
    obtain ⟨A,hA,hFirst⟩ := h a List.mem_cons_self
    obtain ⟨B,hB,hRest⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨_,response_price_max hA hB,?_⟩
    filter_upwards [hFirst,hRest] with n ha hb
    refine ⟨ha.1.trans (le_max_left _ _),?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hP _ _ (le_max_left _ _) ha.2
    · exact hP _ _ (le_max_right _ _) (hb.2 d hd)

/-- The first-energy bound is extracted uniformly from the signed
flight on individual columns. No particle-count support is imposed. -/
theorem response_values_of_flight
    (h : ∀ a ∈ s, (∀ᶠ n in atTop, X 0 (y n a.1 (b n))) ∧
      ResponseFlight w L b a.1 (fun n d => y n d (b n)))
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hb : SmallSignal L b)
    (hR : subpower atTop L R 0) (hR₁ : ∀ᶠ n in atTop, 1 ≤ R n) :
    ∃ M : ℕ → ℝ, subpower atTop L M 0 ∧ ∀ᶠ n in atTop, 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        ‖quantumResponse w s (L n) (b n) v - cis (responseCentrePhase s y c n (b n)) • v‖ ≤
          M n / L n * ‖v‖ := by
  let Y (n : ℕ) (d : History) := y n d (b n)
  let U (a : History × Label) := responseReached w L b a.1 Y
  let P (a : History × Label) (n : ℕ) (M : ℝ) :=
    X 0 (Y n a.1) ∧ Amplitude (toAmp c (Y n a.1)) ∧
      ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        x.F.energy.graphBound 1 (U a n v) (M * ‖v‖)
  have hMono (a n) : Monotone (P a n) := by
    intro A D hAD hA
    refine ⟨hA.1,hA.2.1,fun v hv => ?_⟩
    obtain ⟨z,hz,hn⟩ := hA.2.2 v hv
    exact ⟨z,hz,hn.trans (mul_le_mul_of_nonneg_right hAD (norm_nonneg _))⟩
  have hMark (a) (ha : a ∈ s) : ∃ C : ℕ → ℝ, subpower atTop L C 0 ∧
      ∀ᶠ n in atTop, 0 ≤ C n ∧ P a n (C n) := by
    obtain ⟨hX,hFlight⟩ := h a ha
    obtain ⟨C,hC,hColumn⟩ := response_uniform_free (x := x) hb.1 hR hR₁ (U a)
      (hFlight.reached hx hb.1 hJ)
    refine ⟨C,hC,?_⟩
    filter_upwards [hX,hFlight.2.1 a.1.length le_rfl,hColumn] with n hX hAmp hIn
    rw [List.take_length] at hAmp
    exact ⟨hIn.1,hX,hAmp,hIn.2⟩
  obtain ⟨K,hK,hLab⟩ := response_list_price (s := s) hb.1 P hMono hMark
  obtain ⟨C,hC,hCut⟩ := response_broad_cut_value w hx hF s
  refine ⟨_,closing_pair_subpower_mul hb.1 (response_constant_cost hb.1 C) hK,?_⟩
  filter_upwards [hb.1.eventually hCut,hb.1.eventually_gt_atTop 0,hLab] with n hCut hn hLab
  refine ⟨mul_nonneg (zero_le_one.trans hC) hLab.1,fun v hv => ?_⟩
  apply hCut (b n) (Y n) v (K n) hLab.1
  intro a ha
  obtain ⟨hX,hAmp,hGraph⟩ := hLab.2 a ha
  refine ⟨hX,hAmp,U a n v,hGraph v hv,?_⟩
  simp only [U,responseReached,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    sub_self,norm_zero]
  exact mul_nonneg (div_nonneg hLab.1 hn.le) (norm_nonneg _)

/-- Apply the signed-flight value bound to a family of response centres. -/
theorem ResponseCentres.values (h : ResponseCentres w e s L r y)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hb : SmallSignal L b)
    (hR : subpower atTop L R 0) (hR₁ : ∀ᶠ n in atTop, 1 ≤ R n) :
    ∃ M : ℕ → ℝ, subpower atTop L M 0 ∧ ∀ᶠ n in atTop, 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        ‖quantumResponse w s (L n) (b n) v - cis (responseCentrePhase s y c n (b n)) • v‖ ≤
          M n / L n * ‖v‖ :=
  response_values_of_flight (h.flight b hb) hx hF hJ hb hR hR₁

end QG.Scalar.Fields

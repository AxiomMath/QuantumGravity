import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentreValues
import QG.Scalar.Dynamics.Einstein.Response.BroadFromValues
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseBands
import QG.Scalar.Dynamics.Einstein.MovingFrames.LowSmall
import QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

/-! The marked response from the vacuum through L^(9/10).
The reference strength is on the small segment, with the actual
signed strength kept whenever it already lies there. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {s : TestsAtMarks} {L b t r : ℕ → ℝ} {y : ℕ → History → ℝ → Amp}

/-- `sp:II:small-columns`. Only the small segment uses operated columns. The remaining
comparisons are at the level of fitted centres and undifferentiated signed waits. -/
def ResponseFit (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks) : Prop :=
  ∀ L : ℕ → ℝ, Tendsto L atTop atTop →
    ∃ r y, ResponseCentres w e s L r y ∧
      ∀ t, SmallSignal L t → (∀ᶠ n in atTop, |t n| ≤ r n) →
        ∃ M, subpower atTop L M 0 ∧ ∀ᶠ n in atTop, 0 ≤ M n ∧
          ResponseOperated w s (L n) (t n) (M n) (responseCentrePhase s y c n)

private theorem ResponseCentres.three_values (h : ResponseCentres w e s L r y)
    {a : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hw : ComovingWaits x)
    (hb : SmallSignal L b) (ht : SmallSignal L t)
    {R : ℕ → ℝ} (hR : subpower atTop L R 0)
    (hWindow : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ (L n)^(2/3 : ℝ)) :
    ∃ M, subpower atTop L M 0 ∧ ∀ᶠ n in atTop, 0 ≤ M n ∧
      ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        ‖quantumResponse w s (L n) (b n) v - cis (responseCentrePhase s y c n (b n)) • v‖ ≤
          M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) (t n) v - cis (responseCentrePhase s y c n (t n)) • v‖ ≤
          M n / L n * ‖v‖ ∧
        ‖quantumResponse w s (L n) 0 v - v‖ ≤ M n / L n * ‖v‖ := by
  have hOne := hWindow.mono fun _ hn => hn.1
  obtain ⟨A,hA,hbV⟩ := h.values hx hF hJ hb hR hOne
  obtain ⟨D,hD,htV⟩ := h.values hx hF hJ ht hR hOne
  obtain ⟨K,hK,hZero⟩ := response_comoving_marked w a S B hx hF hw hJ s
  have hZ := closing_pair_subpower_mul hb.1 (response_constant_cost hb.1 K) hR
  let M (n : ℕ) := max (max (A n) (D n)) (K * R n)
  refine ⟨M,response_price_max (response_price_max hA hD) hZ,?_⟩
  filter_upwards [hb.1.eventually_ge_atTop 1,hb.1.eventually hZero,hbV,htV,hWindow]
    with n hn hZero hA hD hWindow
  have ha : A n ≤ M n := (le_max_left _ _).trans (le_max_left _ _)
  have hd : D n ≤ M n := (le_max_right _ _).trans (le_max_left _ _)
  have hSqrt : Real.sqrt (R n) ≤ R n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le hWindow.1 (by norm_num)
  have hz : K * Real.sqrt (R n) ≤ M n :=
    (mul_le_mul_of_nonneg_left hSqrt hK).trans (le_max_right _ _)
  have hRL : R n ≤ L n := hWindow.2.trans (Real.rpow_le_self_of_one_le hn (by norm_num))
  have hn₀ := zero_le_one.trans hn
  refine ⟨hA.1.trans ha,fun v hv => ?_⟩
  have mono {P : ℝ} (hP : P ≤ M n) : P / L n * ‖v‖ ≤ M n / L n * ‖v‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP hn₀) (norm_nonneg _)
  refine ⟨(hA.2 v hv).trans (mono ha),(hD.2 v hv).trans (mono hd),?_⟩
  have hv' := hv.mono fun _ hv => hv.trans (le_mul_of_one_le_left
    (zero_le_one.trans hWindow.1) (by norm_num : (1:ℝ) ≤ 2))
  have h0 := (hZero (R n) hWindow.1 hRL v hv').1
  rw [← mul_div_assoc] at h0
  exact h0.trans (mono hz)

/-- For every shrinking signal, the comparison at the clipped strength
pays for the linear subtraction at every larger strength. -/
theorem response_low_of_centres (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hw : ComovingWaits x)
    (s : TestsAtMarks) (hFit : ResponseFit w e s) : ResponseLowPrice w e s := by
  intro D hD L b hb
  obtain ⟨r,y,h,hOp⟩ := hFit L hb.1
  let small (n : ℕ) := |b n| ≤ r n
  let t (n : ℕ) := if small n then b n else r n
  have hRange : ∀ᶠ n in atTop, |t n| ≤ r n := by
    filter_upwards [h.positive] with n hn
    dsimp only [t]
    split
    · assumption
    · exact (abs_of_pos hn).le
  have htLim : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h.shrinks
    simpa only [Real.norm_eq_abs] using hRange
  have ht : SmallSignal L t := by
    refine ⟨hb.1,tendsto_nhdsWithin_iff.mpr ⟨htLim,?_⟩⟩
    filter_upwards [h.positive,hb.2.eventually self_mem_nhdsWithin] with n hn hb₀
    change t n ≠ 0
    dsimp only [t]
    split
    · exact hb₀
    · exact hn.ne'
  obtain ⟨M,hM,hOperated⟩ := hOp t ht hRange
  obtain ⟨α,hα,hAtT⟩ := response_low_small w e s D hD ht (fun _ => True)
    (responseCentrePhase s y c) (by simpa only [ite_true] using h.jets htLim hRange)
    hM (hOperated.mono fun _ ho _ => ho)
  simp only [true_implies] at hAtT
  obtain ⟨⟨C,hC,hSlope⟩,γ,hγ,hInterior⟩ :=
    response_comoving_band w e a S B hx hF hJ hw s D hD hb
  obtain ⟨R,hTop,hR,hWindow⟩ := response_broad_window hb.1 hC h.slow
  obtain ⟨K,hK,hThree⟩ := h.three_values hx hF hJ hw hb ht hR
    (hWindow.mono fun _ hn => ⟨hn.1,hn.2.1⟩)
  obtain ⟨β,hβ,hBroad⟩ := response_broad_from_values w e s D hD hb ht small hR hTop
    hWindow hK (h.divided hb) (h.divided ht) hSlope (by
      filter_upwards [h.positive,hThree] with n hn hv hs
      have he : t n = r n := ite_eq_right hs
      exact ⟨he.symm ▸ hn,he.le.trans (le_of_not_ge hs),by rw [he],hv⟩)
    ⟨α,hα,hAtT⟩
  refine ⟨fun n => α n + β n + γ n,by simpa using (hα.add hβ).add hγ,?_⟩
  filter_upwards [hb.1.eventually_ge_atTop 1,hAtT,hBroad,hInterior]
    with n hn hT hB hI
  have hAB := add_nonneg hT.1 hB.1
  refine ⟨add_nonneg hAB hI.1,fun v z hv hz =>
    response_lowBand_of_interior w e s D hn hAB hI.1 (hD _ hn) ?_ hI.2 hv hz⟩
  intro u q hu hq
  by_cases hs : small n
  · have hSmall := hT.2 u q hu hq
    rw [show t n = b n from ite_eq_left hs] at hSmall
    exact hSmall.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.1) (norm_nonneg _))
  · exact (hB.2 hs u q hu hq).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hT.1) (norm_nonneg _))

end QG.Scalar.Fields

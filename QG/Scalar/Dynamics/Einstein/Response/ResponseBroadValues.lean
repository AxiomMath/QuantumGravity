import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadCut
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreJets
import QG.Scalar.Dynamics.Einstein.Response.HistoryQuadratic
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadDatum
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadReached

/-! The phase and norm comparison on the bottom band from the same fitted endpoints. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false

/-- The marked endpoints supply both the classical quadratic coefficient
and a uniform approximation of the quantum response by their phase. -/
theorem response_broad_datum_of_runs {c : Constants} {x : Realized c} (w : Field x)
    {e : Canonical.Background x} {s : TestsAtMarks} {L b : ℕ → ℝ}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hJ : ComovingPrice x x.J.symm) (hb : SmallSignal L b)
    (h : ∃ y : ℕ → History → Amp, ∀ a ∈ s,
        let d := a.1
        (∀ᶠ n in atTop, X 0 (y n d) ∧ Amplitude (toAmp c (y n d))) ∧
          Tendsto (fun n => xNorm 0 (y n d - Canonical.follow e (scaled (b n) d)) / (b n)^2)
            atTop (𝓝 0) ∧
          ∃ V, QG.Scalar.Dynamics.Radiation.BroadComparison x L
            (fun n => cutRun w (L n) (scaled (b n) d) (y n d)) V) :
    ResponseBroadDatum w e s L b := by
  obtain ⟨y, hy⟩ := h
  let Y (n : ℕ) (d : History) (_ : ℝ) := coordinates 0 (y n d)
  refine ⟨fun n => fittedResponsePhase c s Y n (b n), ?_, ?_⟩
  · apply response_phase_quadratic_from_centres e s
    intro a ha
    obtain ⟨hEnds, hFit, _⟩ := hy a ha
    exact response_history_quadratic e a.1 hb.2 (hEnds.mono fun _ hn => hn.1) hFit
  · intro R hR hR₁
    have hMark (a : History × Label) (ha : a ∈ s) :
        ∀ᶠ n in atTop, X 0 (y n a.1) ∧ Amplitude (toAmp c (y n a.1)) ∧
          ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
            ∃ u, x.F.energy.graphBound 1 u ((L n)^(1/4 : ℝ) * ‖v‖) ∧
              ‖run w (L n) (scaled (b n) a.1) (x.F.scaling (L n) v) -
                cutFrame w (L n) (y n a.1) u‖ ≤ (L n)^(-3/4 : ℝ) * ‖v‖ := by
      obtain ⟨hEnds, _, V, hRun⟩ := hy a ha
      filter_upwards [hEnds, response_broad_reached w hb.1 hJ hR hR₁ hRun]
        with n hEnd hReached
      exact ⟨hEnd.1, hEnd.2, hReached⟩
    obtain ⟨C, _, hCut⟩ := response_broad_cut_value w hx hF s
    have hGrow := Tendsto.eventually_ge_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hb.1) (C*4)
    filter_upwards [hb.1.eventually_ge_atTop 1, hb.1.eventually hCut, hGrow,
      (List.finite_toSet s).eventually_all.mpr hMark] with n hn hCut hC hMarks
    intro v hv
    have hLpos := zero_lt_one.trans_le hn
    have hM := Real.rpow_nonneg hLpos.le (1/4 : ℝ)
    have hRate : (L n)^(-3/4 : ℝ) = (L n)^(1/4 : ℝ) / L n := calc
      _ = (L n)^(1/4 - 1 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_sub hLpos, Real.rpow_one]
    refine (hCut (b n) (y n) v _ hM (fun a ha => ?_)).trans ?_
    · obtain ⟨hX, hAmp, hReached⟩ := hMarks a ha
      simpa only [hRate] using
        (show X 0 (y n a.1) ∧ Amplitude (toAmp c (y n a.1)) ∧ _ from
          ⟨hX, hAmp, hReached v hv⟩)
    · have hAbsorb : C*4 * (L n)^(1/4 : ℝ) ≤ (L n)^(1/2 : ℝ) := calc
        _ ≤ (L n)^(1/4 : ℝ) * (L n)^(1/4 : ℝ) := mul_le_mul_of_nonneg_right hC hM
        _ = _ := by rw [← Real.rpow_add hLpos]; norm_num
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      rw [div_mul_eq_mul_div,mul_right_comm]
      exact div_le_div_of_nonneg_right hAbsorb hLpos.le

end QG.Scalar.Fields

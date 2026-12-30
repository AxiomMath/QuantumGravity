import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeInner
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeOuter
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeWindow
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeBand
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeLocal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellFree

/-! `sp:II:letters`. Split the cutoff label at the intermediate band. The exterior piece
fixes the original band, the interior piece fixes the complement of the enlarged band.
Their Weyl phase is one. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem probe_split (c : Constants) {f : Amp} (hf : Amplitude f)
    {H V : Set Space3} (hH : MeasurableSet H) (hV : MeasurableSet V) :
    let W := (lateShear c).W completedSectors whiteBasis
    ∀ v, W (H.indicator f) v = W ((H ∩ V).indicator f) (W ((H ∩ Vᶜ).indicator f) v) := by
  intro W v
  let g := (H ∩ V).indicator f
  let u := (H ∩ Vᶜ).indicator f
  have hZero : pairAmp g u = 0 := local_pair_zero (V := V)
    (ae_of_all _ fun _ hk => indicator_of_notMem (fun h => hk h.2) _)
    (ae_of_all _ fun _ hk => indicator_of_notMem (fun h => h.2 hk) _)
  have hSum : g + u = H.indicator f := by
    funext k
    by_cases hk : k ∈ V <;> by_cases hh : k ∈ H <;> simp [g,u,hk,hh]
  have hPhase : ordinaryPhase g u = 1 := real_phase (by
    rw [← pair_conj g u,hZero,map_zero])
  have he := (lateShear c).W_mul completedSectors whiteBasis (f := g) (g := u)
    (amplitude_indicator hf (hH.inter hV)) (amplitude_indicator hf (hH.inter hV.compl)) v
  rw [hPhase,one_smul,hSum] at he
  exact he.symm

theorem cutProbe_filling {c : Constants} (z : Label) {C θ θ' α β η N : ℝ}
    (hC : 1 ≤ C) (hθ : 0 < θ) (hGap : θ < θ') (hθ' : θ' < 1/10000)
    (hα : β < α) (hβ : η < β) (hη : 0 < η) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint,
      ShiftOuterStep c (d^(3/20:ℝ)) (cutProbe c z d a) (3*d^(-N))
        (ShiftOuterFilling c C C d 0 θ' α β)
        (ShiftOuterFilling c (4*C) (4*C) d 0 θ (α+η) (β-η)) := by
  let t := η/2
  have ht : 0 < t := half_pos hη
  have ha : α+t+t = α+η := by dsimp only [t]; ring
  have hb : β-t-t = β-η := by dsimp only [t]; ring
  have hC₀ := zero_lt_one.trans_le hC
  have hW : C ≤ 4*C := by linarith only [hC]
  filter_upwards [eventually_ge_atTop (1:ℝ),probePiece_tt (c := c) z,
    probeBand_local_compl (c := c) hC ht (show t < β by linarith) hα,
    probeBand_local (c := c) hC ht (show t < β-t by linarith) (show β-t < α+t by linarith),
    probeOuter_filling (c := c) z hC hθ hGap hθ' hN,
    probePiece_window (c := c) z hC (sub_pos.mpr hβ) N]
    with d hd hTT hOut hIn outer window a
  rw [ha,hb] at hIn
  let H : Set Space3 := {k | ‖k‖ ≤ d^(2/25:ℝ)}
  let V := probeBand c C d (α+t) (β-t)
  let g := (H ∩ V).indicator (probeLeg c z a)
  let u := (H ∩ Vᶜ).indicator (probeLeg c z a)
  let W := (lateShear c).W completedSectors whiteBasis
  have hH : MeasurableSet H := measurableSet_le measurable_norm measurable_const
  have hV := probeBand_measurable c C d (α+t) (β-t)
  have hg := hH.inter hV
  have hu := hH.inter hV.compl
  have localOut : ProbeLocal c u (probeBand c C d α β)ᶜ :=
    hOut u (amplitude_indicator (probeLeg_valid z a) hu)
      (ae_of_all _ fun _ hk => indicator_of_notMem (fun h => h.2 hk) _)
  have localIn : ProbeLocal c g (probeBand c C d (α+η) (β-η)) :=
    hIn g (amplitude_indicator (probeLeg_valid z a) hg)
      (ae_of_all _ fun _ hk => indicator_of_notMem (fun h => hk h.2) _)
  have left := outer a hu α β localOut (hTT a hu inter_subset_left)
  have right := probeInner_filling (θ := θ) localIn (hTT a hg inter_subset_left)
    (window a hg (α+η) localIn)
  have both := left.trans (V := W g) (right.from_stronger fun _ hv =>
    shiftOuterFilling_widen hd (by positivity) hC₀.le le_rfl le_rfl
      (le_add_of_nonneg_right hη.le) (sub_le_self _ hη.le) hv)
    (by positivity [zero_le_one.trans hd])
  have split : ⇑(cutProbe c z d a) = fun v => W g (W u v) :=
    funext (probe_split c (probeLeg_valid z a) hH hV)
  rw [split,show 3*d^(-N) = d^(-N)+2*d^(-N) by ring]
  exact both.to_weaker fun _ hv => shiftOuterFilling_mono (zero_lt_one.trans_le hd)
    (by positivity) hC₀ le_rfl hW hv

end QG.Scalar.Dynamics.Radiation

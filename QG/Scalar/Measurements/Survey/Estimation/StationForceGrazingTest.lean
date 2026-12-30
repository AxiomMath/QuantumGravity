import QG.Scalar.Measurements.Survey.Estimation.StationForceLaw
import QG.Scalar.Measurements.Survey.Estimation.StationForceResidual
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLadder

/-! The hardware grazing compression passes the force graph test on the reached vacuum. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingQuadratureVector)

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.PilotSettings (linearCut synthesis)
open QG.Scalar.Geometry.DifferenceProof (amplitudeReal mapRealSum mapValid normCongr)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingCompression_eq grazingCompression_selfAdjoint
  grazingCompression_sharp_norm)
open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1250000

theorem stationForceGrazingTest (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ B ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {N : ℕ} {L C : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C) (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record) {y p u date E}, T.sites i r = .grazing y p u date E →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    (∀ side t, t ∈ bumpDates u (date side) →
      let G := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
      (∀ j, Amplitude (G j)) ∧ stationSynthesisBound G A ∧
        ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A ∧ normAmp (g t) ≤ A) →
    ∀ d ≥ (0:ℝ), (∀ t ∈ tsupport a.h,
      Real.sqrt a.P * normAmp (stationForceDisplacement S P β a t) ≤ d) →
    2*A^2*d^2 < C*a.P-2 →
    StationForceTest S T β F i r
      (B * ((1+d+2*A*Real.sqrt (C*a.P)) *
        (2*(C*(N:ℝ)^(3/4:ℝ))*(1+d)/(C*a.P-2-2*A^2*d^2))^k)) := by
  obtain ⟨B, hB, residual⟩ := stationForceResidual k A hA
  refine ⟨B, hB, ?_⟩
  intro c x w e b χ P N L C S T β F hF i r y p u date E hs a g hContinuous hAxes d hd hPrefix hGap
  let cap := C*(a.P : ℝ)
  let gap := cap-2-2*A^2*d^2
  have hGapPos : 0 < gap := sub_pos.mpr hGap
  have hCap : 0 ≤ cap := by
    have h : 0 ≤ 2*A^2*d^2 := by positivity
    change 2*A^2*d^2 < cap-2 at hGap
    linarith
  have hg (t : ℝ) : Amplitude (g t) :=
    mapValid (S [(P.z β.val,t)]).continuous.2 (a.valid.2.2 t)
  obtain ⟨hPath, _, _⟩ := stationForceIntegral g a.h a.forward.le hg a.valid.2.1 hContinuous
  have hWindow := grazingWindow_data T i r hs
  have hSupport : tsupport a.h ⊆ bumpDates u (date false) ∪ bumpDates u (date true) := by
    change tsupport (T.arms i r).h ⊆ _
    rw [hWindow.2.1.2.2.2.2]
    exact tsupport_sub (fun s => u (s-date false)) (fun s => u (s-date true))
  unfold StationForceTest
  rw [hs]
  dsimp only
  intro V hV j t ht z hz
  let side := decide (t ∉ bumpDates u (date false))
  have hSide : t ∈ bumpDates u (date side) := by
    by_cases ht₀ : t ∈ bumpDates u (date false)
    · have he : side = false := decide_eq_false (fun h => h ht₀)
      simpa only [he] using ht₀
    · have he : side = true := decide_eq_true ht₀
      rw [he]
      exact (hSupport ht).resolve_left ht₀
  let U := S [(P.z β.val,t)]
  let G := pilotBandAxes U (E side) (T.K i)
  let coeff := (E side).coefficients t
  let b' : Amp := ∑ l : AxisIndex (Fin (E side).n), coeff l.1 l.2 • G l
  let X := a.cut t * a.generator t * a.cut t
  let f := Real.sqrt j.val • stationForceDisplacement S P β a t
  let v := F.displacement f F.vac
  have hDisplacement : Amplitude (stationForceDisplacement S P β a t) := (hPath t).1
  have hf : Amplitude f := amplitudeReal _ hDisplacement
  have hfBound : normAmp f ≤ d := by
    change normAmp (Real.sqrt j.val • stationForceDisplacement S P β a t) ≤ d
    rw [normAmp_real_smul _ hDisplacement, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ (hPrefix t ht)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le))
      (Real.sqrt_nonneg _)
  obtain ⟨hG, hSynth, hCoeff, hgNorm⟩ := hAxes side t hSide
  obtain ⟨_, _, _, hCount, _, hWindowAt, _, _⟩ := hWindow.1 side
  let q (l : AxisIndex (Fin (E side).n)) :=
    if l.2 then (E side).p (T.K i) l.1 else (E side).q (T.K i) l.1
  have hq (l : AxisIndex (Fin (E side).n)) : Amplitude (q l) := by
    rcases l with ⟨l, _ | _⟩
    · exact amplitudeReal _ (amplitude_valid c.quantum _)
    · exact amplitudeReal _ (amplitude_valid c.quantum _)
  have hLiteral : a.axis t = ∑ l, coeff l.1 l.2 • q l := by
    rw [(hWindowAt t hSide).2.2.1]
    simp only [synthesis, Fintype.sum_prod_type, Fintype.sum_bool, q, Bool.false_eq_true,
      ite_true, ite_false, coeff]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have hLabel : g t =ᵐ[volume] b' := by
    change U.inverse (a.axis t) =ᵐ[volume] b'
    rw [hLiteral]
    exact mapRealSum U.continuous.2 Finset.univ (fun l => coeff l.1 l.2)
      (fun l _ => hq l)
  have hb' : normAmp b' ≤ A := (normCongr hLabel).symm.trans_le hgNorm
  have hDiff : normAmp (g t-b') = 0 := by
    rw [normCongr (hLabel.sub Filter.EventuallyEq.rfl), sub_self, ← ampLp_norm zero_amplitude,
      ampLp_zero, norm_zero]
  obtain ⟨hCut, hEnd⟩ := grazingEndpoint_laws T i r hs side
  obtain ⟨hCutAt, hLaw⟩ := hEnd t hSide
  have hLinear : linearCut (E side).frame coeff cap (E side).cut X := by
    simpa only [X, a, hCutAt] using hLaw
  have hCompression := grazingCompression_eq _ _ _ _ _ hLinear
  have hSelfAdjoint : IsSelfAdjoint X := by
    rw [hCompression]
    exact grazingCompression_selfAdjoint _ _ _ hCap hCut _
  have hNorm : ‖X‖ ≤ 2*A*Real.sqrt cap := by
    rw [hCompression]
    exact (grazingCompression_sharp_norm _ _ _ hCap hCut _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff zero_le_two) (Real.sqrt_nonneg _))
  have hCard : (Fintype.card (AxisIndex (Fin (E side).n)) : ℝ) ≤ 2*(C*(N:ℝ)^(3/4:ℝ)) := by
    calc
      _ = 2*((E side).n : ℝ) := by simp [AxisIndex, Fintype.card_prod, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCount zero_le_two
  have hErr := residual (E side).frame F hF (V side t) G f hf hG hSynth (hV side t)
    coeff (g t) (hg t) hb' (E side).cut X cap d hfBound hGap hCut hSelfAdjoint hLinear z hz
  change ‖z - pullOp (V side t) X v‖ ≤ B * ((1+d)*normAmp (g t-b') + (1+d+‖X‖) *
    ((Fintype.card (AxisIndex (Fin (E side).n)) : ℝ)*(1+d)/gap)^k) at hErr
  rw [hDiff, mul_zero, zero_add] at hErr
  change ‖z - pullOp (V side t) X v‖ ≤ B * ((1+d+2*A*Real.sqrt cap) *
    (2*(C*(N:ℝ)^(3/4:ℝ))*(1+d)/gap)^k)
  refine hErr.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have hRatio : 0 ≤ (Fintype.card (AxisIndex (Fin (E side).n)) : ℝ)*(1+d)/gap := by
    positivity
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ hRatio
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity)) hGapPos.le) _)
    (pow_nonneg hRatio _) (by positivity)

end QG.Scalar.Measurements.Stations

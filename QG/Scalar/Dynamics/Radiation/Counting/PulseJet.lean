import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionTest
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDrift
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCentre

/-! First and second variations of the eleven letters of a pulse.
The first variation is kept as an exact annular representative. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

variable {c : Constants} {L t b G F : ℝ} {f g u v : Amp} {q j : ℕ}

def pulseLeading (T : ℝ) (a : Amp) (j : ℕ) : Amp :=
  if j ≤ 2 then 0 else if j ≤ 5 then a else if j ≤ 8 then freeFlight T a else 0

def pulseLab (L : ℝ) (f : Amp) : Amp := L • dilate L f

@[simp] theorem pulseLab_zero (L : ℝ) : pulseLab L 0 = 0 := by
  funext k i
  simp [pulseLab,dilate]

theorem pulseLab_valid (hL : 0 < L) (hf : Amplitude f) : Amplitude (pulseLab L f) :=
  line_valid (dilate_valid hL hf) L

theorem pulseLab_norm (hL : 0 < L) (hf : Amplitude f) : normAmp (pulseLab L f) = L*normAmp f := by
  rw [pulseLab,normAmp_real_smul L (dilate_valid hL hf),abs_of_pos hL,normAmp_dilate hL]

theorem pulseLab_flight (hL : 0 < L) (t : ℝ) (f : Amp) :
    freeFlight (L*t) (pulseLab L f) = pulseLab L (freeFlight t f) := by
  change freeFlight _ ((L:ℂ) • dilate L f) = (L:ℂ) • dilate L (freeFlight t f)
  rw [flight_smul,flight_dilate hL]

theorem pulseLeading_data (T : ℝ) (hf : Amplitude f) {δ M : ℝ}
    (hs : ∀ k, ‖k‖ ∉ Icc δ M → f k = 0) (j : ℕ) :
    Amplitude (pulseLeading T f j) ∧ normAmp (pulseLeading T f j) ≤ normAmp f ∧
      ∀ k, ‖k‖ ∉ Icc δ M → pulseLeading T f j k = 0 := by
  have hz : Amplitude 0 ∧ normAmp 0 ≤ normAmp f ∧
      ∀ k, ‖k‖ ∉ Icc δ M → (0 : Amp) k = 0 :=
    ⟨zero_amplitude,by rw [normAmp_zero]; exact Real.sqrt_nonneg _,fun _ _ => rfl⟩
  unfold pulseLeading
  split_ifs
  · exact hz
  · exact ⟨hf,le_rfl,hs⟩
  · exact ⟨freeFlight_valid T hf,(normAmp_flight T f).le,fun k hk => by
      funext i
      simp [freeFlight,hs k hk]⟩
  · exact hz

theorem pulseLeading_colour {T : ℝ} {a : Amp} (hj : j < 11) {i : Fin 2} {t : ℝ}
    (hs : innerPulseColourSlot j = some (i,t)) :
    pulseLeading T a (j+1) = pulseLeading T a j := by
  interval_cases j <;> first | rfl | simp [innerPulseColourSlot] at hs

theorem pulseLeading_kick (hL : 0 < L) (T : ℝ) (a : Amp) (hj : j = 2 ∨ j = 8) :
    pulseLab L (pulseLeading T a (j+1)) =
      innerPulseImpulseEdge T a L j + pulseLab L (pulseLeading T a j) := by
  rcases hj with rfl | rfl
  · norm_num [pulseLeading,innerPulseImpulseEdge]
    rfl
  · norm_num [pulseLeading,innerPulseImpulseEdge,← pulseLab_flight hL]
    exact (neg_add_cancel _).symm

theorem pulseLeading_wait (hL : 0 < L) (T : ℝ) (a : Amp) :
    pulseLab L (pulseLeading T a 6) = freeFlight (L*T) (pulseLab L (pulseLeading T a 5)) := by
  norm_num [pulseLeading,pulseLab_flight hL]

theorem pulseRegion_fixed {δ M : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ k : Space3, δ/L ≤ ‖k‖ → ‖k‖ ≤ M/L → k ∈ pulseRegion L 2 := by
  have hW : Tendsto pulseWidth atTop atTop :=
    tendsto_atTop_add_const_left atTop 1000 (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),hW.eventually_ge_atTop M,
    hW.eventually_ge_atTop δ⁻¹] with L hL hM hd k hk hk'
  have hl := zero_lt_one.trans_le hL
  have hw := pulseWidth_one hL
  have hw' := le_self_pow₀ hw (by decide : 2 ≠ 0)
  refine ⟨le_trans ?_ hk,hk'.trans (div_le_div_of_nonneg_right (hM.trans hw') hl.le)⟩
  rw [one_div,mul_inv,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((inv_le_comm₀ (by positivity) hδ).mpr (hd.trans hw')) hl.le

theorem pulseLab_support {δ M : ℝ} (hL : 0 < L)
    (h : ∀ k : Space3, δ/L ≤ ‖k‖ → ‖k‖ ≤ M/L → k ∈ pulseRegion L 2)
    (hs : ∀ k, ‖k‖ ∉ Icc δ M → f k = 0) :
    ∀ k ∉ pulseRegion L 2, pulseLab L f k = 0 := by
  intro k hk
  have h₀ : f (L • k) = 0 := hs _ (by
    rw [norm_smul,Real.norm_of_nonneg hL.le]
    intro he
    exact hk (h k ((div_le_iff₀ hL).mpr (by linarith [he.1]))
      ((le_div_iff₀ hL).mpr (by linarith [he.2]))))
  funext i
  simp [pulseLab,dilate,h₀]

/-- The laboratory coordinates include the full dilation factor. Both
remainders have the original strength as a factor even at zero. -/
structure PulseJet (L b G : ℝ) (q : ℕ) (u v X : Amp) : Prop where
  valid : Amplitude X
  support : ∀ k ∉ pulseRegion L q, X k = 0
  linear : Amplitude u
  second : Amplitude v
  firstError : normAmp (X - b • u) ≤ G*L*b^2
  secondError : normAmp (X - b • u - b^2 • v) ≤ G*L*|b|^3

theorem PulseJet.mono {X : Amp} (h : PulseJet L b G q u v X)
    (hL : 0 ≤ L) (hG : G ≤ F) : PulseJet L b F q u v X :=
  ⟨h.valid,h.support,h.linear,h.second,h.firstError.trans (by gcongr),
    h.secondError.trans (by gcongr)⟩

theorem PulseJet.bound {X : Amp} (h : PulseJet L b G q u v X)
    (hL : 0 ≤ L) (hSmall : G * |b| ≤ 1) (hu : normAmp u ≤ F*L) :
    normAmp X ≤ (F+1)*L*|b| := by
  have hz : G*L*b^2 ≤ L*|b| := by
    rw [← sq_abs b,show G*L*|b|^2 = (G * |b|)*(L*|b|) by ring]
    exact mul_le_of_le_one_left (by positivity) hSmall
  have hbu := line_valid h.linear b
  have hb' : normAmp (b • u) ≤ |b| * (F*L) := by
    rw [normAmp_real_smul b h.linear]
    gcongr
  have hTri := normAmp_add_bound (amplitude_sub h.valid hbu) hbu
  rw [sub_add_cancel] at hTri
  exact hTri.trans ((add_le_add (h.firstError.trans hz) hb').trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation

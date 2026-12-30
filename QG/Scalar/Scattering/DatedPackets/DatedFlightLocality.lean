import QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
import QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear

/-! A low leg confines the other legs of the white shear and the scheduled gap shell. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private cutoff_scale from QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale
open private affineLog_subpower gapWidth_le_stage from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem datedFlight_log_le {L : ℝ} (hL : 1 ≤ L) :
    Real.log (2 + L) ≤ Real.log 3 + Real.log L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hLp.ne']
  exact Real.log_le_log (by positivity) (by linarith)

private theorem datedFlight_log_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 12 + 4 * (Real.log 3 + Real.log L) ≤ L ^ ε := by
  have hlog₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have h := affineLog_subpower (A := 12 + 4 * Real.log 3)
    (by positivity) (by norm_num : (0 : ℝ) ≤ 4) ε hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L he hL
  refine ⟨hL, ?_⟩
  simp only [id_eq, zero_add] at he
  linarith only [(le_abs_self _).trans he]

private theorem datedFlight_of_mul_le {L x ε : ℝ} (hL : 0 < L) (h : x * L ≤ L ^ ε) :
    x ≤ L ^ (-1 + ε) := by
  rw [Real.rpow_add hL, Real.rpow_neg_one, inv_mul_eq_div]
  exact (le_div_iff₀ hL).mpr h

/-- Uniform pointwise locality on the support of the actual shear cutoff. -/
theorem datedFlight_cutoff_local (cut : ShearCut) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : Shell 3) (i j : Fin 3),
      cut.weight k ≠ 0 → ‖k i‖ ≤ 1 / L → ‖k j‖ ≤ L ^ (-1 + ε) := by
  filter_upwards [datedFlight_log_subpower hε] with L hL
  intro k i j hk hi
  obtain ⟨r, hr₀, hlarge, hsmall⟩ := cutoff_scale cut k hk
  have hr : 0 < r := (by positivity : 0 < (2 : ℝ) ^ cut.first).trans_le hr₀
  have hLp : 0 < L := zero_lt_one.trans_le hL.1
  have hlog₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hlogL := Real.log_nonneg hL.1
  have hj : ‖k j‖ * r ≤ 2 := by simpa only [mul_comm] using hlarge j
  apply datedFlight_of_mul_le hLp
  apply le_trans _ hL.2
  obtain hLr | hrL := le_total L r
  · have h := (mul_le_mul_of_nonneg_left hLr (norm_nonneg (k j))).trans hj
    linarith only [h, hlog₃, hlogL]
  · let q := Real.sqrt (Real.log (2 + r))
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hLo : L ≤ r * q := by
      have h : 1 ≤ r * q * (1 / L) :=
        (hsmall i).le.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg hr.le hq))
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hLp, one_mul] at h
      exact h
    have hlogr : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
    have hqlog : q ≤ 1 + Real.log (2 + r) := by
      have hsq : q ^ 2 = Real.log (2 + r) := Real.sq_sqrt hlogr
      nlinarith only [hsq, sq_nonneg (q - 1)]
    calc
      ‖k j‖ * L ≤ ‖k j‖ * (r * q) := mul_le_mul_of_nonneg_left hLo (norm_nonneg _)
      _ = (‖k j‖ * r) * q := (mul_assoc _ _ _).symm
      _ ≤ 2 * q := mul_le_mul_of_nonneg_right hj hq
      _ ≤ 12 + 4 * (Real.log 3 + Real.log L) := by
        have hlog := (Real.log_le_log (by positivity : 0 < 2 + r)
          (by linarith : 2 + r ≤ 2 + L)).trans (datedFlight_log_le hL.1)
        linarith only [hqlog, hlog, hlog₃, hlogL]

/-- The actual shear vanishes between a low input and a high input, with the
third input arbitrary. The support hypotheses use Lebesgue measure. -/
theorem datedFlight_shear_local {c : Constants} (A : Shear c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u v w : realFrameSpace,
      (∀ᵐ k : Space3 ∂volume, 1 / L < ‖k‖ → frameRep u k = 0) →
      (∀ᵐ k : Space3 ∂volume, ‖k‖ ≤ L ^ (-1 + ε) → frameRep v k = 0) →
      A.A u v w = 0 := by
  obtain ⟨_, K, _, _, _, _, _, hK, hA⟩ := rareReturn_supported_shear A
  filter_upwards [datedFlight_cutoff_local A.cut hε] with L hL
  intro u v w hu hv
  have hInt (s : Spins 3) :
      (∫ z, spinTriple (s 0) (s 1) (s 2) (fun k => K k s)
        (frameRep u) (frameRep v) (frameRep w) z) = 0 := by
    rw [← integral_zero (Space3 × Space3) ℂ]
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hu,
      (plane_leg_quasiMeasurePreserving 1).ae hv] with z hzu hzv
    by_cases hk : A.cut.weight (planeTriple z) = 0
    · simp only [spinTriple, hK _ _ hk, zero_mul]
    by_cases hlow : ‖planeTriple z 0‖ ≤ 1 / L
    · have hz : frameRep v z.2 = 0 := hzv (hL (planeTriple z) 0 1 hk hlow)
      simp only [spinTriple, hz, Pi.zero_apply, mul_zero, zero_mul]
    · have hz : frameRep u z.1 = 0 := hzu (lt_of_not_ge hlow)
      simp only [spinTriple, hz, Pi.zero_apply, mul_zero, zero_mul]
  simp only [hA, hInt, Finset.sum_const_zero, Complex.zero_re]

/-- Uniform pointwise locality for every scheduled physical gap shell. -/
theorem datedFlight_gap_local (cut : ShearCut) (D : RareGapCut)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (z : Space3 × Space3) (i j : Fin 3),
      rareReturn_gapShell cut D n z ≠ 0 → ‖planeTriple z i‖ ≤ 1 / L →
      ‖planeTriple z j‖ ≤ L ^ (-1 + ε) := by
  filter_upwards [datedFlight_log_subpower hε] with L hL
  intro n z i j hz hi
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  have ht : 0 < t := cutDyad_pos D.first n
  have hLp : 0 < L := zero_lt_one.trans_le hL.1
  obtain ⟨_, hw, hlegs, _⟩ := rareReturn_gapShell_support cut D n z hz
  have hw' : 0 < w := hw
  have hj : ‖planeTriple z j‖ * t ≤ 1 :=
    (le_div_iff₀ ht).mp (by simpa only [one_div] using (hlegs j).2.le)
  have hlog₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hlogL := Real.log_nonneg hL.1
  apply datedFlight_of_mul_le hLp
  apply le_trans _ hL.2
  obtain hLt | htL := le_total L t
  · have h := (mul_le_mul_of_nonneg_left hLt (norm_nonneg (planeTriple z j))).trans hj
    linarith only [h, hlog₃, hlogL]
  · have htw : 0 < 4 * t * w := by positivity
    have hlo : 1 ≤ ‖planeTriple z i‖ * (4 * t * w) :=
      (div_le_iff₀ htw).mp (by simpa only [one_div] using (hlegs i).1.le)
    have hLo : L ≤ 4 * t * w := by
      have h := hlo.trans (mul_le_mul_of_nonneg_right hi htw.le)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLp, one_mul] at h
      exact h
    have hstage' : (D.stage t : ℝ) ≤ 1 + Real.log (1 + t) := by
      simpa only [t, cutDyad, Nat.add_comm n D.first] using (hstage n).2
    have hlog : Real.log (1 + t) ≤ Real.log 3 + Real.log L :=
      (Real.log_le_log (by positivity) (by linarith : 1 + t ≤ 2 + L)).trans
        (datedFlight_log_le hL.1)
    have hwlog : w ≤ 3 + (Real.log 3 + Real.log L) := by
      have hwidth : w ≤ 2 + (D.stage t : ℝ) := gapWidth_le_stage D t
      linarith only [hwidth, hstage', hlog]
    calc
      ‖planeTriple z j‖ * L ≤ ‖planeTriple z j‖ * (4 * t * w) :=
        mul_le_mul_of_nonneg_left hLo (norm_nonneg _)
      _ = (‖planeTriple z j‖ * t) * (4 * w) := by ring
      _ ≤ 1 * (4 * w) := mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ 12 + 4 * (Real.log 3 + Real.log L) := by linarith only [hwlog]

end QG.Scalar.Scattering

import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialSpectrum
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The Volume V terminal interval and the explicit positive-band
phase-volume allowance on the common radial list. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Witness

namespace QG.Scalar.Evaporation.TerminalRadialWindow

open QG.Scalar.Evaporation.TerminalRadialPacketTail

theorem measurableSet_detectorInterval (C R : ℝ) : MeasurableSet (detectorInterval C R) :=
  measurableSet_Icc

theorem detectorInterval_volume_lt_top (C R : ℝ) : volume (detectorInterval C R) < (⊤ : ℝ≥0∞) := by
  unfold detectorInterval
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem taper_sq_integral_le (C : Taper) {lo hi : ℝ} (hlo : lo ≤ hi)
    (hSupport : tsupport C.χ ⊆ Icc lo hi) : (∫ k, (C.χ k) ^ 2) ≤ hi - lo := by
  have hSquare : HasCompactSupport (fun k => C.χ k ^ 2) := by
    apply C.support.mono'
    intro k hk
    by_contra hNot
    exact hk (by simp [image_eq_zero_of_notMem_tsupport hNot])
  have hInt : Integrable (fun k => C.χ k ^ 2) volume :=
    (C.continuous.pow 2).integrable_of_hasCompactSupport hSquare
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lo hi)
    (fun k hk => show C.χ k ^ 2 = 0 by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hk (hSupport h)), zero_pow (by decide)])]
  calc
    _ ≤ ∫ _ in Icc lo hi, (1 : ℝ) := by
      apply setIntegral_mono_on hInt.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      intro k _
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (C.bounded k)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hlo]

/-- A smooth taper with the prescribed frequency margins can be used
for all the supplied packets in its common interior band. -/
theorem exists_smooth_taper {lo left right hi : ℝ} (hlo : lo < left) (hhi : right < hi) :
    ∃ C : Taper, ContDiff ℝ ∞ C.χ ∧ tsupport C.χ ⊆ Icc lo hi ∧
      ∀ k ∈ Icc left right, C.χ k = 1 := by
  obtain ⟨χ, hχ, hRange, hs, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (s := Ioo lo hi) (t := Icc left right) isOpen_Ioo isClosed_Icc
    (fun _ hk => ⟨hlo.trans_le hk.1, hk.2.trans_lt hhi⟩)
  have hSupp : tsupport χ ⊆ Icc lo hi := by
    rw [tsupport, hs]
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hComp : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset isClosed_closure hSupp
  refine ⟨⟨χ, hχ.continuous, hComp, ?_⟩, hχ, hSupp, fun k hk => (hOne k).mp hk⟩
  · intro k
    obtain ⟨h₀, h₁⟩ := hRange (mem_range_self k)
    rwa [abs_of_nonneg h₀]

/-- Every supplied tapered positive band uses the same half-threshold list
for the whole physical interval, with a rank bound in the original units. -/
theorem exists_terminalHalfThreshold (C : Taper) (R A : ℝ) {lo hi : ℝ} (hlo : lo ≤ hi)
    (hSupport : tsupport C.χ ⊆ Icc lo hi) :
    let s := detectorInterval A R
    let hs := measurableSet_detectorInterval A R
    ∃ (ι : Type) (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
      (∀ i, concentration C s hs (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ 1 / 2 ≤ w i) ∧
      (keep.card : ℝ) ≤ (volume s).toReal * ((hi - lo) / Real.pi) ∧
      ∀ v : Radial, weighted C v =ᵐ[volume] v →
        ‖v - truncate b keep v‖ ^ 2 ≤ 2 * ∫ d in sᶜ, ‖Bplus (weighted C v) d‖ ^ 2 := by
  dsimp only
  obtain ⟨ι, b, keep, w, hEigen, hKeep, hRank, hErr⟩ :=
    exists_halfThreshold_of_tail C (measurableSet_detectorInterval A R)
      (detectorInterval_volume_lt_top A R)
  refine ⟨ι, b, keep, w, hEigen, hKeep, hRank.trans ?_, hErr⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (taper_sq_integral_le C hlo hSupport) Real.pi_pos.le)
    ENNReal.toReal_nonneg

/-- The actual common radial projection captures every installed smooth
packet in the same distance window. The constants are independent of the
column, center, taper and the chosen eigenbasis. -/
theorem terminal_projection_rapid {ι : Type*} (f : ℝ → ι → Wave) (center : ℝ → ι → ℝ)
    (C K : ℝ)
    (hsmooth : ∀ R, 1 ≤ R → ∀ i, ContDiff ℝ ∞ (f R i) ∧ HasCompactSupport (f R i))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      derivativeL1 (f R i) n ≤ B * R ^ (K + 3 * (n : ℝ) / 2)) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i (χ : Taper) (v : Radial),
      weighted χ v =ᵐ[volume] v →
      weighted χ v =ᵐ[volume] (fun p => cis (-(center R i) * p) * f R i p) →
      ∀ {κ : Type} (b : HilbertBasis κ ℂ radialHilbert.E) (keep : Finset κ),
        (∀ u : Radial, weighted χ u =ᵐ[volume] u →
          ‖u - truncate b keep u‖ ^ 2 ≤
            2 * ∫ d in (detectorInterval C R)ᶜ, ‖Bplus (weighted χ u) d‖ ^ 2) →
        ‖v - truncate b keep v‖ ^ 2 ≤ A * R ^ (-L) := by
  obtain ⟨B, hB, hTail⟩ := detector_tail_sq_rapid f center C K hsmooth hcenter hbudget L
  refine ⟨2 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro R hR i χ v hBand hRep κ b keep hCapture
  have hFourier : Bplus (weighted χ v) =
      Bplus (fun p => cis (-(center R i) * p) * f R i p) := by
    funext d
    unfold Bplus
    congr 1
    apply integral_congr_ae
    exact hRep.mono fun k hk => congrArg (cis (d * k) * ·) hk
  calc
    _ ≤ 2 * ∫ d in (detectorInterval C R)ᶜ, ‖Bplus (weighted χ v) d‖ ^ 2 :=
      hCapture v hBand
    _ ≤ _ := by
      rw [hFourier, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hTail R hR i).2 (by norm_num)

end QG.Scalar.Evaporation.TerminalRadialWindow

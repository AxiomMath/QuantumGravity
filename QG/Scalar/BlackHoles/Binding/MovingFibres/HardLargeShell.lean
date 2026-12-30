import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeWaves
import QG.Canonical.BlackHoles.EmissionSpace

/-! The hard excess exclusion on the canonical high emitted residual support. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BodyPlacement
open QG.Canonical
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos)
open scoped Classical Topology

namespace QG.Scalar.Binding.HardLarge

variable {c : Constants} {b : Radius} {p : Body.Calibration b}
variable {s : IdleLaw.Setting} {e M τ C K : ℝ}

private theorem radius_one_le (s : IdleLaw.Setting) : 1 ≤ r s.1 := by
  unfold r
  exact one_le_pow₀ (by norm_num)

private theorem level_one_le (hs : threshold s < M) : 1 ≤ M :=
  (Real.one_le_rpow (radius_one_le s) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hs.le

private theorem radius_le_level (hs : threshold s < M) : r s.1 ≤ M ^ (10 / 9 : ℝ) := by
  have hR := zero_le_one.trans (radius_one_le s)
  calc
    r s.1 = (threshold s) ^ (10 / 9 : ℝ) := by
      unfold threshold
      rw [← Real.rpow_mul hR, show (9 / 10 : ℝ) * (10 / 9) = 1 by norm_num, Real.rpow_one]
    _ ≤ M ^ (10 / 9 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hR _) hs.le (by norm_num)

private theorem width_le_of_level (hs : threshold s < M) (hK : 0 ≤ K)
    (hC : C ≤ K * r s.1 ^ (1 / 10 : ℝ)) {z : ℝ} (hz : z ≤ -(1 / 9 : ℝ)) :
    C * M ^ z ≤ K := by
  have hM := level_one_le hs
  have hMpos := zero_lt_one.trans_le hM
  have hr := Real.rpow_le_rpow (zero_le_one.trans (radius_one_le s)) (radius_le_level hs)
    (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  rw [← Real.rpow_mul hMpos.le, show (10 / 9 : ℝ) * (1 / 10) = 1 / 9 by norm_num] at hr
  calc
    _ ≤ (K * M ^ (1 / 9 : ℝ)) * M ^ z :=
      mul_le_mul_of_nonneg_right (hC.trans (mul_le_mul_of_nonneg_left hr hK)) (by positivity)
    _ = K * M ^ (1 / 9 + z) := by rw [mul_assoc, ← Real.rpow_add hMpos]
    _ ≤ K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith : 1 / 9 + z ≤ 0)) hK

private theorem sum_union_le {α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (I J : Finset α) : (∑ i ∈ I ∪ J, w i) ≤ (∑ i ∈ I, w i) + ∑ i ∈ J, w i := by
  rw [← Finset.sum_sdiff (Finset.subset_union_left : I ⊆ I ∪ J)]
  rw [add_comm (∑ i ∈ (I ∪ J) \ I, w i)]
  apply add_le_add le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).resolve_left
      (Finset.mem_sdiff.mp hi).2) (fun i _ _ => hw i)

theorem high_energy {n : ℕ} {k : Shell n} {σ : Spins n}
    (hs : threshold s < M) (hK : 0 ≤ K) (hC : C ≤ K * r s.1 ^ (1 / 10 : ℝ))
    (hτ : τ ≤ 1 / 2048) (h : EmissionRest.High c p s e M τ C k σ) :
    Body.energy c k ≤ priceTarget p true M + (12 + 2 * K) + (7 + 7 * K) * M ^ (10 / 9 : ℝ) := by
  let F := bandLegs c k (Body.filling (nearestScale M))
  let J := bandLegs c k (markerBand (nearestScale M))
  let H := bandLegs c k (Body.hardBand M)
  let P := bandLegs c k (partnerBand s C)
  let w := fun i : Fin n => frequency c (k i)
  have hw : ∀ i, 0 ≤ w i := fun i => frequency_nonneg c (k i)
  obtain ⟨_, _, _, hPcard, hJcard, _, hhard, _, _, hfill, _, htravel, _⟩ := h
  change (P.card = 6 ∨ P.card = 7) at hPcard
  change (J.card = 3 ∨ J.card = 6) at hJcard
  change (∑ i ∈ (F ∪ J ∪ H ∪ P)ᶜ, w i) ≤ 6 * r s.1 at htravel
  have hM := level_one_le hs
  have hr := radius_le_level hs
  have hMpow : M ≤ M ^ (10 / 9 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM (show (1 : ℝ) ≤ 10 / 9 by norm_num)
  have hFill : (∑ i ∈ F, w i) ≤ priceTarget p true M + K := by
    have hem := width_le_of_level hs hK hC (by linarith : -1 + 2 * τ ≤ -(1 / 9 : ℝ))
    have habs := (le_abs_self _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hfill)
    rw [← bandSum_eq_sum_legs]
    unfold priceTarget
    linarith only [hem, habs]
  have hMarker : (∑ i ∈ J, w i) ≤ 12 := by
    rw [← bandSum_eq_sum_legs]
    exact marker_sum_le k (nearestScale_one_le hM) hJcard
  have hHard : (∑ i ∈ H, w i) ≤ M ^ (10 / 9 : ℝ) + K := by
    have hem := width_le_of_level hs hK hC (by linarith : -1 + τ ≤ -(1 / 9 : ℝ))
    have hAbs := (le_abs_self _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hhard)
    rw [← bandSum_eq_sum_legs]
    linarith only [hem, hAbs, hMpow]
  have hPartnerLeg (i : Fin n) (hi : i ∈ P) : w i ≤ K * r s.1 := by
    have hb := (Finset.mem_filter.mp hi).2.2
    have hR := zero_lt_one.trans_le (radius_one_le s)
    calc
      _ ≤ C * r s.1 ^ (2 / 5 : ℝ) := hb
      _ ≤ (K * r s.1 ^ (1 / 10 : ℝ)) * r s.1 ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR.le _)
      _ = K * r s.1 ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hR, show (1 / 10 + 2 / 5 : ℝ) = 1 / 2 by norm_num]
      _ ≤ _ := by
        simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (radius_one_le s)
            (show (1 / 2 : ℝ) ≤ 1 by norm_num)) hK
  have hPartner : (∑ i ∈ P, w i) ≤ (7 * K) * M ^ (10 / 9 : ℝ) := by
    have hcard : (P.card : ℝ) ≤ 7 := by rcases hPcard with h | h <;> rw [h] <;> norm_num
    calc
      _ ≤ ∑ _ ∈ P, K * r s.1 := Finset.sum_le_sum hPartnerLeg
      _ = (P.card : ℝ) * (K * r s.1) := by simp
      _ ≤ 7 * (K * r s.1) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hK (zero_le_one.trans (radius_one_le s)))
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hUnion :
      (∑ i ∈ F ∪ J ∪ H ∪ P, w i) ≤ (∑ i ∈ F, w i) + (∑ i ∈ J, w i) +
        (∑ i ∈ H, w i) + (∑ i ∈ P, w i) := by
    calc
      _ ≤ (∑ i ∈ F ∪ J ∪ H, w i) + (∑ i ∈ P, w i) := sum_union_le w hw _ _
      _ ≤ (∑ i ∈ F ∪ J, w i) + (∑ i ∈ H, w i) + (∑ i ∈ P, w i) :=
        add_le_add (sum_union_le w hw _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (sum_union_le w hw _ _) le_rfl) le_rfl
  unfold Body.energy
  rw [← (F ∪ J ∪ H ∪ P).sum_add_sum_compl w]
  linarith only [hFill, hMarker, hHard, hPartner, hUnion, htravel, hr]

theorem high_hard_band {n : ℕ} {k : Shell n} {σ : Spins n}
    (hs : threshold s < M) (hK : 0 ≤ K) (hC : C ≤ K * r s.1 ^ (1 / 10 : ℝ))
    (hτ : τ ≤ 1 / 2048) (h : EmissionRest.High c p s e M τ C k σ) :
    (bandLegs c k (Body.hardBand M)).card = 8 ∧
    (∀ i ∈ bandLegs c k (Body.hardBand M), σ i = sc ∧ M / 25 < frequency c (k i)) ∧
    M - K ≤ Body.bandSum c k (Body.hardBand M) := by
  obtain ⟨_, hSpin, hcard, _, _, _, hWidth, _⟩ := h
  have hem := width_le_of_level hs hK hC (by linarith : -1 + τ ≤ -(1 / 9 : ℝ))
  have hAbs : |Body.bandSum c k (Body.hardBand M) - M| ≤ C * M ^ (-1 + τ) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hWidth
  refine ⟨hcard, fun i hi => ⟨hSpin i (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hi)))), ?_⟩, ?_⟩
  · exact (Finset.mem_filter.mp hi).2.1
  · linarith only [hem, (abs_le.mp hAbs).1]

theorem bandSum_mono {n : ℕ} (k : Shell n) {I J : Set ℝ} (hIJ : I ⊆ J) :
    Body.bandSum c k I ≤ Body.bandSum c k J := by
  simp only [bandSum_eq_sum_legs]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIJ (Finset.mem_filter.mp hi).2⟩)
    (fun i _ _ => frequency_nonneg c (k i))

/-- The cutoff and level margin are uniform in settings, sectors and tuples.
The auxiliary energy allowance covers any fixed radius-sized addition. -/
theorem eventually_high_excess (p : Body.Calibration b) {ε K A : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ m : ℝ in atTop,
      ∀ (s : IdleLaw.Setting) (e M τ C D : ℝ) {n : ℕ} {k : Shell n} {σ : Spins n},
        threshold s < M → C ≤ K * r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
        EmissionRest.High c p s e M τ C k σ → D ≤ Body.energy c k + A * r s.1 →
        (1 + ε) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) < D →
        (1 + 2 * δ) * m < M ∧
        (bandLegs c k (Body.hardBand M)).card = 8 ∧
        (∀ i ∈ bandLegs c k (Body.hardBand M), σ i = sc ∧
          m ^ (1 / 4 : ℝ) < frequency c (k i)) ∧
        (1 + δ) * m < Body.bandSum c k (Body.hardBand M) ∧
        (1 + δ) * m < Body.bandSum c k (Ioi (m ^ (1 / 4 : ℝ))) := by
  let d := min (1 : ℝ) (ε / 7)
  let δ := d / 2
  let κ := Body.kappa p true
  let B := 7 + 7 * K + A
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdε : d ≤ ε / 7 := min_le_right _ _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hκ : 0 < κ := price_kappa_pos p true
  have hfactor : (1 + d) * (1 + d) ^ (5 / 3 : ℝ) ≤ 1 + ε := by
    have hp : (1 + d) ^ (5 / 3 : ℝ) ≤ (1 + d) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h₂ : d * d ≤ d := mul_le_of_le_one_right hd.le hd1
    have h₃ : d * (d * d) ≤ d := (mul_le_mul_of_nonneg_left h₂ hd.le).trans h₂
    calc
      _ ≤ (1 + d) * (1 + d) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 1 + ε := by nlinarith only [h₂, h₃, hdε]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_energy_envelope p hd (12 + 2 * K) B)
  let W := max T 1
  let L := (W / κ) ^ (8 / 3 : ℝ) + (12 + 2 * K) + B * W ^ (10 / 9 : ℝ)
  have hLeading : 0 < (1 + ε) * κ ^ (-8 / 3 : ℝ) := by positivity
  refine ⟨δ, hδ, by dsimp [δ]; linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (K / δ),
    (tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).eventually_ge_atTop (25 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (5 / 3 : ℝ))).eventually_ge_atTop
      (L / ((1 + ε) * κ ^ (-8 / 3 : ℝ)))] with m hm hmK hmLarge hmL
  intro s e M τ C D n k σ hs hC hτ h hD hex
  have hdM : D ≤ priceTarget p true M + (12 + 2 * K) + B * M ^ (10 / 9 : ℝ) := by
    have hE := high_energy hs hK hC hτ h
    have hr := mul_le_mul_of_nonneg_left (radius_le_level hs) hA
    dsimp [B]
    linarith only [hE, hD, hr]
  have hM := level_one_le hs
  have htm : m ^ (1 / 4 : ℝ) ≤ m / 25 := by
    have hp := mul_le_mul_of_nonneg_right hmLarge (Real.rpow_nonneg hm.le (1 / 4 : ℝ))
    rw [← Real.rpow_add hm, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    linarith only [hp]
  have hMW : W ≤ M := by
    by_contra! hsmall
    have hDiv : priceTarget p true M ≤ (W / κ) ^ (8 / 3 : ℝ) := by
      unfold priceTarget
      calc
        _ ≤ (M / κ) ^ (8 / 3 : ℝ) :=
          div_le_self (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hM) hκ.le) _)
            (nearestScale_one_le hM)
        _ ≤ _ := Real.rpow_le_rpow (div_nonneg (zero_le_one.trans hM) hκ.le)
          (div_le_div_of_nonneg_right hsmall.le hκ.le) (by norm_num)
    have hRest : B * M ^ (10 / 9 : ℝ) ≤ B * W ^ (10 / 9 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hM) hsmall.le
        (by norm_num)) (by dsimp [B]; positivity)
    have hCeil := (div_le_iff₀ hLeading).mp hmL
    dsimp [L] at hCeil
    rw [mul_comm (m ^ (5 / 3 : ℝ))] at hCeil
    linarith only [hdM, hex, hDiv, hRest, hCeil]
  have hAbove : (1 + d) * m < M := by
    by_contra! hlow
    have hp := Real.rpow_le_rpow (zero_le_one.trans hM) hlow (by norm_num : (0 : ℝ) ≤ 5 / 3)
    rw [Real.mul_rpow (by positivity : 0 ≤ 1 + d) hm.le] at hp
    have hdM' := hdM.trans (hT M ((le_max_left _ _).trans hMW))
    have hP : 0 ≤ κ ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) := by positivity
    have hCeil : (1 + d) * κ ^ (-8 / 3 : ℝ) * M ^ (5 / 3 : ℝ) ≤
        (1 + ε) * κ ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) := by
      calc
        _ ≤ (1 + d) * κ ^ (-8 / 3 : ℝ) * ((1 + d) ^ (5 / 3 : ℝ) * m ^ (5 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = ((1 + d) * (1 + d) ^ (5 / 3 : ℝ)) * (κ ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ)) := by ring
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfactor hP
    exact (not_lt_of_ge (hdM'.trans hCeil)) hex
  have hdd : 2 * δ = d := by dsimp [δ]; ring
  have hAbove' : (1 + 2 * δ) * m < M := by rwa [hdd]
  have hKm : K ≤ m * δ := (div_le_iff₀ hδ).mp hmK
  obtain ⟨hcount, hlegs, hhard⟩ := high_hard_band hs hK hC hτ h
  have hAboveM : m < M := lt_of_le_of_lt (by nlinarith [mul_pos hδ hm]) hAbove'
  have hSub : Body.hardBand M ⊆ Ioi (m ^ (1 / 4 : ℝ)) := by
    intro h hh
    exact htm.trans_lt (by linarith only [hAboveM, hh.1])
  have hHard : (1 + δ) * m < Body.bandSum c k (Body.hardBand M) := by
    linarith only [hAbove', hKm, hhard]
  exact ⟨hAbove', hcount, fun i hi => ⟨(hlegs i hi).1, hSub (Finset.mem_filter.mp hi).2⟩,
    hHard, hHard.trans_le (bandSum_mono k hSub)⟩

end QG.Scalar.Binding.HardLarge

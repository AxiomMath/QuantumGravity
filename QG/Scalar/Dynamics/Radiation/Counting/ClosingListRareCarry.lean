import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

/-! Sub-half-order propagation of polynomially bounded closing-list columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private graphBound_add_rare graphBound_smul_rare normalizedLeading_bounded
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

private theorem graphBound_mono_carry (E : Spectrum x.H) {p C D : ℝ} {v : x.H.E}
    (h : E.graphBound p v C) (hle : C ≤ D) : E.graphBound p v D := by
  obtain ⟨z, hz, hN⟩ := h
  exact ⟨z, hz, hN.trans hle⟩

/-- A bounded graph below order one half and a polynomial price on each higher graph. -/
structure ClosingListCarryColumn (E : Spectrum x.H) (L : ℕ → ℝ) (M : ℝ)
    (u : ℕ → x.H.E) : Prop where
  low : ∀ p ∈ Ico (0 : ℝ) (1/2), ∃ C : ℝ, ∀ᶠ n in atTop, E.graphBound p (u n) C
  high : ∀ p ≥ (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, E.graphBound p (u n) (C * (L n)^M)

/-- Uniform global propagation, with a fixed input order for each output order. -/
def ClosingListGlobalPrices (E : Spectrum x.H) (U : ℕ → Op x.H) : Prop :=
  ∀ p ≥ (0 : ℝ), ∃ k C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ v z,
    Graph (E.power k) v z → E.graphBound p (U n v) (C * ‖z‖)

/-- The propagation price on the shifted cap with positive order slack. -/
def ClosingListLowPrices (E : Spectrum x.H) (U : ℕ → Op x.H) (L : ℕ → ℝ) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → p < q → q < 1/2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ v z, Graph (E.power q) v z →
      E.graphBound p (U n (E.P (Iic ((L n)^(1/100 : ℝ) - 1)) v)) (C * ‖z‖)

/-- A same-order bound on the cap supplies every strictly separated low price. -/
theorem closingList_lowPrices_of_cap (E : Spectrum x.H) (hE : E.nonnegative)
    (U : ℕ → Op x.H) (L : ℕ → ℝ)
    (hCap : ∀ p ∈ Ico (0 : ℝ) (1/2), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ v z,
      Graph (E.power p) (E.P (Iic ((L n)^(1/100 : ℝ) - 1)) v) z →
        E.graphBound p (U n (E.P (Iic ((L n)^(1/100 : ℝ) - 1)) v)) (C * ‖z‖)) :
    ClosingListLowPrices E U L := by
  intro p q hp hpq hq
  obtain ⟨C, hC, hCap⟩ := hCap p ⟨hp, hpq.trans hq⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCap] with n hn v z hz
  obtain ⟨y, hy, hN⟩ := powerMono hE hpq.le hz
  have hProj := projectionGraph (measurableSet_Iic (a := (L n)^(1/100 : ℝ)-1)) (powerMeas p) hy
  have hN' := (response_projection_contract (x := x) E (measurableSet_Iic (a := (L n)^(1/100 : ℝ)-1)) y).trans hN
  exact graphBound_mono_carry E (hn _ _ hProj) (mul_le_mul_of_nonneg_left hN' hC)

/-- Positive low-order slack and a higher input graph pay the complete carry. -/
theorem closingList_carryColumn_map (E : Spectrum x.H) (hE : E.nonnegative)
    {U : ℕ → Op x.H} {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {M : ℝ} (hM : 0 ≤ M) {u : ℕ → x.H.E} (hu : ClosingListCarryColumn E L M u)
    (hLow : ClosingListLowPrices E U L) (hGlobal : ClosingListGlobalPrices E U) :
    ClosingListCarryColumn E L M (fun n => U n (u n)) := by
  constructor
  · intro p hp
    let q := (p + 1/2)/2
    have hpq : p < q := by dsimp [q]; linarith [hp.2]
    have hq : q ∈ Ico (0 : ℝ) (1/2) := ⟨hp.1.trans hpq.le, by dsimp [q]; linarith [hp.2]⟩
    obtain ⟨C, hC, hCut⟩ := hLow p q hp.1 hpq hq.2
    obtain ⟨A, hA⟩ := hu.low q hq
    obtain ⟨k, D, hD, hFull⟩ := hGlobal p hp.1
    let K := max k 0
    let r := 100*M
    have hr : 0 ≤ r := by dsimp [r]; positivity
    obtain ⟨B, hB⟩ := hu.high (K+r) (add_nonneg (le_max_right _ _) hr)
    refine ⟨C*A+D*B, ?_⟩
    filter_upwards [hCut, hA, hFull, hB, hL.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hCut hA hFull hB hn
    let cap := (L n)^(1/100 : ℝ)
    have hcap : 1 ≤ cap := Real.one_le_rpow hn (by norm_num)
    have hcap₀ : 0 < cap := zero_lt_one.trans_le hcap
    have hL₀ : 0 < L n := zero_lt_one.trans_le hn
    obtain ⟨a, ha, haN⟩ := hA
    obtain ⟨z, hz, hzN⟩ := hB
    have hlo := graphBound_mono_carry E (hCut _ _ ha) (mul_le_mul_of_nonneg_left haN hC)
    obtain ⟨y, hy, hyN⟩ := reached_wait_tail_power E hE (sub_nonneg.mpr hcap) hr hz
    obtain ⟨t, ht, htN⟩ := powerMono hE (le_max_left k 0) hy
    have hTail : ‖t‖ ≤ B := by
      have hWeight : (1 + (cap - 1))^(-r) * (L n)^M = 1 := by
        rw [show 1 + (cap - 1) = cap by ring]
        dsimp only [cap, r]
        rw [← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
        have hExp : (1/100 : ℝ) * -(100*M) + M = 0 := by ring
        rw [hExp, Real.rpow_zero]
      calc
        ‖t‖ ≤ (1 + (cap - 1))^(-r) * ‖z‖ := htN.trans hyN
        _ ≤ (1 + (cap - 1))^(-r) * (B * (L n)^M) :=
          mul_le_mul_of_nonneg_left hzN (Real.rpow_nonneg (by linarith) _)
        _ = B := by rw [mul_left_comm _ B, hWeight, mul_one]
    have hhi := graphBound_mono_carry E (hFull _ _ ht) (mul_le_mul_of_nonneg_left hTail hD)
    have hSplit := rareReturn_spectral_compl E (cap-1) (u n)
    rw [← hSplit, map_add]
    exact graphBound_add_rare (x := x) hlo hhi
  · intro p hp
    obtain ⟨k, C, hC, hFull⟩ := hGlobal p hp
    obtain ⟨A, hA⟩ := hu.high (max k 0) (le_max_right _ _)
    refine ⟨C*A, ?_⟩
    filter_upwards [hFull, hA] with n hFull hn
    obtain ⟨z, hz, hzN⟩ := hn
    obtain ⟨y, hy, hyN⟩ := powerMono hE (le_max_left k 0) hz
    refine graphBound_mono_carry E (hFull _ _ hy) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hyN.trans hzN) hC

/-- The ordinary closing-word graph bounds supply the two prices used in the carry. -/
theorem closingList_carryPrices_of_caps (E : Spectrum x.H) (hE : E.nonnegative)
    (U : ℕ → Op x.H) (L : ℕ → ℝ)
    (hCap : ∀ m p : ℝ, 0 < m → m < p → ∀ ρ : ℝ, 0 < ρ → ρ < 9/10 →
      ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (E.power p) v z →
        E.graphBound m (U n (E.P (Iic ((L n)^ρ-1)) v)) (C*‖z‖))
    (hFull : ∀ m > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (E.power (5*m/3)) v z → E.graphBound m (U n v) (C*‖z‖)) :
    ClosingListLowPrices E U L ∧ ClosingListGlobalPrices E U := by
  constructor
  · intro p q hp hpq hq
    let m := (p+q)/2
    have hpm : p < m := by dsimp [m]; linarith
    have hmq : m < q := by dsimp [m]; linarith
    obtain ⟨C, hC, hPrice⟩ := hCap m q (hp.trans_lt hpm) hmq (1/100) (by norm_num) (by norm_num)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hPrice] with n hn v z hz
    obtain ⟨y, hy, hyN⟩ := hn v z hz
    obtain ⟨t, ht, htN⟩ := powerMono hE hpm.le hy
    exact ⟨t, ht, htN.trans hyN⟩
  · intro p hp
    obtain ⟨C, hC, hPrice⟩ := hFull (p+1) (by linarith)
    refine ⟨5*(p+1)/3, C, hC, ?_⟩
    filter_upwards [hPrice] with n hn v z hz
    obtain ⟨y, hy, hyN⟩ := hn v z hz
    obtain ⟨t, ht, htN⟩ := powerMono hE (le_add_of_nonneg_right zero_le_one) hy
    exact ⟨t, ht, htN.trans hyN⟩

end QG.Scalar.Dynamics.Radiation

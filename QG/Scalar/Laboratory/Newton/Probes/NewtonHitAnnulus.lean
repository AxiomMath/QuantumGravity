import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport
import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! Nested annuli reducing the two colours of the local Newton motion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (nearBand)
open private closing_lower_choose_blocks from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSupport

set_option autoImplicit false

private def hitAnnulusEdge (K : ℕ) : ℝ := 6 / (2 : ℝ) ^ (K * K)

private def hitAnnulusAbove (K : ℕ) : Set Space3 := {k | ‖k‖ ∈ Ioi (hitAnnulusEdge K)}

private theorem hitAnnulusAbove_measurable (K : ℕ) : MeasurableSet (hitAnnulusAbove K) :=
  measurableSet_Ioi.preimage continuous_norm.measurable

/-- Any interval between two distinct negative powers eventually contains
a square-block cut of either colour in the physical frequency units. -/
private theorem hitAnnulus_choose_edge (c : Constants) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ B : ℝ in atTop, ∀ i : Fin 2, ∃ K : ℕ, K % 2 = i.val ∧
      B ^ (-b) ≤ c.length * hitAnnulusEdge K ∧ c.length * hitAnnulusEdge K < B ^ (-a) := by
  let β := (a + b) / 2
  let γ := (a + β) / 2
  let ε := (β - γ) / (3 * β)
  have hβ : 0 < β := by dsimp [β]; linarith
  have hγa : a < γ := by dsimp [γ, β]; linarith
  have hγβ : γ < β := by dsimp [γ, β]; linarith
  have hβb : β < b := by dsimp [β]; linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hγβ) (by positivity)
  have hεOne : ε < 1 := by
    apply (div_lt_one (by positivity : 0 < 3 * β)).mpr
    have hγ : 0 < γ := ha.trans hγa
    linarith
  have hExponent : β * (1 - 3 * ε) = γ := by
    dsimp only [ε]
    field_simp [hβ.ne']
    ring
  let D := 6 * c.length
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hD : 0 < D := mul_pos (by norm_num) hLength
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hβ).eventually (closing_lower_choose_blocks hε hεOne),
    (tendsto_rpow_atTop (sub_pos.mpr hβb)).eventually_ge_atTop D⁻¹,
    (tendsto_rpow_atTop (sub_pos.mpr hγa)).eventually_gt_atTop D] with B hB hChoose hSmall hLarge
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨K₀, K₁, hK₀, hK₁, hNest, hLower, hUpper⟩ := hChoose
  intro i
  obtain ⟨K, hK, hLeft, hRight⟩ : ∃ K : ℕ, K % 2 = i.val ∧ K₁ ≤ K ∧ K ≤ K₀ := by
    fin_cases i
    · exact ⟨K₀, hK₀, hNest, le_rfl⟩
    · exact ⟨K₁, hK₁, le_rfl, hNest⟩
  have hPowLower : B ^ γ ≤ (2 : ℝ) ^ (K * K) := by
    rw [← hExponent, Real.rpow_mul hBpos.le]
    exact hLower.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hLeft hLeft))
  have hPowUpper : (2 : ℝ) ^ (K * K) ≤ B ^ β := by
    refine (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hRight hRight)).trans (hUpper.trans ?_)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hB hβ.le)
      (show 1 - ε ≤ 1 by linarith)
  have hEdge : c.length * hitAnnulusEdge K = D / (2 : ℝ) ^ (K * K) := by
    unfold D hitAnnulusEdge
    ring
  refine ⟨K, hK, ?_, ?_⟩
  · calc
      B ^ (-b) = (D * B ^ (-b)) * D⁻¹ := by field_simp [hD.ne']
      _ ≤ (D * B ^ (-b)) * B ^ (b - β) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = D * B ^ (-β) := by rw [mul_assoc, ← Real.rpow_add hBpos]; congr 2; ring
      _ = D / B ^ β := by rw [Real.rpow_neg hBpos.le, div_eq_mul_inv]
      _ ≤ D / (2 : ℝ) ^ (K * K) := div_le_div_of_nonneg_left hD.le (by positivity) hPowUpper
      _ = _ := hEdge.symm
  · calc
      c.length * hitAnnulusEdge K = D / (2 : ℝ) ^ (K * K) := hEdge
      _ ≤ D / B ^ γ := div_le_div_of_nonneg_left hD.le (Real.rpow_pos_of_pos hBpos _) hPowLower
      _ = D * B ^ (-γ) := by rw [Real.rpow_neg hBpos.le, div_eq_mul_inv]
      _ < B ^ (γ - a) * B ^ (-γ) := mul_lt_mul_of_pos_right hLarge (Real.rpow_pos_of_pos hBpos _)
      _ = B ^ (-a) := by rw [← Real.rpow_add hBpos]; congr 1; ring

private theorem hitAnnulus_mem (c : Constants) (lo hi : ℕ) (p : Space3) :
    p ∈ hitAnnulusAbove lo \ hitAnnulusAbove hi ↔
      c.length * hitAnnulusEdge lo < frequency c p ∧ frequency c p ≤ c.length * hitAnnulusEdge hi := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  change (hitAnnulusEdge lo < ‖p‖ ∧ ¬ hitAnnulusEdge hi < ‖p‖) ↔ _
  rw [not_lt, frequency, mul_lt_mul_iff_right₀ hLength, mul_le_mul_iff_right₀ hLength]

private theorem hitAnnulus_reduces {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (hd : 25 ≤ w.d) (i : Fin 2) (lo hi : ℕ) (hlo : lo % 2 = i.val) (hhi : hi % 2 = i.val) :
    ∃ m : ℕ, ∀ n, Nat.sqrt (w.d + n) % 2 = i.val →
      let A := wickVertexDyadic_annulus ((2 : ℝ) ^ (w.d + n)) (wickVertexDyadicStageLength (w.J n))
      let V := hitAnnulusAbove lo \ hitAnnulusAbove hi
      (n < m ∧ A ⊆ V) ∨ Disjoint A V := by
  have hLo := rareReturn_closing_colour_radial_gap w hd i lo hlo
  have hHi := rareReturn_closing_colour_radial_gap w hd i hi hhi
  refine ⟨lo ^ 2, fun n hn => ?_⟩
  dsimp only
  by_cases hEarlier : Nat.sqrt (w.d + n) < lo
  · by_cases hBeforeUpper : Nat.sqrt (w.d + n) < hi
    · have hContained := hHi.1 n hn hBeforeUpper
      exact Or.inr (Set.disjoint_left.mpr fun p hp hv => hv.2 (hContained hp))
    · refine Or.inl ⟨(Nat.le_add_left n w.d).trans_lt (Nat.sqrt_lt'.mp hEarlier), fun p hp => ?_⟩
      exact ⟨hLo.1 n hn hEarlier hp,
        fun hpHi => Set.disjoint_left.mp (hHi.2 n hn (le_of_not_gt hBeforeUpper)) hp hpHi⟩
  · exact Or.inr ((hLo.2 n hn (le_of_not_gt hEarlier)).mono_right sdiff_subset)

/-- For all sufficiently late dyads choose nested measurable annuli between
the incident band and the outer band of the local rotation. In each colour,
every physical shell is either contained in its reducing annulus before a
finite stage cutoff or disjoint from that annulus. -/
theorem newton_hit_annulus {c : Constants} {N : ℕ} (w : SplittingWindows N c) (hd : 25 ≤ w.d) :
    ∀ᶠ j : ℕ in atTop, let B := r j
      ∃ V₀ V₁ : Set Space3, MeasurableSet V₀ ∧ MeasurableSet V₁ ∧
        (∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V₀ ↔ q ∈ V₀) ∧ (p ∈ V₁ ↔ q ∈ V₁)) ∧
        {p | frequency c p ∈ Icc (B ^ (-(5 / 4) : ℝ)) (B ^ (-(3 / 4) : ℝ))} ⊆ V₀ ∧
        V₀ ⊆ V₁ ∧ V₁ ⊆ {p | frequency c p ∈ Icc (B ^ (-(3 / 2) : ℝ)) (B ^ (-(2 / 3) : ℝ))} ∧
        {p | frequency c p ∈ Icc (B ^ (-(3 / 2) : ℝ)) (B ^ (-(2 / 3) : ℝ))} ⊆ nearBand c j ∧
        ∀ i : Bool, ∃ m : ℕ, ∀ n, Nat.sqrt (w.d + n) % 2 = (if i then 1 else 0) →
          let A := wickVertexDyadic_annulus ((2 : ℝ) ^ (w.d + n)) (wickVertexDyadicStageLength (w.J n))
          let V := if i then V₁ else V₀
          (n < m ∧ A ⊆ V) ∨ Disjoint A V := by
  have hPow : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hLo₀ := hitAnnulus_choose_edge c (a := 5 / 4) (b := 11 / 8) (by norm_num) (by norm_num)
  have hLo₁ := hitAnnulus_choose_edge c (a := 11 / 8) (b := 3 / 2) (by norm_num) (by norm_num)
  have hHi₀ := hitAnnulus_choose_edge c (a := 17 / 24) (b := 3 / 4) (by norm_num) (by norm_num)
  have hHi₁ := hitAnnulus_choose_edge c (a := 2 / 3) (b := 17 / 24) (by norm_num) (by norm_num)
  filter_upwards [hPow.eventually hLo₀, hPow.eventually hLo₁, hPow.eventually hHi₀,
    hPow.eventually hHi₁] with j hLow₀ hLow₁ hHigh₀ hHigh₁
  dsimp only
  obtain ⟨L₀, hL₀, hL₀Left, hL₀Right⟩ := hLow₀ 0
  obtain ⟨L₁, hL₁, hL₁Left, hL₁Right⟩ := hLow₁ 1
  obtain ⟨U₀, hU₀, hU₀Left, hU₀Right⟩ := hHigh₀ 0
  obtain ⟨U₁, hU₁, hU₁Left, hU₁Right⟩ := hHigh₁ 1
  refine ⟨hitAnnulusAbove L₀ \ hitAnnulusAbove U₀, hitAnnulusAbove L₁ \ hitAnnulusAbove U₁,
    (hitAnnulusAbove_measurable L₀).diff (hitAnnulusAbove_measurable U₀),
    (hitAnnulusAbove_measurable L₁).diff (hitAnnulusAbove_measurable U₁), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q he
    simp [hitAnnulusAbove,he]
  · intro p hp
    exact (hitAnnulus_mem c L₀ U₀ p).mpr ⟨hL₀Right.trans_le hp.1, hp.2.trans hU₀Left⟩
  · intro p hp
    obtain ⟨hLow, hHigh⟩ := (hitAnnulus_mem c L₀ U₀ p).mp hp
    exact (hitAnnulus_mem c L₁ U₁ p).mpr
      ⟨(hL₁Right.trans_le hL₀Left).trans hLow, (hHigh.trans_lt hU₀Right).le.trans hU₁Left⟩
  · intro p hp
    obtain ⟨hLow, hHigh⟩ := (hitAnnulus_mem c L₁ U₁ p).mp hp
    exact ⟨hL₁Left.trans hLow.le, (hHigh.trans_lt hU₁Right).le⟩
  · intro p hp
    have hB : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hPos := zero_lt_one.trans_le hB
    have hLower : (r j ^ (3 : ℕ))⁻¹ ≤ r j ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    have hUpper : r j ^ (-(2 / 3) : ℝ) ≤ (Real.sqrt (r j))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    exact ⟨hLower.trans hp.1, hp.2.trans hUpper⟩
  · intro i
    cases i with
    | false =>
      simpa only [Bool.false_eq_true, ite_false, Fin.val_zero] using hitAnnulus_reduces w hd 0 L₀ U₀ hL₀ hU₀
    | true =>
      simpa only [ite_true, Fin.val_one] using hitAnnulus_reduces w hd 1 L₁ U₁ hL₁ hU₁

end QG.Scalar.Laboratory

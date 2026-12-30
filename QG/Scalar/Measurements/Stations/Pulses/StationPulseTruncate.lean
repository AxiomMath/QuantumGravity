import QG.Scalar.Measurements.Stations.Pulses.StationPulsePrefix

/-! Remainder bounds and endpoint values for the pulse prefix. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- Bound the quadratic and ordered terms, and then the full correction to the frozen path. -/
theorem stationPulseTruncate {H : Hilbert} (F : Unitary H H) (v x y z : H.E)
    (f a b d : ℂ) {σ : ℝ} (hf : ‖f‖ = 1)
    (ha : ‖a‖ ≤ 30*σ) (hb : ‖b‖ ≤ 30*σ^2) (hd : ‖d‖ ≤ 1000*σ^2) :
    let P := fun w : H.E => (2:ℂ)⁻¹ • (w + F w)
    let Q := fun w : H.E => (2:ℂ)⁻¹ • (w - F w)
    let u := stationPulsePrefix (H := H) (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z) f a b d
    let w := conj f • P v + Q v
    let j := conj f • (a • P x) - conj a • Q x
    ‖u - (w+j)‖ ≤ 60*σ^2*‖y‖ + 2000*σ^2*‖z‖ ∧
      ‖u - w‖ ≤ 60*σ*‖x‖ + (60*σ^2*‖y‖ + 2000*σ^2*‖z‖) := by
  intro P Q u w j
  have hHalf : ‖(2:ℂ)⁻¹‖ = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_ofNat, one_div]
  have hParts (k : H.E) : ‖P k‖ ≤ ‖k‖ ∧ ‖Q k‖ ≤ ‖k‖ := by
    dsimp only [P, Q]
    simp only [norm_smul, hHalf]
    constructor
    · calc
        _ ≤ (1 / 2) * (‖k‖ + ‖F k‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = _ := by rw [F.norm_map]; ring
    · calc
        _ ≤ (1 / 2) * (‖k‖ + ‖F k‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
        _ = _ := by rw [F.norm_map]; ring
  have hCoeff (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ r) (k : H.E) :
      ‖conj f • (c • P k)‖ ≤ r * ‖k‖ ∧ ‖conj c • Q k‖ ≤ r * ‖k‖ := by
    simp only [norm_smul, Complex.norm_conj, hf, one_mul]
    exact ⟨mul_le_mul hc (hParts k).1 (norm_nonneg _) ((norm_nonneg _).trans hc),
      mul_le_mul hc (hParts k).2 (norm_nonneg _) ((norm_nonneg _).trans hc)⟩
  obtain ⟨haP, haQ⟩ := hCoeff a _ ha x
  obtain ⟨hbP, hbQ⟩ := hCoeff b _ hb y
  obtain ⟨hdP, hdQ⟩ := hCoeff d _ hd z
  have hLinear : ‖j‖ ≤ 60*σ*‖x‖ := by
    change ‖conj f • (a • P x) - conj a • Q x‖ ≤ _
    calc
      _ ≤ 30*σ*‖x‖ + 30*σ*‖x‖ := (norm_sub_le _ _).trans (add_le_add haP haQ)
      _ = _ := by ring
  have hExpansion : u - (w+j) =
      (conj f • (b • P y) - conj b • Q y) + (conj f • (d • P z) + conj d • Q z) := by
    simp only [u, w, j, stationPulsePrefix, smul_add]
    abel
  have hRest : ‖u - (w+j)‖ ≤ 60*σ^2*‖y‖ + 2000*σ^2*‖z‖ := by
    rw [hExpansion]
    calc
      _ ≤ (30*σ^2*‖y‖ + 30*σ^2*‖y‖) + (1000*σ^2*‖z‖ + 1000*σ^2*‖z‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hbP hbQ))
          ((norm_add_le _ _).trans (add_le_add hdP hdQ)))
      _ = _ := by ring
  refine ⟨hRest, ?_⟩
  rw [show u - w = j + (u - (w+j)) by abel]
  exact (norm_add_le _ _).trans (add_le_add hLinear hRest)

/-- Evaluate the prefix at the two endpoint phases when the quadratic coefficient is imaginary. -/
theorem stationPulseFinish {H : Hilbert} (F : Unitary H H) (v x y z : H.E)
    (b : ℂ) (hb : b.re = 0) :
    let P := fun w : H.E => (2:ℂ)⁻¹ • (w + F w)
    let Q := fun w : H.E => (2:ℂ)⁻¹ • (w - F w)
    let u := stationPulsePrefix (H := H) (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z)
    u 1 0 0 0 = v ∧ u (-1) 0 b 0 = -F (v + b • y) := by
  intro P Q u
  have hHalf (k : H.E) : (2:ℂ)⁻¹ • (k + k) = k := by
    rw [← two_smul ℂ k, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have hSum (k : H.E) : P k + Q k = k := by
    dsimp only [P, Q]
    rw [← smul_add, show k + F k + (k - F k) = k + k by abel, hHalf]
  have hDiff (k : H.E) : -P k + Q k = -F k := by
    dsimp only [P, Q]
    rw [← smul_neg, ← smul_add, show -(k + F k) + (k - F k) = -(F k + F k) by abel,
      smul_neg, hHalf]
  have hbConj : conj b = -b := by
    apply Complex.ext <;> simp [hb]
  constructor
  · simpa only [u, stationPulsePrefix, map_one, map_zero, one_smul, zero_smul, sub_zero, add_zero]
      using hSum v
  · simp only [u, stationPulsePrefix, map_neg, map_one, map_zero, zero_smul, sub_zero, add_zero,
      neg_smul, one_smul, hbConj, sub_neg_eq_add, map_add, map_smul, neg_add]
    calc
      _ = (-P v + Q v) + b • (-P y + Q y) := by rw [smul_add, smul_neg]; abel
      _ = _ := by rw [hDiff, hDiff, smul_neg]

end QG.Scalar.Measurements.Stations

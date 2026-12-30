import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalNarrowFrame
import Mathlib.Algebra.Order.Round

/-! The full stationary reciprocal array in one positive carrier ball. -/

noncomputable section

open WithLp
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Canonical Canonical.StationSources
open private integerBox mem_integerBox from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedSiteCount
open private grazingAngularPart_sub grazingAngularPart_norm_le from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol

set_option autoImplicit false

/-- The exact integer sites in a closed carrier ball of the original
spatial Fourier lattice with spacing `s`. -/
def grazingReciprocalSelection (s R : ℝ) (κ : Space3) : Finset (Fin 3 → ℤ) :=
  (integerBox ((‖κ‖ + R) / s)).filter fun n => ‖grazingReciprocalSite s n - κ‖ ≤ R

theorem grazingReciprocalSelection_mem {s R : ℝ} (hs : 0 < s) {κ : Space3} {n : Fin 3 → ℤ} :
    n ∈ grazingReciprocalSelection s R κ ↔ ‖grazingReciprocalSite s n - κ‖ ≤ R := by
  rw [grazingReciprocalSelection, Finset.mem_filter, mem_integerBox, and_iff_right_iff_imp]
  intro hn i
  have htotal : ‖grazingReciprocalSite s n‖ ≤ ‖κ‖ + R := by
    calc
      _ ≤ ‖grazingReciprocalSite s n - κ‖ + ‖κ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (grazingReciprocalSite s n - κ) κ
      _ ≤ _ := by linarith
  have hi := PiLp.norm_apply_le (grazingReciprocalSite s n) i
  change ‖s * (n i : ℝ)‖ ≤ _ at hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs] at hi
  exact (le_div_iff₀ hs).2 (by linarith [hi.trans htotal])

/-- Coordinate rounding at most half a step in each of the three
directions gives a reciprocal site within one step of the centre. -/
theorem grazingReciprocalSite_round {s : ℝ} (hs : 0 < s) (κ : Space3) :
    ‖grazingReciprocalSite s (fun i => round (κ i / s)) - κ‖ ≤ s := by
  let n : Fin 3 → ℤ := fun i => round (κ i / s)
  have hcoord (i : Fin 3) : ‖(grazingReciprocalSite s n - κ) i‖ ≤ s / 2 := by
    change ‖s * (round (κ i / s) : ℝ) - κ i‖ ≤ s / 2
    have he : s * (round (κ i / s) : ℝ) - κ i = s * ((round (κ i / s) : ℝ) - κ i / s) := by
      field_simp
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hs, abs_sub_comm]
    calc
      _ ≤ s * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (abs_sub_round (κ i / s)) hs.le
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) hs.le).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 3, (s / 2)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ ≤ s^2 := by simp; nlinarith [sq_nonneg s]

theorem grazingReciprocalSelection_nonempty {s R : ℝ} (hs : 0 < s) (hR : s ≤ R) (κ : Space3) :
    (grazingReciprocalSelection s R κ).Nonempty :=
  ⟨fun i => round (κ i / s), (grazingReciprocalSelection_mem hs).2
    ((grazingReciprocalSite_round hs κ).trans hR)⟩

/-- The positive signed ball can supply both real phases at every site
without a pair of opposite lattice indices. -/
theorem grazingReciprocalSelection_noOpposites {s R : ℝ} (hs : 0 < s)
    {κ : Space3} (hR : R < ‖κ‖) {n m : Fin 3 → ℤ}
    (hn : n ∈ grazingReciprocalSelection s R κ)
    (hm : m ∈ grazingReciprocalSelection s R κ) :
    n ≠ -m := by
  intro h
  have hneg : grazingReciprocalSite s n = -grazingReciprocalSite s m := by
    subst n
    ext i
    change s * ((-m i : ℤ) : ℝ) = -(s * (m i : ℝ))
    rw [Int.cast_neg, mul_neg]
  have hsum : (grazingReciprocalSite s n - κ) + (grazingReciprocalSite s m - κ) =
      -( (2 : ℝ) • κ) := by rw [hneg, two_smul]; abel
  have ht := norm_add_le (grazingReciprocalSite s n - κ) (grazingReciprocalSite s m - κ)
  rw [hsum, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at ht
  linarith [(grazingReciprocalSelection_mem hs).1 hn, (grazingReciprocalSelection_mem hs).1 hm]

/-- Both signs of every retained reciprocal carrier inherit the central
radial and angular bounds with the full selection radius as margin. -/
theorem grazingReciprocalSelection_signedRows {s R : ℝ} (hs : 0 < s)
    {z κ : Space3} (hz : z ≠ 0) {ρ V α U K width : ℝ}
    (carrier : ρ * K + R ≤ ‖κ‖ ∧ ‖κ‖ + R ≤ V * K)
    (angular : α * K * Real.sqrt width + R ≤ ‖grazingAngularPart z κ‖ ∧
      ‖grazingAngularPart z κ‖ + R ≤ U * K * Real.sqrt width) :
    let S := grazingReciprocalSelection s R κ
    let n : S → Fin 3 → ℤ := Subtype.val
    let ξ := fun p : S × Bool => grazingReciprocalSite s (grazingSignedSite n p)
    (∀ p, ρ * K ≤ ‖ξ p‖ ∧ ‖ξ p‖ ≤ V * K) ∧
      (∀ p, α * K * Real.sqrt width ≤ ‖grazingAngularPart z (ξ p)‖ ∧
        ‖grazingAngularPart z (ξ p)‖ ≤ U * K * Real.sqrt width) := by
  intro S n ξ
  have angNeg (v : Space3) : grazingAngularPart z (-v) = -grazingAngularPart z v := by
    simp [grazingAngularPart, inner_neg_right, neg_smul, neg_sub]
    abel
  have bounds (i : S) :
      let v := grazingReciprocalSite s (n i)
      (ρ * K ≤ ‖v‖ ∧ ‖v‖ ≤ V * K) ∧
        (α * K * Real.sqrt width ≤ ‖grazingAngularPart z v‖ ∧
          ‖grazingAngularPart z v‖ ≤ U * K * Real.sqrt width) := by
    intro v
    have hDif : ‖v - κ‖ ≤ R := (grazingReciprocalSelection_mem hs).1 i.property
    have huv := norm_add_le (v - κ) κ
    rw [sub_add_cancel] at huv
    have hlv : ‖κ‖ ≤ ‖v‖ + R := by
      have h := norm_sub_le v (v - κ)
      rw [sub_sub_cancel] at h
      linarith
    have hav : ‖grazingAngularPart z v - grazingAngularPart z κ‖ ≤ R := by
      rw [← grazingAngularPart_sub]
      exact (grazingAngularPart_norm_le hz _).trans hDif
    have hau := norm_add_le (grazingAngularPart z v - grazingAngularPart z κ)
      (grazingAngularPart z κ)
    rw [sub_add_cancel] at hau
    have hal := norm_sub_le (grazingAngularPart z v)
      (grazingAngularPart z v - grazingAngularPart z κ)
    rw [sub_sub_cancel] at hal
    exact ⟨⟨by linarith [carrier.1], by linarith [carrier.2]⟩,
      ⟨by linarith [angular.1], by linarith [angular.2]⟩⟩
  constructor
  · rintro ⟨i, b⟩
    change ρ * K ≤ ‖grazingReciprocalSite s (grazingSignedSite n (i,b))‖ ∧
      ‖grazingReciprocalSite s (grazingSignedSite n (i,b))‖ ≤ V * K
    rw [grazingReciprocalSite_signed]
    cases b <;> simpa [grazingSignedCarrier] using (bounds i).1
  · rintro ⟨i, b⟩
    change α * K * Real.sqrt width ≤
      ‖grazingAngularPart z (grazingReciprocalSite s (grazingSignedSite n (i,b)))‖ ∧
      ‖grazingAngularPart z (grazingReciprocalSite s (grazingSignedSite n (i,b)))‖ ≤ U * K * Real.sqrt width
    rw [grazingReciprocalSite_signed]
    cases b <;> simpa [grazingSignedCarrier, angNeg] using (bounds i).2

/-- An upper bound on the carrier and an upper bound on the cube width
convert the exact reciprocal count into the canonical pilot rank scale. -/
theorem grazingReciprocalRank_of_scale {n : ℕ} {K d C N σ δ : ℝ}
    (hN : 0 < N) (hK : 0 ≤ K) (hd : 0 ≤ d) (hσ : 0 ≤ σ)
    (hK' : K ≤ σ * N^(9/4 : ℝ)) (hd' : d ≤ δ / N)
    (hCount : (n : ℝ) ≤ C^2 * (K * d^2)^3) :
    (n : ℝ) ≤ (C^2 * (σ * δ^2)^3) * N^(3/4 : ℝ) := by
  have hDelta : 0 ≤ δ / N := hd.trans hd'
  have hNpow : N^2 = N^(2:ℝ) := (Real.rpow_natCast N 2).symm
  have hP : K * d^2 ≤ σ * δ^2 * N^(1/4 : ℝ) := by
    calc
      _ ≤ (σ * N^(9/4 : ℝ)) * (δ / N)^2 :=
        mul_le_mul hK' (pow_le_pow_left₀ hd hd' 2) (sq_nonneg _) (mul_nonneg hσ (Real.rpow_nonneg hN.le _))
      _ = σ * δ^2 * (N^(9/4 : ℝ) / N^2) := by rw [div_pow]; ring
      _ = _ := by rw [hNpow, ← Real.rpow_sub hN]; norm_num
  calc
    _ ≤ C^2 * (K * d^2)^3 := hCount
    _ ≤ C^2 * (σ * δ^2 * N^(1/4 : ℝ))^3 := by
      gcongr
    _ = _ := by
      have hExp : (N^(1/4 : ℝ))^3 = N^(3/4 : ℝ) := by
        rw [← Real.rpow_natCast (N^(1/4 : ℝ)) 3, ← Real.rpow_mul hN.le]
        norm_num
      rw [mul_pow, hExp]
      ring

/-- Both real phases of the complete reciprocal list have positive
dimension and meet the canonical upper rank at the physical scales. -/
theorem grazingReciprocalSelection_rank (κ : Space3) {K d B N σ δ : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hd : 0 < d) (hB : 0 ≤ B) (hσ : 0 ≤ σ)
    (hK' : K ≤ σ * N^(9/4 : ℝ)) (hd' : d ≤ δ / N)
    (hScale : 1 ≤ K * d^2) (spacing : 2 * Real.pi / d ≤ B * K * d) :
    let S := grazingReciprocalSelection (2 * Real.pi / d) (B * K * d) κ
    let m := Fintype.card (S × Bool)
    0 < m ∧ (m : ℝ) ≤
      (((8 * Real.pi / 3) * (2 * B / (2 * Real.pi) + 2)^3) * (σ * δ^2)^3) * N^(3/4 : ℝ) := by
  intro S m
  have hs : 0 < 2 * Real.pi / d := by positivity
  obtain ⟨n, hn⟩ := grazingReciprocalSelection_nonempty hs spacing κ
  have hPos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨⟨n, hn⟩, false⟩⟩
  let index := (Fintype.equivFin (S × Bool)).symm
  let label (j : Fin m) : (Fin 3 → ℤ) × Bool := ((index j).1, (index j).2)
  have hinj : Function.Injective label := by
    intro a b hab
    apply index.injective
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hab))
      (congrArg (fun j : (Fin 3 → ℤ) × Bool => j.2) hab)
  have count := grazingReciprocalSlots_card label hinj κ (δ := 2 * Real.pi)
    (by positivity) hB hK hd hScale (fun j => (grazingReciprocalSelection_mem hs).1 (index j).1.property)
  have h := grazingReciprocalRank_of_scale hN hK.le hd.le hσ hK' hd' count
  rw [Real.sq_sqrt (by positivity)] at h
  exact ⟨hPos,h⟩

end QG.Scalar.Laboratory.NativePilotAdmission

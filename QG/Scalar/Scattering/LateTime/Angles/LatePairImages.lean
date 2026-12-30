import QG.Scalar.Scattering.LateTime.Angles.LatePairChart
import QG.Scalar.Scattering.LateTime.Angles.LateOrdinaryImages
import QG.Scalar.Scattering.LateTime.Angles.LateRestPrices

/-! The measured solution supplies every Cartesian quartic row on
the actual angular partition. Only positive marked bands remain in
the smooth approximation of a short conserving product. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {T : ℝ} {A : CollisionData} (D : SmoothMixedCollision c A T)

/-- One rotating rest frame per output with a common polynomial
price. The requested energy ceiling is imposed before fixing a dyad. -/
theorem late_pair_patches (d : Data) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ e ∈ Ioc (0 : ℝ) v, ∃ a : ℕ, ∃ C ≥ (1 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∀ K ∈ latePositiveBands (adjusted A D.adjustment) c d 0 0, LatePairPatch K δ e (C/δ^a) := by
  obtain ⟨e,he,a,H,hH,hprice⟩ := D.late_rest_prices d 0 0
  obtain ⟨b,C,hC,hchart⟩ := late_pair_patch
  let J := (1 + latePullCost 2 2 ^ 2)*(H+C)^8
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (one_le_pow₀ (hC.trans (le_add_of_nonneg_left hH)))
  have hv' := (min_le_right e v).trans_lt hv.2
  refine ⟨min e v,⟨lt_min he hv.1,min_le_right _ _⟩,(a+b)*8,J,hJ,?_⟩
  rintro δ hδ _ ⟨k,rfl⟩
  obtain ⟨F,hs,hf,hrow⟩ := hprice δ hδ
  have hF : F (k+1) ≤ H/δ^a :=
    (hs.le_tsum (k+1) (fun j _ => (hrow j).1)).trans hf
  let B := (H+C)/δ^(a+b)
  have hB : C/δ^b ≤ B := late_lab_enlarge hδ (zero_le_one.trans hC)
    (le_add_of_nonneg_left hH) (by omega)
  have hB' : H/δ^a ≤ B := late_lab_enlarge hδ hH
    (le_add_of_nonneg_right (zero_le_one.trans hC)) (by omega)
  have heq : J/δ^((a+b)*8) = (1 + latePullCost 2 2 ^ 2)*B^8 := by
    unfold J B
    rw [div_pow,← pow_mul,← mul_div_assoc]
  rw [heq]
  exact hchart hδ hv' hB (hF.trans hB') ((hrow (k+1)).mono le_rfl (min_le_left _ _) le_rfl)

theorem late_pair_images (ϑ : Cutoff) (d : Data) (n : ℕ) :
    LateBandPrices (m:=0) (l:=0) c ϑ n (latePositiveBands (adjusted A D.adjustment) c d 0 0) := by
  let A' := adjusted A D.adjustment
  obtain ⟨κ,hκ,hfloor⟩ := late_lab_floor A' c D.mark
  obtain ⟨e,he,a,H,hH,hpatch⟩ := D.late_pair_patches d (v:=1/2) (by constructor <;> norm_num)
  refine late_lab_exact c ϑ n (b:=a) hκ ⟨he.1,he.2.trans (by norm_num)⟩
    (zero_le_one.trans hH) ?_ ?_ (fun δ hδ K hK => (hpatch δ hδ K hK).chart)
  · rintro _ ⟨k,rfl⟩
    exact hfloor d _ 0 0
  rintro _ ⟨k,rfl⟩
  exact measurable_lowerClock_block d A' c _ _ _ le_rfl le_rfl

/-- Both marked orientations can be checked separately on this
adjusted datum, with the actual angular weights. -/
theorem late_marked_steps {x : Realized c} (p : Packets x) {ϑ : Cutoff} {d : Data}
    (h : ∀ m l n, m+l = 1 → LateBandPrices c ϑ n
      (latePositiveBands (adjusted A D.adjustment) c d m l)) (L : ℕ) :
    LateWaveSteps p (adjusted A D.adjustment) ϑ d L := by
  refine D.late_wave_steps (late_image_steps p L (late_rows_of_positive
    (A:=adjusted A D.adjustment) (d:=d) (c:=c) (ϑ:=ϑ) D.mark ?_))
  intro m l n hml
  by_cases hm : m+l = 1
  · exact h _ _ _ hm
  obtain rfl : m = 0 := by omega
  obtain rfl : l = 0 := by omega
  exact D.late_pair_images ϑ d n

end QG.Scalar.Scattering.SmoothMixedCollision

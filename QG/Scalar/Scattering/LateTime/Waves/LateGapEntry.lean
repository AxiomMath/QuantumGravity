import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator
import QG.Scalar.Scattering.LateTime.Waves.LateGapShell

/-! The scheduled gap vertex on the hard region. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private lateShearEntry_plane_lip from QG.Scalar.Scattering.LateTime.Waves.LateShearEntry
open private lateGapShell_gap_lip from QG.Scalar.Scattering.LateTime.Waves.LateGapShell

/-- An uncut first jet and the scheduled gap shells give uniform size,
secant and leg support bounds for the physical gap kernel. -/
theorem late_gap_entry_of_jet {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} (hs : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hjet : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p : Space3 × Space3,
      (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) → δ ≤ rareSplitGap p → ∀ x y d,
      LateLabJet (fastTreeGap c x y d) p (C / δ ^ 7)) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (I : ℕ → Finset ℕ) (j : ℕ) x y d,
      let B := C / δ ^ 18
      let K := (FastTreeVertex.gap I).kernel c (lateShear c).cut (datedGapCut c W j₀ w.d) j x y d
      (∀ p, δ ≤ ‖planeTriple p‖ → ‖K p‖ ≤ B) ∧
      (∀ p q, δ ≤ ‖planeTriple p‖ → δ ≤ ‖planeTriple q‖ → ‖K p - K q‖ ≤ B * ‖p - q‖) ∧
      (∀ p, δ ≤ ‖planeTriple p‖ → K p ≠ 0 → ∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1) := by
  obtain ⟨A, hA, hJet⟩ := hjet
  obtain ⟨L, hL, hShell⟩ := late_gap_shell hs
  let H : ℝ := A * 32 ^ 7
  let C := H + L * H + 256 * H
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro δ hδ I j x y d
  let B := C / δ ^ 18
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let K := (FastTreeVertex.gap I).kernel c cut D j x y d
  let u := fastTreeFilter cut D (I j) 1
  let f := fastTreeGap c x y d
  let α := δ ^ 2 / 32
  let P := H / δ ^ 14
  let J := L / δ ^ 4
  have hδ₀ : 0 ≤ δ := hδ.1.le
  have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ₀ hδ.2
  have hα : α ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (pow_pos hδ.1 _) (by norm_num), by dsimp only [α]; linarith only [hδsq]⟩
  have hP : 0 ≤ P := div_nonneg hH (pow_nonneg hδ₀ _)
  have hB : 0 ≤ B := div_nonneg hC (pow_nonneg hδ₀ _)
  have hαPrice : A / α ^ 7 = P := by dsimp only [α, P, H]; ring
  have hP₁₈ : P ≤ H / δ ^ 18 :=
    div_le_div_of_nonneg_left hH (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ₀ hδ.2 (by decide : 14 ≤ 18))
  have hPBound : P ≤ B := hP₁₈.trans
    (div_le_div_of_nonneg_right (by dsimp only [C]; nlinarith only [hH, mul_nonneg hL hH])
      (pow_nonneg hδ₀ _))
  obtain ⟨_, hLip, hSupport⟩ := hShell δ hδ (I j)
  have hU (p : Space3 × Space3) : ‖u p‖ ≤ 1 := fastTreeFilter_contract cut D (I j) 1 p
  have hProd (p : Space3 × Space3) : K p = (u p : ℂ) * f p := rfl
  have hCutLip (p q : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖)
      (hq : δ ≤ ‖planeTriple q‖) : ‖u p - u q‖ ≤ J * ‖p - q‖ := by
    simpa only [u, fastTreeFilter, one_smul, J] using hLip p q hp hq
  have hMargin {p : Space3 × Space3} (hp : δ ≤ ‖planeTriple p‖) (hu : u p ≠ 0) :
      (∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1) ∧ δ ^ 2 / 16 ≤ rareSplitGap p :=
    hSupport p hp (by simpa only [u, fastTreeFilter, one_smul] using hu)
  have hBall {p : Space3 × Space3} (hp : δ ≤ ‖planeTriple p‖) (hu : u p ≠ 0)
      {z : Space3 × Space3} (hz : z ∈ Metric.closedBall p (δ ^ 2 / 128)) :
      LateLabJet f z P := by
    have hzp : ‖z - p‖ ≤ δ ^ 2 / 128 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    obtain ⟨hLeg, hGap⟩ := hMargin hp hu
    have hzLeg (i : Fin 3) : ‖planeTriple z i‖ ∈ Icc α 2 := by
      have hDiff : ‖planeTriple z i - planeTriple p i‖ ≤ δ ^ 2 / 64 := by
        have h := (norm_le_pi_norm (planeTriple z - planeTriple p) i).trans (lateShearEntry_plane_lip z p)
        change ‖planeTriple z i - planeTriple p i‖ ≤ _ at h
        linarith only [h, hzp]
      have hLow := norm_sub_norm_le (planeTriple p i) (planeTriple z i)
      have hHigh := norm_sub_norm_le (planeTriple z i) (planeTriple p i)
      rw [norm_sub_rev] at hLow
      exact ⟨by dsimp only [α]; linarith only [hLow, hDiff, (hLeg i).1, sq_nonneg δ],
        by linarith only [hHigh, hDiff, (hLeg i).2, hδsq]⟩
    have hzGap : α ≤ rareSplitGap z := by
      have h := lateGapShell_gap_lip z p
      have hLow := neg_abs_le (rareSplitGap z - rareSplitGap p)
      dsimp only [α]
      linarith only [h, hLow, hGap, hzp]
    simpa only [hαPrice] using hJet α hα z hzLeg hzGap x y d
  have hValue (p : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖) : ‖K p‖ ≤ P := by
    rw [hProd]
    by_cases hu : u p = 0
    · simpa only [hu, Complex.ofReal_zero, zero_mul, norm_zero] using hP
    · have hf := hBall hp hu (Metric.mem_closedBall_self (by positivity : 0 ≤ δ ^ 2 / 128))
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hU p)).trans hf.2.1
  have hNearPrice : P + J * P ≤ B := by
    calc
      _ ≤ H / δ ^ 18 + J * P := add_le_add_left hP₁₈ _
      _ = (H + L * H) / δ ^ 18 := by dsimp only [J, P]; ring
      _ ≤ _ :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg hδ₀ _)
  have hFarPrice : 256 * H / δ ^ 16 ≤ B := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 256 * H) (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ₀ hδ.2 (by decide : 16 ≤ 18))).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hδ₀ _)
  have hNear (p q : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖)
      (hq : δ ≤ ‖planeTriple q‖) (hu : u p ≠ 0) (hpq : ‖p - q‖ ≤ δ ^ 2 / 128) :
      ‖K p - K q‖ ≤ B * ‖p - q‖ := by
    have hpB : p ∈ Metric.closedBall p (δ ^ 2 / 128) := Metric.mem_closedBall_self (by positivity)
    have hqB : q ∈ Metric.closedBall p (δ ^ 2 / 128) := by
      rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hfLip := (convex_closedBall p (δ ^ 2 / 128)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hBall hp hu (z := z) hz).1.differentiableAt one_ne_zero)
      (fun z hz => (hBall hp hu (z := z) hz).2.2) hqB hpB
    have he : K p - K q = (u p : ℂ) * (f p - f q) + ((u p : ℂ) - (u q : ℂ)) * f q := by
      rw [hProd, hProd]
      ring
    rw [he]
    calc
      _ ≤ ‖(u p : ℂ) * (f p - f q)‖ + ‖((u p : ℂ) - (u q : ℂ)) * f q‖ := norm_add_le _ _
      _ ≤ P * ‖p - q‖ + (J * ‖p - q‖) * P := by
        rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hU p)).trans hfLip)
          (mul_le_mul (hCutLip p q hp hq) (hBall hp hu hqB).2.1 (norm_nonneg _)
            ((norm_nonneg _).trans (hCutLip p q hp hq)))
      _ = (P + J * P) * ‖p - q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNearPrice (norm_nonneg _)
  change (∀ p, δ ≤ ‖planeTriple p‖ → ‖K p‖ ≤ B) ∧
    (∀ p q, δ ≤ ‖planeTriple p‖ → δ ≤ ‖planeTriple q‖ → ‖K p - K q‖ ≤ B * ‖p - q‖) ∧
    (∀ p, δ ≤ ‖planeTriple p‖ → K p ≠ 0 → ∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1)
  refine ⟨fun p hp => (hValue p hp).trans hPBound, ?_, ?_⟩
  · intro p q hp hq
    by_cases hpq : ‖p - q‖ ≤ δ ^ 2 / 128
    · by_cases hu : u p ≠ 0
      · exact hNear p q hp hq hu hpq
      by_cases huq : u q ≠ 0
      · rw [norm_sub_rev (K p), norm_sub_rev p]
        exact hNear q p hq hp huq (by rwa [norm_sub_rev q])
      simp only [hProd, not_ne_iff.mp hu, not_ne_iff.mp huq, Complex.ofReal_zero, zero_mul,
        sub_zero, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
    · have hDist := le_of_lt (lt_of_not_ge hpq)
      calc
        _ ≤ ‖K p‖ + ‖K q‖ := norm_sub_le _ _
        _ ≤ P + P := add_le_add (hValue p hp) (hValue q hq)
        _ = (256 * H / δ ^ 16) * (δ ^ 2 / 128) := by
          dsimp only [P]
          field_simp [hδ.1.ne']
          ring
        _ ≤ (256 * H / δ ^ 16) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_left hDist (div_nonneg (by positivity) (pow_nonneg hδ₀ _))
        _ ≤ _ := mul_le_mul_of_nonneg_right hFarPrice (norm_nonneg _)
  · intro p hp hK
    have hu : u p ≠ 0 := by
      intro h
      apply hK
      rw [hProd, h, Complex.ofReal_zero, zero_mul]
    exact (hMargin hp hu).1

end QG.Scalar.Scattering

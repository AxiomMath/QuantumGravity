import QG.Scalar.Scattering.LateTime.Angles.LateDyadicLegs
import QG.Scalar.Scattering.LateTime.Angles.LateLabJet
import QG.Scalar.Scattering.LateTime.Waves.LateOpeningRep

/-! The cut Cartesian shear entry on configurations with hard total. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem lateShearEntry_plane_lip (p q : Space3 × Space3) :
    ‖planeTriple p - planeTriple q‖ ≤ 2 * ‖p - q‖ := by
  have h₁ : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    change ‖(p - q).1‖ ≤ ‖p - q‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h₂ : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    change ‖(p - q).2‖ ≤ ‖p - q‖
    rw [Prod.norm_def]
    exact le_max_right _ _
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i
  · change ‖p.1 - q.1‖ ≤ _
    linarith only [h₁, norm_nonneg (p - q)]
  · change ‖p.2 - q.2‖ ≤ _
    linarith only [h₂, norm_nonneg (p - q)]
  · change ‖(-p.1 - p.2) - (-q.1 - q.2)‖ ≤ _
    rw [show (-p.1 - p.2) - (-q.1 - q.2) = -(p.1 - q.1) - (p.2 - q.2) by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith only [h₁, h₂]

private theorem lateShearEntry_total_le (p : Space3 × Space3) : ‖p.1 + p.2‖ ≤ ‖planeTriple p‖ := by
  have h := norm_le_pi_norm (planeTriple p) (2 : Fin 3)
  change ‖-p.1 - p.2‖ ≤ ‖planeTriple p‖ at h
  rwa [← neg_add', norm_neg] at h

/-- A first-jet bound for the uncut entry implies the required uniform
size, secant and support bounds for the literal cut entry. -/
theorem late_shear_entry_of_jet (c : Constants) (cut : ShearCut) (hfirst : 300 ≤ cut.first)
    (hjet : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p : Space3 × Space3,
      (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) → ∀ x y d,
      LateLabJet (fastTreeShear c x y d) p (C / δ ^ 6)) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x y d,
      let B := C / δ ^ 15
      let K := lateShearEntry c cut x y d
      (∀ p, δ ≤ ‖p.1 + p.2‖ → ‖K p‖ ≤ B) ∧
      (∀ p q, δ ≤ ‖p.1 + p.2‖ → δ ≤ ‖q.1 + q.2‖ → ‖K p - K q‖ ≤ B * ‖p - q‖) ∧
      (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → K p = 0) := by
  obtain ⟨A, hA, hJet⟩ := hjet
  obtain ⟨L, hL, hWeight⟩ := late_dyadic_weight cut
  let H : ℝ := A * 32 ^ 6
  let C := H + 2 * L * H + 128 * H
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro δ hδ x y d
  dsimp only
  let B := C / δ ^ 15
  let K := lateShearEntry c cut x y d
  let w (p : Space3 × Space3) := cut.weight (planeTriple p)
  let f := fastTreeShear c x y d
  let α := δ ^ 2 / 32
  let P := H / δ ^ 12
  let J := 2 * L / δ ^ 3
  have hδ₀ : 0 ≤ δ := hδ.1.le
  have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ₀ hδ.2
  have hα : α ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (pow_pos hδ.1 _) (by norm_num), by dsimp only [α]; linarith only [hδsq]⟩
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hαPrice : A / α ^ 6 = P := by dsimp only [α, P, H]; ring
  have hP₁₅ : P ≤ H / δ ^ 15 :=
    div_le_div_of_nonneg_left hH (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ₀ hδ.2 (by decide : 12 ≤ 15))
  have hPBound : P ≤ B := hP₁₅.trans
    (div_le_div_of_nonneg_right (by dsimp only [C]; nlinarith only [hH, mul_nonneg hL hH])
      (pow_nonneg hδ₀ _))
  have hW (p : Space3 × Space3) : 0 ≤ w p ∧ w p ≤ 1 := weight_bounds cut (planeTriple p)
  have hProd (p : Space3 × Space3) : K p = (w p : ℂ) * f p := rfl
  have hLeg {p : Space3 × Space3} (hp : δ ≤ ‖p.1 + p.2‖) (hw : w p ≠ 0) :
      ∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1 :=
    late_dyadic_legs cut hfirst hδ (hp.trans (lateShearEntry_total_le p)) hw
  have hBall {p : Space3 × Space3} (hp : δ ≤ ‖p.1 + p.2‖) (hw : w p ≠ 0)
      {z : Space3 × Space3} (hz : z ∈ Metric.closedBall p (δ ^ 2 / 64)) :
      LateLabJet f z P := by
    have hzp : ‖z - p‖ ≤ δ ^ 2 / 64 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzLeg (i : Fin 3) : ‖planeTriple z i‖ ∈ Icc α 2 := by
      have hDiff : ‖planeTriple z i - planeTriple p i‖ ≤ δ ^ 2 / 32 := by
        have h := (norm_le_pi_norm (planeTriple z - planeTriple p) i).trans (lateShearEntry_plane_lip z p)
        change ‖planeTriple z i - planeTriple p i‖ ≤ _ at h
        linarith only [h, hzp]
      have hLow := norm_sub_norm_le (planeTriple p i) (planeTriple z i)
      have hHigh := norm_sub_norm_le (planeTriple z i) (planeTriple p i)
      rw [norm_sub_rev] at hLow
      have hLegi := hLeg hp hw i
      exact ⟨by dsimp only [α]; linarith only [hLow, hDiff, hLegi.1],
        by linarith only [hHigh, hDiff, hLegi.2, hδsq]⟩
    simpa only [hαPrice] using hJet α hα z hzLeg x y d
  have hValue (p : Space3 × Space3) (hp : δ ≤ ‖p.1 + p.2‖) : ‖K p‖ ≤ P := by
    rw [hProd]
    by_cases hw : w p = 0
    · simpa only [hw, Complex.ofReal_zero, zero_mul, norm_zero] using hP
    · have hf := hBall hp hw (Metric.mem_closedBall_self (by positivity : 0 ≤ δ ^ 2 / 64))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW p).2).trans hf.2.1
  have hCutLip (p q : Space3 × Space3) (hp : δ ≤ ‖p.1 + p.2‖)
      (hq : δ ≤ ‖q.1 + q.2‖) : |w p - w q| ≤ J * ‖p - q‖ := by
    have h := hWeight δ hδ (planeTriple p) (planeTriple q)
      (hp.trans (lateShearEntry_total_le p)) (hq.trans (lateShearEntry_total_le q))
    refine h.trans ((mul_le_mul_of_nonneg_left (lateShearEntry_plane_lip p q)
      (div_nonneg hL (pow_nonneg hδ₀ _))).trans_eq ?_)
    dsimp only [J]
    ring
  have hNearPrice : P + J * P ≤ B := by
    calc
      _ ≤ H / δ ^ 15 + J * P := add_le_add_left hP₁₅ _
      _ = (H + 2 * L * H) / δ ^ 15 := by dsimp only [J, P]; ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg hδ₀ _)
  have hFarPrice : 128 * H / δ ^ 14 ≤ B := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 128 * H) (pow_pos hδ.1 _)
      (pow_le_pow_of_le_one hδ₀ hδ.2 (by decide : 14 ≤ 15))).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hδ₀ _)
  have hNear (p q : Space3 × Space3) (hp : δ ≤ ‖p.1 + p.2‖)
      (hq : δ ≤ ‖q.1 + q.2‖) (hw : w p ≠ 0) (hpq : ‖p - q‖ ≤ δ ^ 2 / 64) :
      ‖K p - K q‖ ≤ B * ‖p - q‖ := by
    have hpB : p ∈ Metric.closedBall p (δ ^ 2 / 64) := Metric.mem_closedBall_self (by positivity)
    have hqB : q ∈ Metric.closedBall p (δ ^ 2 / 64) := by
      rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hfLip := (convex_closedBall p (δ ^ 2 / 64)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hBall hp hw (z := z) hz).1.differentiableAt one_ne_zero)
      (fun z hz => (hBall hp hw (z := z) hz).2.2) hqB hpB
    have he : K p - K q = (w p : ℂ) * (f p - f q) + ((w p : ℂ) - (w q : ℂ)) * f q := by
      rw [hProd, hProd]
      ring
    rw [he]
    calc
      _ ≤ ‖(w p : ℂ) * (f p - f q)‖ + ‖((w p : ℂ) - (w q : ℂ)) * f q‖ := norm_add_le _ _
      _ ≤ P * ‖p - q‖ + (J * ‖p - q‖) * P := by
        rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hW p).1, Real.norm_eq_abs]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hW p).2).trans hfLip)
          (mul_le_mul (hCutLip p q hp hq) (hBall hp hw hqB).2.1 (norm_nonneg _)
            ((abs_nonneg _).trans (hCutLip p q hp hq)))
      _ = (P + J * P) * ‖p - q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNearPrice (norm_nonneg _)
  change (∀ p, δ ≤ ‖p.1 + p.2‖ → ‖K p‖ ≤ B) ∧
    (∀ p q, δ ≤ ‖p.1 + p.2‖ → δ ≤ ‖q.1 + q.2‖ → ‖K p - K q‖ ≤ B * ‖p - q‖) ∧
    (∀ p, 1 < ‖p.1‖ ∨ 1 < ‖p.2‖ → K p = 0)
  refine ⟨fun p hp => (hValue p hp).trans hPBound, ?_, ?_⟩
  · intro p q hp hq
    by_cases hpq : ‖p - q‖ ≤ δ ^ 2 / 64
    · by_cases hw : w p ≠ 0
      · exact hNear p q hp hq hw hpq
      by_cases hwq : w q ≠ 0
      · rw [norm_sub_rev (K p), norm_sub_rev p]
        exact hNear q p hq hp hwq (by rwa [norm_sub_rev q])
      simp only [hProd, not_ne_iff.mp hw, not_ne_iff.mp hwq, Complex.ofReal_zero, zero_mul,
        sub_zero, norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
    · have hDist := le_of_lt (lt_of_not_ge hpq)
      calc
        _ ≤ ‖K p‖ + ‖K q‖ := norm_sub_le _ _
        _ ≤ P + P := add_le_add (hValue p hp) (hValue q hq)
        _ = (128 * H / δ ^ 14) * (δ ^ 2 / 64) := by
          dsimp only [P]
          field_simp [hδ.1.ne']
          ring
        _ ≤ (128 * H / δ ^ 14) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_left hDist (div_nonneg (by positivity) (pow_nonneg hδ₀ _))
        _ ≤ _ := mul_le_mul_of_nonneg_right hFarPrice (norm_nonneg _)
  · intro p hp
    have hw : w p = 0 := by
      by_contra hn
      have hs (i : Fin 3) (hi : 1 < ‖planeTriple p i‖) : False := by
        have hShell := hi.le.trans (norm_le_pi_norm (planeTriple p) i)
        exact (not_le_of_gt hi) (late_dyadic_legs cut hfirst ⟨zero_lt_one, le_rfl⟩ hShell hn i).2
      rcases hp with hp | hp
      · exact hs 0 hp
      · exact hs 1 hp
    simp only [hProd, hw, Complex.ofReal_zero, zero_mul]

end QG.Scalar.Scattering

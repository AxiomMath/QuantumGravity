import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! Uniform bounds for the value and physical phase derivatives of the
literal finite localized density. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut remainderGrad strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private gradientTaylor_normalized from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

private theorem realize (z : E) : ∃ y : Amp, ∃ hy : X 2 y,
    trialStrongPoint hy = z ∧ xNorm 2 y ≤ Real.sqrt (Fintype.card Component) * ‖z‖ := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  refine ⟨y, hy, Subtype.ext he, ?_⟩
  change xNorm 2 y ≤ _ * ‖(z : Phase)‖
  rw [← he]
  exact xNorm_le_coordinates hy

private theorem remainder_normalized (c : Constants) (z : E) (n : ℕ) (hn : n < 3) :
    iteratedFDeriv ℝ n (trialEinsteinPhysicalRemainder c) 0 (fun _ => z) = 0 := by
  obtain ⟨y, hy, hz, -⟩ := realize z
  rw [← QG.Geometry.iteratedDeriv_ray (trialEinsteinPhysicalRemainder_analytic c), ← hz]
  have hray : (fun t : ℝ => trialEinsteinPhysicalRemainder c (t • trialStrongPoint hy)) =
      fun t : ℝ => trialEinsteinStrongRemainder c (t • coordinates 2 y) := rfl
  rw [hray, QG.Geometry.iteratedDeriv_ray (trialEinsteinStrongRemainder_analytic c)]
  exact trialEinsteinStrongRemainder_normalized c hy n hn

private theorem remainder_bounds (c : Constants) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ (N : ℕ) (z : E), ‖z‖ ≤ r →
      |remainderCut c N z| ≤ B * ‖z‖ ^ 3 ∧ ‖remainderGrad c N z‖ ≤ B * ‖z‖ ^ 2 ∧
      ∀ v w : E, |fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w| ≤
        B * ‖z‖ * weakNorm v * weakNorm w := by
  obtain ⟨r, Cr, hr, hCr, hR⟩ := trialTaylorCutoff_uniform (trialEinsteinPhysicalRemainder_analytic c)
  let G := trialEinsteinPhysicalGradient c
  obtain ⟨s, Cs, hs, hCs, hG⟩ := trialTaylorCutoff_uniform G.analytic
  obtain ⟨u, Cu, hu, hCu, hH⟩ := trialEinsteinTaylorCutoff_physicalBounds c
  let K := Real.sqrt (Fintype.card Component) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let B := max (2 * Cr / r ^ 3) (max (2 * Cs / s ^ 2) (Cu * K))
  refine ⟨min (r / 2) (min (s / 2) (u / K)), B,
    lt_min (half_pos hr) (lt_min (half_pos hs) (div_pos hu hK)),
    (div_pos (by positivity : 0 < 2 * Cr) (pow_pos hr 3)).trans_le (le_max_left _ _), ?_⟩
  intro N z hz
  refine ⟨?_, ?_, ?_⟩
  · have hh := hR z 3 (N + 2) (hz.trans (min_le_left _ _)) (remainder_normalized c z)
    change |remainderCut c N z| ≤ 2 * Cr * (‖z‖ / r) ^ 3 at hh
    apply hh.trans
    rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hh := hG z 2 (N + 1) (hz.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (gradientTaylor_normalized G z)
    change ‖remainderGrad c N z‖ ≤ 2 * Cs * (‖z‖ / s) ^ 2 at hh
    apply hh.trans
    rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · intro v w
    obtain ⟨y, hy, hyz, hyn⟩ := realize z
    obtain ⟨p, hp, hpv, -⟩ := realize v
    obtain ⟨q, hq, hqw, -⟩ := realize w
    have hKS : xNorm 2 y ≤ K * ‖z‖ := hyn.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have hyu : xNorm 2 y ≤ u := hKS.trans (by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hz.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hh := (hH N hy hyu).2 p q hp hq
    change |fderiv ℝ (fderiv ℝ (remainderCut c N))
      (trialStrongPoint hy) (trialStrongPoint hp) (trialStrongPoint hq)| ≤ _ at hh
    rw [hyz, hpv, hqw, ← weakNorm_physical hp, ← weakNorm_physical hq, hpv, hqw] at hh
    refine hh.trans ?_
    have hBK : Cu * K ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hC : Cu * xNorm 2 y ≤ B * ‖z‖ := (mul_le_mul_of_nonneg_left hKS hCu.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBK (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (weakNorm_nonneg _))
      (weakNorm_nonneg _)

/-- One strong chart radius and one bound for all retained degrees and
all nonnegative biases at most the smallness scale. The Hessian uses
the physical, unweighted Fourier norm in both direction slots. -/
theorem trialEinsteinDensity_bounds (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) (t β : ℝ) (z : E),
      0 ≤ β → β ≤ t → ‖z‖ ≤ t → t ≤ r →
      |trialEinsteinDensity c N β z| ≤ C * t ^ 5 ∧
      ‖trialEinsteinDensityGradient c N β z‖ ≤ C * t ^ 4 ∧
      ∀ v w : E, |fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β)) z v w| ≤
        C * t ^ 3 * weakNorm v * weakNorm w := by
  obtain ⟨r, B, hr, hB, h⟩ := remainder_bounds c
  let K := ‖weakHilbert‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let V := K ^ 2 * (B + K ^ 2)
  let D := K ^ 2 * B + (B + 2 * K ^ 2)
  let H := K ^ 2 * B + 8 * K ^ 2 * B + 2 * (B + 2 * K ^ 2) + 8 * K ^ 2
  refine ⟨r, max V (max D H), hr, (show 0 < V by dsimp [V]; positivity).trans_le
    (le_max_left _ _), ?_⟩
  intro N t β z hβ hβt hzt htr
  have ht := hβ.trans hβt
  have hwk (u : E) : weakNorm u ≤ K * ‖u‖ :=
    (weakHilbert.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
  have hwz : weakNorm z ≤ K * t := (hwk z).trans (mul_le_mul_of_nonneg_left hzt hK.le)
  have he₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have he : strongFree z ≤ K ^ 2 * t ^ 2 := by
    rw [strongFree_weakNorm, ← mul_pow]
    exact pow_le_pow_left₀ (weakNorm_nonneg _) hwz _
  obtain ⟨hR, hG, hH⟩ := h N z (hzt.trans htr)
  have hR' : |remainderCut c N z| ≤ B * t ^ 3 :=
    hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzt _) hB.le)
  have hG' : ‖remainderGrad c N z‖ ≤ B * t ^ 2 :=
    hG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzt _) hB.le)
  have hGweak : weakNorm (remainderGrad c N z) ≤ K * B * t ^ 2 := by
    rw [mul_assoc]
    exact (hwk _).trans (mul_le_mul_of_nonneg_left hG' hK.le)
  have hsum (b : ℝ) (hb : 0 ≤ b) :
      |remainderCut c N z + (b * β) * strongFree z| ≤ (B + b * K ^ 2) * t ^ 3 := calc
    _ ≤ |remainderCut c N z| + |(b * β) * strongFree z| := abs_add_le _ _
    _ = |remainderCut c N z| + (b * β) * strongFree z := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hb hβ) he₀)]
    _ ≤ B * t ^ 3 + (b * t) * (K ^ 2 * t ^ 2) := by gcongr
    _ = _ := by ring
  have hp (v : E) : |trialWeakPhasePair z v| ≤ 2 * (K * t * weakNorm v) :=
    (weakPair_abs z v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwz (weakNorm_nonneg _)) (by norm_num))
  have hpg (v : E) : |trialWeakPhasePair (remainderGrad c N z) v| ≤
      2 * (K * B * t ^ 2 * weakNorm v) :=
    (weakPair_abs _ v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGweak (weakNorm_nonneg _)) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · have hs := hsum 1 zero_le_one
    rw [one_mul, one_mul] at hs
    calc
      |trialEinsteinDensity c N β z| = strongFree z * |remainderCut c N z + β * strongFree z| := by
        rw [trialEinsteinDensity, abs_mul, abs_of_nonneg he₀]
      _ ≤ (K ^ 2 * t ^ 2) * ((B + K ^ 2) * t ^ 3) := by gcongr
      _ = V * t ^ 5 := by dsimp [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hs := hsum 2 (by norm_num)
    calc
      ‖trialEinsteinDensityGradient c N β z‖ ≤
          strongFree z * ‖remainderGrad c N z‖ +
            |remainderCut c N z + (2 * β) * strongFree z| * ‖z‖ := by
        unfold trialEinsteinDensityGradient
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg he₀] using norm_add_le
          (strongFree z • remainderGrad c N z) ((remainderCut c N z + (2 * β) * strongFree z) • z)
      _ ≤ (K ^ 2 * t ^ 2) * (B * t ^ 2) + ((B + 2 * K ^ 2) * t ^ 3) * t := by gcongr
      _ = D * t ^ 4 := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · intro v w
    have hv₀ := weakNorm_nonneg v
    have hw₀ := weakNorm_nonneg w
    have hh : |fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w| ≤ B * t * weakNorm v * weakNorm w :=
      (hH v w).trans (by gcongr)
    have hs := hsum 2 (by norm_num)
    rw [trialEinsteinDensity_hessian]
    calc
      _ ≤ strongFree z * |fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w| +
          |trialWeakPhasePair z v| * |trialWeakPhasePair (remainderGrad c N z) w| +
          |trialWeakPhasePair z w| * |trialWeakPhasePair (remainderGrad c N z) v| +
          |remainderCut c N z + (2 * β) * strongFree z| * |trialWeakPhasePair v w| +
          (2 * β) * (|trialWeakPhasePair z v| * |trialWeakPhasePair z w|) := by
        have hfive (a b c d e : ℝ) :
            |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
          linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
            abs_add_le (a + b) c, abs_add_le a b]
        simpa only [abs_mul, abs_of_nonneg he₀, abs_of_nonneg (show 0 ≤ 2 * β by positivity)] using
          hfive (strongFree z * fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w)
            (trialWeakPhasePair z v * trialWeakPhasePair (remainderGrad c N z) w)
            (trialWeakPhasePair z w * trialWeakPhasePair (remainderGrad c N z) v)
            ((remainderCut c N z + (2 * β) * strongFree z) * trialWeakPhasePair v w)
            ((2 * β) * (trialWeakPhasePair z v * trialWeakPhasePair z w))
      _ ≤ (K ^ 2 * t ^ 2) * (B * t * weakNorm v * weakNorm w) +
          (2 * (K * t * weakNorm v)) * (2 * (K * B * t ^ 2 * weakNorm w)) +
          (2 * (K * t * weakNorm w)) * (2 * (K * B * t ^ 2 * weakNorm v)) +
          ((B + 2 * K ^ 2) * t ^ 3) * (2 * (weakNorm v * weakNorm w)) +
          (2 * t) * ((2 * (K * t * weakNorm v)) * (2 * (K * t * weakNorm w))) := by
        have habs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
            a * b ≤ c * d := mul_le_mul hac hbd hb (ha.trans hac)
        exact add_le_add
          (add_le_add (add_le_add (add_le_add (habs he₀ (abs_nonneg _) he hh)
              (habs (abs_nonneg _) (abs_nonneg _) (hp v) (hpg w)))
              (habs (abs_nonneg _) (abs_nonneg _) (hp w) (hpg v)))
            (habs (abs_nonneg _) (abs_nonneg _) hs (weakPair_abs v w)))
          (habs (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hβt (by norm_num))
            (habs (abs_nonneg _) (abs_nonneg _) (hp v) (hp w)))
      _ = H * t ^ 3 * weakNorm v * weakNorm w := by dsimp [H]; ring
      _ ≤ _ := by
        have hmax : H ≤ max V (max D H) := (le_max_right _ _).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity)) hv₀) hw₀

end QG.Scalar.Scattering

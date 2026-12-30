import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairSmallMass
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescribedLimit
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail

/-! A small-energy estimate for the full physical generator on its
finite-occupation core. -/

noncomputable section
set_option maxHeartbeats 900000
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private trialPrescribedCoreElement_eq_sum from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescribedLimit

private theorem norm_le_of_occupationCore_inner {P : Four} {hP : P ∈ futureCone}
    (w : FixedTotalOccupationSum P hP) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v : fixedTotalFiniteOccupations P hP, ‖⟪v.val, w⟫_ℂ‖ ≤ r * ‖v.val‖) :
    ‖w‖ ≤ r := by
  let D : Set (FixedTotalOccupationSum P hP) := {v | ‖⟪v,w⟫_ℂ‖ ≤ r * ‖v‖}
  have hclosed : IsClosed D := isClosed_le (continuous_id.inner continuous_const).norm
    (continuous_const.mul continuous_norm)
  have hw : w ∈ D := closure_minimal (fun v hv => h ⟨v,hv⟩) hclosed
    (dense_fixedTotalFiniteOccupations P hP w)
  by_cases hz : w = 0
  · simpa [hz] using hr
  · change ‖⟪w,w⟫_ℂ‖ ≤ r * ‖w‖ at hw
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hw
    change ‖((‖w‖ : ℝ) : ℂ)‖ ^ 2 ≤ r * ‖w‖ at hw
    rw [Complex.norm_real, norm_norm, pow_two] at hw
    exact le_of_mul_le_mul_right hw (norm_pos_iff.mpr hz)

/-- The full generator on the physical core costs E² times a sixth
logarithmic power and one incoming occupation factor. The bound is uniform
in the trial profiles with the specified supremum bound. -/
theorem exists_trialPrescribed_fixedTotal_small_core_norm (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants) (B : ℝ), 0 ≤ B →
          ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
            ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
              ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ ε →
                ∀ (S : Spectrum (fixedTotalOccupationSumHilbert P hP))
                  (hD : fixedTotalFiniteOccupations P hP ≤ S.operator.domain),
                  (∀ u v : fixedTotalFiniteOccupations P hP,
                    ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ =
                      fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v) →
                  ∀ (n : ℕ) (u : fixedTotalFiniteOccupations P hP), (∀ m > n, u.val m = 0) →
                    ‖S.operator ⟨u.val, hD u.property⟩‖ ≤
                      (C * P.1^2 * (1+|Real.log P.1|)^6) * ((n : ℝ)+1) * ‖u.val‖ := by
  obtain ⟨R,hRa,hRp,hRcap,hOrd⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  refine ⟨R,hRa,hRp,hRcap, ?_⟩
  intro A hA hratio hRs c B hB
  obtain ⟨ε,hε,C,hC,hQuartic⟩ := exists_fixedTotalTrialPairLifted_small_count_bound A c B hB
  obtain ⟨Co,hCo,ho⟩ := exists_fixedTotalOriginalMark_bound A c hratio
  obtain ⟨Ca,hCa,ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  let D := ∑' d, ordinaryDegreeBudget 1 0 univ d
  have hD₀ : 0 ≤ D := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one _ _)
  let J := C + (2*Co + 2*Ca + D*c.vertex^2)
  refine ⟨min ε c.vertex⁻¹, lt_min hε (inv_pos.mpr (vertex_pos c)),
    J, by dsimp only [J]; positivity, ?_⟩
  intro β hβ hβB P hP hεP S hDomain hEntry n u hu
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hV : c.vertex * P.1 ≤ 1 := by
    calc
      _ ≤ c.vertex * c.vertex⁻¹ :=
        mul_le_mul_of_nonneg_left (hεP.trans (min_le_right _ _)) (vertex_pos c).le
      _ = 1 := mul_inv_cancel₀ (vertex_pos c).ne'
  let L := (1 + |Real.log P.1|)^6
  have hL : 1 ≤ L := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hL₀ := zero_le_one.trans hL
  have hQ := trialQuarticBlock_column_bound_of_lifted A c β hP
    (show 0 ≤ C * P.1^2 * L by positivity)
    (hQuartic β hβ hβB P.1 ⟨hE, hεP.trans (min_le_left _ _)⟩ hP le_rfl) n u
  have hO := fixedTotalMarkedCore_column_bound (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c) (show 0 ≤ Co * P.1 ^ 2 by positivity)
    (fun n u v => (ho hP n u v).2.2.1) (fun n u v => (ho hP n u v).2.2.2) n u
  have hA' := fixedTotalMarkedCore_column_bound (addedMarkBlock A c)
    (fixedTotalAddedMark_support A c) (show 0 ≤ Ca * P.1 ^ 2 by positivity)
    (fun n u v => (ha hP n u v).2.2.1) (fun n u v => (ha hP n u v).2.2.2) n u
  obtain ⟨hInt, _, K, _, hK, hKentry⟩ := hOrd A hA c hE.le hP le_rfl univ
  have hOrdPrice : ‖K‖ ≤ D*c.vertex^2*P.1^2 := by
    have h := ordinaryDegreeBudget_tsum_le_rpow (U := c.vertex*P.1) (q := 2)
      ⟨by positivity [vertex_pos c], hV⟩ (by norm_num) univ
      (fun d _ hd => by
        have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    exact (hK.trans h).trans_eq (by rw [Real.rpow_two, mul_pow]; ring)
  apply norm_le_of_occupationCore_inner _ (by positivity)
  intro v
  rw [hEntry, trialPrescribedCoreElement_eq_sum A c β hβ hβB hratio hRs hP hInt, ← hKentry]
  have hKuv : ‖⟪v.val, K u.val⟫_ℂ‖ ≤ (D*c.vertex^2*P.1^2) * ‖u.val‖ * ‖v.val‖ :=
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hOrdPrice (norm_nonneg _)))
      (norm_nonneg _))).trans_eq (by ring)
  let M := ((n : ℝ) + 1) * ‖u.val‖ * ‖v.val‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA₀ : 0 ≤ 2*Co + 2*Ca + D*c.vertex^2 := by positivity
  have hA₁ : (2*Co + 2*Ca + D*c.vertex^2) ≤ (2*Co + 2*Ca + D*c.vertex^2) * L :=
    le_mul_of_one_le_right hA₀ hL
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hQ v hu) (hO v hu)))
    ((norm_add_le _ _).trans (add_le_add (hA' v hu) hKuv))).trans ?_)
  have htail : (D*c.vertex^2*P.1^2) * ‖u.val‖ * ‖v.val‖ ≤
      (D*c.vertex^2*P.1^2) * M := by
    have hm : (1 : ℝ) ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    dsimp only [M]
    rw [mul_assoc (D*c.vertex^2*P.1^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hm) (norm_nonneg _))
      (by positivity)
  refine (add_le_add (le_refl _) (add_le_add (le_refl _) htail)).trans ?_
  calc
    _ = (C * P.1^2 * L + (2*Co + 2*Ca + D*c.vertex^2) * P.1^2) * M := by
      change ((C * P.1^2 * L) * ((n : ℝ)+1) * ‖u.val‖ * ‖v.val‖ +
        2 * (Co * P.1^2) * ((n : ℝ)+1) * ‖u.val‖ * ‖v.val‖) +
        (2 * (Ca * P.1^2) * ((n : ℝ)+1) * ‖u.val‖ * ‖v.val‖ +
        D*c.vertex^2*P.1^2*M) = _
      dsimp only [M]
      ring
    _ ≤ ((C + (2*Co + 2*Ca + D*c.vertex^2)) * P.1^2 * L) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      have hp := mul_le_mul_of_nonneg_right hA₁ (sq_nonneg P.1)
      linarith only [hp]
    _ = _ := by dsimp only [J,M]; ring

end QG.Scalar.Scattering

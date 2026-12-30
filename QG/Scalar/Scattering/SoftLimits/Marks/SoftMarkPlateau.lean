import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff
import QG.Scalar.Scattering.Collision.Generators.Support

/-! The radial cutoff plateaus for a single soft marked leg. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

private theorem eventually_mul_lt {u B : ℝ} (hu : 0 < u) (hB : 0 < B) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), u * a < B := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hB hu)] with a ha
  exact (mul_comm a u) ▸ (lt_div_iff₀ hu).mp ha.2

/-- The estimates hold for every point in each band at the same scale. -/
private theorem softBand {L U δ K : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hd : 0 < δ) (hK : 0 < K) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (L * a) (U * a),
      ∀ ρ ∈ Icc (δ * a^5) (K * a^5), 2 * x^6 ≤ ρ ∧ 2 * ρ ≤ x^4 ∧ x^4 < δ := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_mul_lt (show 0 < 2 * U^6 by positivity) hd,
    eventually_mul_lt (show 0 < 2 * K by positivity) (pow_pos hL 4),
    eventually_mul_lt (pow_pos hU 4) hd] with a ha hLower hUpper hHard
  intro x hx ρ hρ
  have hLa : 0 ≤ L * a := (mul_pos hL ha.1).le
  have hx₀ : 0 ≤ x := hLa.trans hx.1
  have ha₄ : a^4 ≤ a := by
    calc
      a^4 = a * a^3 := by ring
      _ ≤ a := mul_le_of_le_one_right ha.1.le (pow_le_one₀ ha.1.le ha.2.le)
  refine ⟨?_, ?_, ?_⟩
  · calc
      2 * x^6 ≤ 2 * (U * a)^6 := by gcongr; exact hx.2
      _ = (2 * U^6 * a) * a^5 := by ring
      _ ≤ δ * a^5 := mul_le_mul_of_nonneg_right hLower.le (pow_nonneg ha.1.le 5)
      _ ≤ ρ := hρ.1
  · calc
      2 * ρ ≤ 2 * (K * a^5) := by gcongr; exact hρ.2
      _ = (2 * K * a) * a^4 := by ring
      _ ≤ L^4 * a^4 := mul_le_mul_of_nonneg_right hUpper.le (pow_nonneg ha.1.le 4)
      _ = (L * a)^4 := by ring
      _ ≤ x^4 := pow_le_pow_left₀ hLa hx.1 4
  · calc
      x^4 ≤ (U * a)^4 := pow_le_pow_left₀ hx₀ hx.2 4
      _ = U^4 * a^4 := mul_pow U a 4
      _ ≤ U^4 * a := mul_le_mul_of_nonneg_left ha₄ (pow_nonneg hU.le 4)
      _ < δ := hHard

theorem softMarkPlateau (A : CollisionData) (c : Constants) {δ K : ℝ}
    (hd : 0 < δ) (hK : 0 < K) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (p : Shell 2) (q : Shell 3),
      invariantMass (total p) ∈ Set.Icc (δ*a) (K*a) →
      markedRho p q 2 ∈ Set.Icc (δ*a^5) (K*a^5) →
      (∀ j, j ≠ 2 → δ ≤ markedRho p q j) →
      let t := invariantMass (total p)/c.mass
      let z := markedZ c p
      let ρ := markedRho p q 2
      A.ceiling t = 1 ∧ A.ratio t ρ = 1 ∧ A.zeta (z / A.Rs) = 1 ∧
      A.χ (ρ/z^6) = 1 ∧ A.χ (z^4/ρ) = 1 ∧
      ∀ j, j ≠ 2 → markedWindow A c p q j = 0 ∧ ∀ i l, originalMark A c p q j i l = 0 := by
  have hm₀ := planck_pos c
  have hv := vertex_pos c
  have hRs := A.decreasing.2.2
  obtain ⟨b, hb, hCeiling⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp A.windows.2.1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_mul_lt (div_pos hK hm₀) (lt_min hb (by norm_num : (0 : ℝ) < 1/2)),
    eventually_mul_lt (show 0 < 2 * (c.vertex * K) by positivity) hRs,
    softBand (div_pos hd hm₀) (div_pos hK hm₀) hd hK,
    softBand (mul_pos hv hd) (mul_pos hv hK) hd hK]
    with a ha hTcap hZcap hTband hZband
  intro p q hm hSoft hOther
  dsimp only
  let t := invariantMass (total p) / c.mass
  let z := markedZ c p
  let ρ := markedRho p q 2
  have hmPos : 0 < invariantMass (total p) := (mul_pos hd ha.1).trans_le hm.1
  have ht : 0 < t := div_pos hmPos hm₀
  have hz : 0 < z := mul_pos hv hmPos
  have hρ : 0 < ρ := (mul_pos hd (pow_pos ha.1 5)).trans_le hSoft.1
  have htBand : t ∈ Icc ((δ / c.mass) * a) ((K / c.mass) * a) := by
    simpa only [mem_Icc, t, div_mul_eq_mul_div] using
      And.intro (div_le_div_of_nonneg_right hm.1 hm₀.le)
        (div_le_div_of_nonneg_right hm.2 hm₀.le)
  have hzBand : z ∈ Icc ((c.vertex * δ) * a) ((c.vertex * K) * a) := by
    simpa only [mem_Icc, z, markedZ, mul_assoc] using
      And.intro (mul_le_mul_of_nonneg_left hm.1 hv.le)
        (mul_le_mul_of_nonneg_left hm.2 hv.le)
  have hTsmall := htBand.2.trans_lt hTcap
  have htRange : t ∈ Ioo 0 (1/2 : ℝ) := ⟨ht, hTsmall.trans_le (min_le_right _ _)⟩
  obtain ⟨htLower, htUpper, htHard⟩ := hTband t htBand ρ hSoft
  obtain ⟨hzLower, hzUpper, hzHard⟩ := hZband z hzBand ρ hSoft
  have hzCap : 2 * (z / A.Rs) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hRs, one_mul]
    calc
      2 * z ≤ 2 * ((c.vertex * K) * a) := by gcongr; exact hzBand.2
      _ = 2 * (c.vertex * K) * a := by ring
      _ ≤ A.Rs := hZcap.le
  have hzeta : A.zeta (z / A.Rs) = 1 := by
    rw [CollisionData.zeta, A.step.2.1 _ hzCap, sub_zero]
  change A.ceiling t = 1 ∧ A.ratio t ρ = 1 ∧ A.zeta (z / A.Rs) = 1 ∧
    A.χ (ρ / z^6) = 1 ∧ A.χ (z^4 / ρ) = 1 ∧ _
  refine ⟨hCeiling ⟨ht, hTsmall.trans_le (min_le_left _ _)⟩,
    (A.windows.2.2.2 t htRange).2 ρ ⟨htLower, (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩,
    hzeta, A.step.2.2 _ ((le_div_iff₀ (pow_pos hz 6)).mpr hzLower),
    A.step.2.2 _ ((le_div_iff₀ hρ).mpr hzUpper), ?_⟩
  · simpa only [mul_comm] using htUpper
  · intro j hj
    have hjHard := hOther j hj
    constructor
    · by_contra hn
      exact (not_lt_of_ge (hjHard.trans' hzHard.le))
        (markedWindow_cuts A c p q j hmPos hn).softUpper
    · intro i l
      have hRatio : A.ratio t (markedRho p q j) = 0 := by
        by_contra hn
        have hSupp : markedRho p q j ∈ tsupport (A.ratio t) := subset_closure hn
        exact (not_lt_of_ge ((A.windows.2.2.2 t htRange).1 hSupp).2) (htHard.trans_le hjHard)
      apply originalMark_zero
      unfold Canonical.originalWindow
      dsimp only
      change A.ratio (invariantMass (total p) / c.mass)
        (-minkowski (total p) (nullVec (q j)) / invariantMass (total p)^2) = 0 at hRatio
      rw [hRatio, mul_zero]

end QG.Scalar.Scattering

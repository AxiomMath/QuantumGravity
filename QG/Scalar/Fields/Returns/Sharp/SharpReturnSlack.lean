import QG.Scalar.Fields.Returns.Sharp.SharpAnnularPrice
import QG.Scalar.Fields.Returns.Sharp.SharpReturnDomain

/-! Negative powers under a positive-power comparison with unequal orders,
and the resulting test when the sharp exponent has slack. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H K : Hilbert}

theorem transfer_inversePower_price_of_loss (A : Spectrum H) (B : Spectrum K)
    (hA : A.nonnegative) (hB : B.nonnegative) (U : Unitary H K)
    {r j C D : ℝ} (hj : 0 ≤ j) (hC : 0 ≤ C)
    (hCompare : ∀ v w, Graph (B.power j) v w → A.graphBound r (U.symm v) (C * ‖w‖))
    {v u : H.E} (hv : Graph (A.power (-r)) v u) (hD : ‖u‖ ≤ D) :
    B.graphBound (-j) (U v) (C * D) := by
  let g := inversePower B j (U v)
  have hgpos : Graph (B.power j) g (U v) := by
    have h := (inversePowerAt hB hj).1.graph (U v)
    simpa only [g, zero_smul, add_zero] using h
  have hg := (powerInverseGraph hB j _ _).mp hgpos
  have hfpos : Graph (B.power j) (inversePower B j g) g := by
    have h := (inversePowerAt hB hj).1.graph g
    simpa only [zero_smul, add_zero] using h
  obtain ⟨w, hw, hwN⟩ := hCompare _ _ hfpos
  have hpair : ⟪u,w⟫_ℂ = ⟪g,g⟫_ℂ := calc
    _ = ⟪v,U.symm (inversePower B j g)⟫_ℂ := symmetricPair
      (symmetricOfSelfAdjoint (powerSelfAdjoint A (-r))) hv
        ((powerInverseGraph hA r _ _).mp hw)
    _ = ⟪U v,inversePower B j g⟫_ℂ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (U.inner_map_map v (U.symm (inversePower B j g))).symm
    _ = _ := (symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint B (-j))) hg
      ((powerInverseGraph hB j _ _).mp hfpos)).symm
  refine ⟨g, hg, ?_⟩
  have hnorm : ‖g‖ ^ 2 ≤ (C * D) * ‖g‖ := calc
    _ = (⟪g,g⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = (⟪u,w⟫_ℂ).re := by rw [hpair]
    _ ≤ ‖u‖ * ‖w‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ D * (C * ‖g‖) := mul_le_mul hD hwN (norm_nonneg _) ((norm_nonneg _).trans hD)
    _ = _ := by ring
  by_cases hzero : g = 0
  · simpa only [hzero, norm_zero] using mul_nonneg hC ((norm_nonneg _).trans hD)
  · exact le_of_not_gt fun h => ((mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hzero)).not_ge)
      (by simpa only [pow_two] using hnorm)

theorem sharp_physical_inversePower_price_of_loss {c : Constants} {x : Realized c}
    (B : Spectrum K) (hB : B.nonnegative) (U : Unitary x.H K)
    {r j C a D : ℝ} (hr : 0 ≤ r) (hj : 0 ≤ j) (hC : 0 ≤ C) (ha : 0 < a) (hD : 0 < D)
    (hCompare : ∀ v w, Graph (B.power j) v w →
      x.F.energy.graphBound r (U.symm v) (C * ‖w‖))
    {v : x.H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n v k σ ≠ 0 → D*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) :
    B.graphBound (-j) (U v) (C * D^(-r) * a^(-(5*r/3)) * ‖v‖) := by
  have hD' : 0 < D*a^(5/3 : ℝ) := by positivity
  obtain ⟨u, hu, huN⟩ := inversePower_price_of_lower_support x.F.energy hr hD'.le
    (freeEnergy_lower_support hv)
  have hcomp : (1+D*a^(5/3 : ℝ))^(-r) ≤ D^(-r) * a^(-(5*r/3)) := by
    refine (Real.rpow_le_rpow_of_nonpos hD' (by linarith) (neg_nonpos.mpr hr)).trans_eq ?_
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]
    congr 2
    ring
  have huN' : ‖u‖ ≤ D^(-r) * a^(-(5*r/3)) * ‖v‖ :=
    huN.trans (mul_le_mul_of_nonneg_right hcomp (norm_nonneg _))
  obtain ⟨w, hw, hwN⟩ := transfer_inversePower_price_of_loss x.F.energy B
    (QG.Boson.freeOrbit x.F c.quantum).positive hB U hj hC hCompare hu huN'
  exact ⟨w, hw, hwN.trans_eq (by ring)⟩

/-- A phase-independent overlap gives unbounded ratios whenever the decay
exponent of the inverse output norm exceeds the growth exponent of the input. -/
theorem dense_weighted_graphTests_of_pairing_with_slack {s : Set ℝ}
    (A : Spectrum H) (B : Spectrum K) (hB : B.nonnegative)
    {p pIn r j : ℝ} (hslack : pIn < 5*r/3) (U : s → Between H K)
    (v u : ℝ → H.E) (f g : ℝ → s → K.E) {C D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hIn : ∀ᶠ a in atTop, Graph (A.power p) (v a) (u a) ∧ ‖u a‖ ≤ C * a ^ pIn)
    (hOut : ∀ᶠ a in atTop, ∀ t, Graph (B.power (-j)) (f a t) (g a t) ∧
      ‖g a t‖ ≤ D * a ^ (-(5*r/3)))
    (hPair : ∀ a₀ : ℝ, Dense {t : s | ∃ a > a₀, δ ≤ ‖⟪f a t, U t (v a)⟫_ℂ‖})
    (N : ℕ) :
    Dense {t : s | ∃ x y, Graph (A.power p) x y ∧
      ¬ B.graphBound j (U t x) ((N : ℝ) * ‖y‖)} := by
  let k := 5*r/3 - pIn
  have hk : 0 < k := sub_pos.mpr hslack
  have hgrowth := (tendsto_rpow_atTop hk).eventually_gt_atTop (D * (N : ℝ) * C / δ)
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp (hIn.and (hOut.and hgrowth))
  refine (hPair (max 0 a₀)).mono ?_
  rintro t ⟨a, ha, hpair⟩
  have ha' : 0 < a := (le_max_left _ _).trans_lt ha
  obtain ⟨⟨hvin, hu⟩, hout, hgrow⟩ := ha₀ a ((le_max_right _ _).trans ha.le)
  obtain ⟨hf, hg⟩ := hout t
  refine ⟨v a, u a, hvin, ?_⟩
  rintro ⟨w, hw, hnorm⟩
  have hpEq := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint B (-j))) hf
    ((powerInverseGraph hB j _ _).mp hw)
  have hupper : δ ≤ (D * a ^ (-(5*r/3))) * ((N : ℝ) * (C * a ^ pIn)) := calc
    δ ≤ ‖⟪g a t,w⟫_ℂ‖ := by rwa [hpEq]
    _ ≤ ‖g a t‖ * ‖w‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul hg (hnorm.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))
      (norm_nonneg _) (by positivity)
  have hlarge : D * (N : ℝ) * C < δ * a ^ k :=
    ((div_lt_iff₀ hδ).mp hgrow).trans_eq (mul_comm _ _)
  have hcoef : a ^ pIn * a ^ (-(5*r/3)) * a ^ k = 1 := by
    rw [← Real.rpow_add ha', ← Real.rpow_add ha',
      show pIn + -(5*r/3) + k = 0 by dsimp [k]; ring, Real.rpow_zero]
  have hcontr := mul_le_mul_of_nonneg_right hupper (Real.rpow_nonneg ha'.le k)
  rw [show (D * a ^ (-(5*r/3)) * ((N : ℝ) * (C * a ^ pIn))) * a ^ k =
    D * (N : ℝ) * C * (a ^ pIn * a ^ (-(5*r/3)) * a ^ k) by ring, hcoef, mul_one] at hcontr
  exact (not_lt_of_ge hcontr) hlarge

end QG.Scalar.Fields

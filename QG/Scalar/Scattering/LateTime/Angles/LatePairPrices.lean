import QG.Scalar.Scattering.LateTime.Angles.LateRestRow
import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle

/-! Summable logarithmic jet prices for the adjusted pair bands. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

private theorem latePairPrices_odd_jet (A : CollisionData) (c : Constants) (d : Data)
    (k : ℕ) {p q : Shell 2} (hp : total p = (1, 0)) (hq : total q = (1, 0))
    (i j : Spins 2) {δ E e B : ℝ} (hE : E ≤ e)
    (h : LateRestJet 0 e B (lateRestCurve (m := 0) (l := 0) (pairKernel A c true) p q i j)) :
    LateRestJet δ E B (lateRestCurve (m := 0) (l := 0) (block d A c (2*k+1) 2 2) p q i j) := by
  let w := d.angular k (pairDistance p q i j)
  have hpF : total p ∈ futureCone := by rw [hp]; norm_num [futureCone]
  have hCurve :
      lateRestCurve (m := 0) (l := 0) (block d A c (2*k+1) 2 2) p q i j =
        fun y => (w : ℂ) * lateRestCurve (m := 0) (l := 0) (pairKernel A c true) p q i j y := by
    funext y
    have hCos : pairCos (Real.exp y • p) (Real.exp y • q) i j = pairCos p q i j :=
      pairCos_momentumMap_smul identityBoost (Real.exp_pos y) p q hpF (hp.trans hq.symm) i j
    have hDist : pairDistance (Real.exp y • p) (Real.exp y • q) i j = pairDistance p q i j := by
      rw [pairDistance, pairDistance, hCos]
    simp only [lateRestCurve, Nat.zero_add, pow_zero, Complex.ofReal_one, one_mul,
      block_original, originalLaw, hDist, w]
  have hw : ‖(w : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (d.nonneg _ _)]
    exact lowerClock_angular_le_one d _ _
  rw [hCurve]
  intro y hy
  obtain ⟨hs, hf, hd⟩ := h y ⟨(Real.exp_pos y).le, hy.2.trans hE⟩
  refine ⟨contDiffAt_const.mul hs, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hf
  · rw [deriv_const_mul _ (hs.differentiableAt (by norm_num)), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hd

/-- A price for the adjusted pair kernel supplies summable prices for all its
angular bands. The energy strip is chosen independently of the lower mass
and the band index. -/
theorem late_pair_prices (A : CollisionData) (c : Constants) (d : Data)
    (h : ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      LateRestRow (m := 0) (l := 0) (pairKernel A c true) 0 e C) :
    LateRestPrices A c d 0 0 := by
  obtain ⟨e, he, C, hC, hRow⟩ := h
  obtain ⟨L, hL, hIndex⟩ := lowerClock_pair_band_index d A c
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let γ := c.G / c.hbar
  have hγ : 0 < γ := div_pos c.gravity c.quantum
  let T := min 1 (A.edge / 2)
  have hT : 0 < T := lt_min one_pos (half_pos A.small.2.1)
  let R := Real.sqrt (T / γ)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hT hγ)
  have hR2 : R^2 = T / γ := Real.sq_sqrt (div_nonneg hT.le hγ.le)
  let E := min e (R / 2)
  have hE : 0 < E := lt_min he (half_pos hR)
  have hEe : E ≤ e := min_le_left _ _
  have hER : E < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  let H := L * (8 / γ)^2
  have hH : 0 ≤ H := mul_nonneg hL0 (sq_nonneg _)
  refine ⟨E, hE, 4, C * (H + 1), by positivity, ?_⟩
  intro δ hδ
  let N := ⌈H / δ^4⌉₊
  let S := (Finset.range N).image (fun k : ℕ => 2*k+1)
  let F (b : ℕ) := if b ∈ S then C else 0
  have hOutside (b : ℕ) (hb : b ∉ S) : F b = 0 := ite_eq_right hb
  have hCard : S.card = N := by
    rw [Finset.card_image_of_injective _ (by intro a b hab; dsimp only at hab; omega), Finset.card_range]
  have hN : (N : ℝ) ≤ (H + 1) / δ^4 := by
    have hd : 0 < δ^4 := pow_pos hδ.1 _
    have hδ4 : δ^4 ≤ 1 := pow_le_one₀ hδ.1.le hδ.2
    calc
      (N : ℝ) ≤ H / δ^4 + 1 := (Nat.ceil_lt_add_one (div_nonneg hH hd.le)).le
      _ ≤ H / δ^4 + 1 / δ^4 :=
        add_le_add_right ((le_div_iff₀ hd).mpr (show 1 * δ^4 ≤ 1 by rwa [one_mul])) _
      _ = _ := by rw [← add_div]
  refine ⟨F, summable_of_ne_finset_zero hOutside, ?_, ?_⟩
  · rw [tsum_eq_sum hOutside]
    calc
      (∑ b ∈ S, F b) = (N : ℝ) * C := by
        rw [Finset.sum_congr rfl (fun b hb => show F b = C from ite_eq_left hb)]
        simp only [Finset.sum_const, hCard, nsmul_eq_mul]
      _ ≤ C * (H + 1) / δ^4 := by
        rw [mul_comm (N : ℝ), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hN hC
  · have hSupported {p q : Shell 2} (hp : total p = (1, 0)) (hq : total q = (1, 0))
        (k : ℕ) (i j : Spins 2) (z : ℝ) (hz : Real.exp z ∈ Ioo (δ/2) R)
        (hn : block d A c (2*k+1) 2 2 (Real.exp z • p) (Real.exp z • q) i j ≠ 0) :
        2*k+1 ∈ S := by
      let M := Real.exp z
      have hM : 0 < M := Real.exp_pos z
      have hpM : total (M • p) = (M, 0) := by rw [total_smul M hM.le, hp]; simp
      have hqM : total (M • q) = (M, 0) := by rw [total_smul M hM.le, hq]; simp
      have hP : ((M, 0) : Four) ∈ futureCone := by simpa [futureCone] using hM
      obtain ⟨a, ha⟩ := pair_has_restAngle (M • p) (hpM ▸ hP)
      obtain ⟨b, hb⟩ := pair_has_restAngle (M • q) (hqM ▸ hP)
      rw [hpM] at ha
      rw [hqM] at hb
      let t := γ * M^2
      have ht : 0 < t := mul_pos hγ (pow_pos hM _)
      have htT : t ≤ T := calc
        t ≤ γ * R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hz.2.le _) hγ.le
        _ = T := by rw [hR2, mul_div_cancel₀ _ hγ.ne']
      have htEq : c.G * invariantMass ((M, 0) : Four)^2 / c.hbar = t := by
        rw [invariantMass_rest M hM.le]
        dsimp only [t, γ]
        ring
      have htIndex : c.G * invariantMass ((M, 0) : Four)^2 / c.hbar ∈
          Ioc (0 : ℝ) (min 1 (A.edge / 2)) := htEq ▸ ⟨ht, htT⟩
      have hK := hIndex k (M, 0) hP a b i j htIndex (by simpa only [← ha, ← hb] using hn)
      rw [htEq] at hK
      have ht1 : t ≤ 1 := htT.trans (min_le_left _ _)
      have hJ : 0 ≤ 1 + Real.log (2 / t) := add_nonneg zero_le_one
        (Real.log_nonneg ((le_div_iff₀ ht).mpr (by linarith)))
      have hJLe : 1 + Real.log (2 / t) ≤ 2 / t := by
        linarith [Real.log_le_sub_one_of_pos (div_pos two_pos ht)]
      have htLowerPos : 0 < γ * (δ / 2)^2 := mul_pos hγ (pow_pos (half_pos hδ.1) _)
      have htLower : γ * (δ / 2)^2 ≤ t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hδ.1).le hz.1.le _) hγ.le
      have hLogLe : 2 / t ≤ (8 / γ) / δ^2 := calc
        _ ≤ 2 / (γ * (δ / 2)^2) := div_le_div_of_nonneg_left (by norm_num) htLowerPos htLower
        _ = _ := by field_simp [hγ.ne', hδ.1.ne']; ring
      have hKBound : (k : ℝ) + 1 ≤ H / δ^4 := calc
        _ ≤ L * (1 + Real.log (2 / t))^2 := hK
        _ ≤ L * ((8 / γ) / δ^2)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ (hJLe.trans hLogLe) _) hL0
        _ = _ := by rw [div_pow, ← pow_mul, ← mul_div_assoc]
      have hKN : k + 1 ≤ N := by
        exact_mod_cast hKBound.trans (Nat.le_ceil (H / δ^4))
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    intro b
    by_cases hb : b ∈ S
    · rw [show F b = C from ite_eq_left hb]
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨hC, fun q hq hq0 => ?_⟩
      obtain ⟨g, hg, hgC, hgp⟩ := hRow.2 q hq hq0
      refine ⟨g, hg, hgC, ?_⟩
      filter_upwards [ae_occupationRestMeasure_total 0, hgp] with p hp hpRow
      exact ⟨hpRow.1, hpRow.2.1, fun i j =>
        latePairPrices_odd_jet A c d k hp hq i j hEe (hpRow.2.2 i j)⟩
    · rw [hOutside b hb]
      refine ⟨le_rfl, fun q hq hq0 => ?_⟩
      obtain ⟨_, _, _, hgp⟩ := hRow.2 q hq hq0
      refine ⟨0, integrable_zero _ _ _, by simp, ?_⟩
      filter_upwards [ae_occupationRestMeasure_total 0, hgp] with p hp hpRow
      refine ⟨le_rfl, hpRow.2.1, fun i j y hy => ?_⟩
      have hBelow : δ / 2 < Real.exp y := (half_lt_self hδ.1).trans_le hy.1
      have hAbove : Real.exp y < R := hy.2.trans_lt hER
      have hZero : lateRestCurve (m := 0) (l := 0) (block d A c b 2 2) p q i j =ᶠ[𝓝 y]
          fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt Real.continuous_exp.continuousAt hBelow,
          Real.continuous_exp.continuousAt.eventually_lt continuousAt_const hAbove] with z hz₁ hz₂
        have hKernel : block d A c b 2 2 (Real.exp z • p) (Real.exp z • q) i j = 0 := by
          cases b with
          | zero => rfl
          | succ n =>
            by_cases hn : n % 2 = 0
            · have hOdd : n + 1 = 2*(n/2)+1 := by omega
              change block d A c (n+1) 2 2 (Real.exp z • p) (Real.exp z • q) i j = 0
              rw [hOdd]
              by_contra hne
              exact hb (hOdd ▸ hSupported hp hq (n/2) i j z ⟨hz₁, hz₂⟩ hne)
            · simp only [Canonical.ActiveBands.block, hn, ↓reduceIte, otherLaw, Pi.zero_apply]
        simp only [lateRestCurve, hKernel, mul_zero]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hZero, ?_, ?_⟩
      · simpa only [hZero.eq_of_nhds, norm_zero, Pi.zero_apply] using (le_rfl : (0 : ℝ) ≤ 0)
      · simpa only [hZero.deriv_eq, deriv_const, norm_zero, Pi.zero_apply] using (le_rfl : (0 : ℝ) ≤ 0)

end QG.Scalar.Scattering

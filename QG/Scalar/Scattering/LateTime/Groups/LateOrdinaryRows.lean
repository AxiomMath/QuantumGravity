import QG.Scalar.Scattering.LowerClock.LowerGainOrdinary
import QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

/-! Balanced ordinary marginals for high-count tails and fixed-degree terms. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private ordinaryActiveArityFactor from QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows
open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree

/-- A price for both ordinary Cartesian marginals at a common lab-energy cutoff. -/
def LateOrdinaryPrice {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData)
    (a b : ℕ) (D Y : ℝ) : Prop :=
  ∃ Q : ℝ, 0 ≤ Q ∧ ordinaryActiveArityFactor a b * Q ≤ Y ∧
    ∀ (i : Spins (2+a)) (j : Spins (2+b)),
      let K := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
      ActiveWeightedMarginals p K i j (ordinaryMassBalance a b)
        (ENNReal.ofReal Q * occupationRestMeasure b univ)
        (ENNReal.ofReal Q * occupationRestMeasure a univ)

/-- The degree-dependent ceiling supplies a (d-3) price for all degrees at least five. -/
def LateOrdinaryRows {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData) : Prop :=
  ∀ a b : ℕ, let d := 2+a+(2+b)
    5 ≤ d → ∀ D : ℝ, 0 ≤ D → c.vertex * D ≤ 1 →
      LateOrdinaryPrice p A a b D (Real.exp (-(d : ℝ)^3) * (c.vertex * D)^(d-3))

private theorem lateOrdinary_supplier (a b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData)
      (D Q Y : ℝ), let d := 2+a+(2+b)
      c.vertex * D ≤ 1 → 0 ≤ Q → ordinaryActiveArityFactor a b * Q ≤ Y →
      (∀ z : ℝ, 0 < z → z < A.R d → z ≤ c.vertex * D →
        K * z^(d-2) * (1+Real.log (1/z))^((d-2)*d) ≤ Q) →
      LateOrdinaryPrice p A a b D Y := by
  obtain ⟨K, hK, hbound⟩ := exists_norm_ordinaryBlock_bound (2+a) (2+b) (by omega) (by omega)
  refine ⟨K, hK, ?_⟩
  intro c x p A D Q Y d hD hQ hY hmajor
  refine ⟨Q, hQ, hY, ?_⟩
  intro i j W
  refine activeWeightedMarginals_of_balanced_pointwise p a b W i j ?_ hQ ?_
  · have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
      unfold total nullVec
      exact measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite he (measurable_ordinaryBlock A c i j) measurable_const
  intro u v huv
  by_cases hE : (total u).1 ≤ D
  · by_cases hW : ordinaryWindow A c u v = 0
    · simpa [W, activeEnergyCut, hE, ordinaryBlock, hW] using hQ
    let m := invariantMass (total u)
    let z := c.vertex * m
    let ell := 1 + Real.log (1/z)
    have hm : 0 < m := ordinaryWindow_mass_pos A c (by omega) (by omega) u v hW
    have hz : 0 < z := mul_pos (vertex_pos c) hm
    have hzR : z < A.R d := ordinaryWindow_mass_scale_lt A c u v hW
    have hzD : z ≤ c.vertex * D := mul_le_mul_of_nonneg_left
      ((mass_le_lab_energy _ (ordinary_total_future_of_mass_pos u hm)).trans hE) (vertex_pos c).le
    have hlog : 0 ≤ Real.log (1/z) :=
      Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hzD.trans hD))
    have henv := hbound A c u v i j huv
    have hmax : max 1 (1 + Real.log (1 / (c.vertex * m))) = ell :=
      max_eq_right (le_add_of_nonneg_right hlog)
    simp only [W, activeEnergyCut, ite_eq_left hE]
    calc
      _ ≤ (K * c.vertex^(d-2) * m^2 * ell^((d-2)*d)) * m^(a+b) := by
        change ‖ordinaryBlock A c u v i j‖ ≤ K * c.vertex^(d-2) * m^2 *
          (max 1 (1 + Real.log (1 / (c.vertex * m))))^((d-2)*d) at henv
        rw [hmax] at henv
        exact mul_le_mul_of_nonneg_right henv (pow_nonneg hm.le _)
      _ = K * z^(d-2) * ell^((d-2)*d) := by
        rw [show z^(d-2) = c.vertex^(d-2)*m^(d-2) from mul_pow _ _ _,
          show m^(d-2) = m^2 * m^(a+b) by
            rw [← pow_add]; congr 1; dsimp [d]; omega]
        ring
      _ ≤ Q := hmajor z hz hzR hzD
  · simpa [W, activeEnergyCut, hE] using hQ

/-- A single positive antitone ceiling reserves the (d-3) price simultaneously at all degrees. -/
theorem late_ordinary_ceilings (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x), LateOrdinaryRows p A := by
  have hraw (a b : ℕ) := lateOrdinary_supplier a b
  choose K hK hbound using hraw
  let coeff (a b : ℕ) := max 1 (ordinaryActiveArityFactor a b) * K a b
  let C (d : ℕ) := ∑ a ∈ Finset.range (d+1), coeff a (d-4-a)
  let L (d : ℕ) := (d-2)*d
  have hcoeff (a b : ℕ) : 0 ≤ coeff a b :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hK a b)
  obtain ⟨R, hanti, hpos, hcapR, hsmall⟩ :=
    exists_ordinary_mass_ceilings C (fun d => min (cap d) 1) L
      (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hanti, hpos, fun d => (hcapR d).trans (min_le_left _ _), ?_⟩
  intro A hA c x p a b d hd D hD hU
  let G := max 1 (ordinaryActiveArityFactor a b)
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  let Q := Real.exp (-(d : ℝ)^3) / G * (c.vertex * D)^(d-3)
  have hQ : 0 ≤ Q := mul_nonneg (div_nonneg (Real.exp_nonneg _) hG.le)
    (pow_nonneg (mul_nonneg (vertex_pos c).le hD) _)
  refine hbound a b p A D Q _ hU hQ ?_ ?_
  · calc
      _ ≤ G * Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ
      _ = _ := by dsimp only [Q]; field_simp
  intro z hz hzA hzD
  have hzR : z < R d := hzA.trans_le (hA d)
  have hz₁ : z ≤ 1 := hzD.trans hU
  have hell : 0 ≤ 1 + Real.log (1/z) := by
    have hlog := Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hz₁))
    linarith
  have hC : coeff a b ≤ C d := by
    have ha : a ∈ Finset.range (d+1) := Finset.mem_range.mpr (by dsimp [d]; omega)
    have he : d-4-a = b := by dsimp [d]; omega
    simpa only [he] using Finset.single_le_sum (f := fun a => coeff a (d-4-a))
      (fun k _ => hcoeff k _) ha
  have hsmall' : coeff a b * z^(1/4 : ℝ) * (1+Real.log (1/z))^L d ≤
      Real.exp (-(d : ℝ)^3) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hz.le _)) (pow_nonneg hell _)).trans
      (hsmall d z hz hzR)
  have hKsmall : K a b * z^(1/4 : ℝ) * (1+Real.log (1/z))^L d ≤
      Real.exp (-(d : ℝ)^3) / G := by
    apply (le_div_iff₀ hG).mpr
    dsimp only [coeff, G] at *
    convert hsmall' using 1
    ring
  have hpow : z^(d-2) ≤ z^(1/4 : ℝ) * z^(d-3) := by
    have he : (1/4 : ℝ) + ((d-3 : ℕ) : ℝ) ≤ ((d-2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ d), Nat.cast_sub (by omega : 2 ≤ d)]
      push_cast
      linarith
    calc
      _ = z^((d-2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ z^((1/4 : ℝ) + ((d-3 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hz hz₁ he
      _ = _ := by rw [Real.rpow_add hz, Real.rpow_natCast]
  change K a b * z^(d-2) * (1+Real.log (1/z))^L d ≤ Q
  calc
    _ ≤ K a b * (z^(1/4 : ℝ) * z^(d-3)) * (1+Real.log (1/z))^L d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hK a b)) (pow_nonneg hell _)
    _ = (K a b * z^(1/4 : ℝ) * (1+Real.log (1/z))^L d) * z^(d-3) := by ring
    _ ≤ Q := mul_le_mul hKsmall (pow_le_pow_left₀ hz.le hzD _) (pow_nonneg hz.le _)
      (div_nonneg (Real.exp_nonneg _) hG.le)

set_option maxHeartbeats 440000 in
/-- At fixed degree the balanced marginal price retains every power of (d-2),
with the logarithm exponent from the pointwise tree estimate. -/
theorem late_ordinary_degree (a b : ℕ) (hd : 5 ≤ 2+a+(2+b)) :
    let d := 2+a+(2+b)
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} (p : Packets x)
      (A : CollisionData) (D : ℝ), 0 < D → c.vertex*D ≤ 1 →
      LateOrdinaryPrice p A a b D
        (C * (c.vertex*D)^(d-2) * (1+|Real.log (c.vertex*D)|)^((d-2)*d)) := by
  intro d
  obtain ⟨K,hK,hbuild⟩ := lateOrdinary_supplier a b
  let G := max 1 (ordinaryActiveArityFactor a b)
  let α : ℝ := ((d-2 : ℕ) : ℝ)
  let β := (d-2)*d
  let L : ℝ := Real.exp α * β.factorial / α^β
  let C := G * (K*L)
  have hd' : 0 < d-2 := by change 5 ≤ d at hd; omega
  have hα : 0 < α := Nat.cast_pos.mpr hd'
  have hL : 0 ≤ L :=
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hα.le _)
  have hG : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, mul_nonneg hG (mul_nonneg hK hL), ?_⟩
  intro c x p A D hD hU
  let U := c.vertex * D
  have hU₀ : 0 < U := mul_pos (vertex_pos c) hD
  let Q := K * L * U^(d-2) * (1 + |Real.log U|)^β
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (mul_nonneg hK hL) (pow_nonneg hU₀.le _))
    (pow_nonneg (by positivity) _)
  refine hbuild p A D Q _ hU hQ ?_ ?_
  · calc
      _ ≤ G * Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ
      _ = _ := by dsimp only [C,Q,U,β]; ring
  intro z hz _ hzD
  change K * z^(d-2) * (1+Real.log (1/z))^β ≤ Q
  have hm := rpow_log_mass_le hα hz hzD hU β
  dsimp only [α] at hm
  rw [Real.rpow_natCast, Real.rpow_natCast] at hm
  calc
    _ = K * (z^(d-2) * (1+Real.log (1/z))^β) := by ring
    _ ≤ K * (L * U^(d-2) * (1+|Real.log U|)^β) := mul_le_mul_of_nonneg_left hm hK
    _ = Q := by dsimp only [Q]; ring

end QG.Scalar.Scattering

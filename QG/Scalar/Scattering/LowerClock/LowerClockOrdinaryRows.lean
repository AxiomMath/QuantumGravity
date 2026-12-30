import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMassBudget

/-! Compensated width-one marginal bounds for the ordinary active blocks. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def ordinaryActiveArityFactor (a b : ℕ) : ℝ :=
  ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
    (Real.sqrt ((occupationRestMeasure a univ).toReal) *
      Real.sqrt ((occupationRestMeasure b univ).toReal))

/-- The lab-energy constraint is put on a common conserving total. The
marginals use the raw ordinary kernel and allow a transformed column. -/
def LowerOrdinaryRows {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData) : Prop :=
  ∀ a b : ℕ, let d := 2+a+(2+b)
  5 ≤ d → ∀ D : ℝ, 0 ≤ D →
    ∃ Q : ℝ, 0 ≤ Q ∧
      ordinaryActiveArityFactor a b * Q ≤ Real.exp (-(d : ℝ)^3) * (c.vertex * D) ∧
      ∀ (i : Spins (2+a)) (j : Spins (2+b)),
        let K := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
        ActiveWeightedMarginals p K i j (ordinaryMassBalance a b)
          (ENNReal.ofReal Q * occupationRestMeasure b univ)
          (ENNReal.ofReal Q * occupationRestMeasure a univ)

/-- One ordinary ceiling per degree supplies the lower-clock raw
marginals at every lab cutoff and every conserving packet law. -/
theorem exists_lowerOrdinaryRows_ceiling (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x), LowerOrdinaryRows p A := by
  have hraw (a b : ℕ) := exists_norm_ordinaryBlock_bound (2+a) (2+b) (by omega) (by omega)
  choose K hK hbound using hraw
  let coeff (a b : ℕ) := max 1 (ordinaryActiveArityFactor a b) * K a b
  let C (d : ℕ) := ∑ a ∈ Finset.range (d+1), coeff a (d-4-a)
  let L (d : ℕ) := (d-2)*d
  have hcoeff (a b) : 0 ≤ coeff a b :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hK a b)
  obtain ⟨R, hanti, hpos, hcapR, hsmall⟩ :=
    exists_ordinary_mass_ceilings C (fun d => min (cap d) 1) L
      (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hanti, hpos, fun d => (hcapR d).trans (min_le_left _ _), ?_⟩
  intro A hA c x p a b d hd D hD
  let G := max 1 (ordinaryActiveArityFactor a b)
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  let Q := Real.exp (-(d : ℝ)^3) / G * (c.vertex * D)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity [vertex_pos c]
  refine ⟨Q, hQ, ?_, ?_⟩
  · calc
      _ ≤ G * Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ
      _ = _ := by dsimp only [Q]; field_simp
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
    have hzR : z < R d := (ordinaryWindow_mass_scale_lt A c u v hW).trans_le (hA d)
    have hz₁ : z ≤ 1 := hzR.le.trans ((hcapR d).trans (min_le_right _ _))
    have hzD : z ≤ c.vertex * D := mul_le_mul_of_nonneg_left
      ((mass_le_lab_energy _ (ordinary_total_future_of_mass_pos u hm)).trans hE) (vertex_pos c).le
    have hlog : 0 ≤ Real.log (1/z) := Real.log_nonneg ((le_div_iff₀ hz).2 (by simpa using hz₁))
    have hell : 0 ≤ ell := by dsimp [ell]; linarith
    have hC : coeff a b ≤ C d := by
      have ha : a ∈ Finset.range (d+1) := Finset.mem_range.mpr (by dsimp [d]; omega)
      have he : d-4-a = b := by dsimp [d]; omega
      simpa only [he] using Finset.single_le_sum (f := fun a => coeff a (d-4-a))
        (fun k _ => hcoeff k _) ha
    have hsmall' : coeff a b * z^(1/4 : ℝ) * ell ^ L d ≤ Real.exp (-(d : ℝ)^3) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hz.le _)) (pow_nonneg hell _)).trans
        (hsmall d z hz hzR)
    have hKsmall : K a b * z^(1/4 : ℝ) * ell ^ L d ≤ Real.exp (-(d : ℝ)^3) / G := by
      apply (le_div_iff₀ hG).2
      dsimp only [coeff, G] at *
      convert hsmall' using 1; ring
    have hpow : z^(d-2) ≤ z^(1/4 : ℝ) * z := by
      have hd' : 5 ≤ ((d-2 : ℕ) : ℝ) + 2 := by exact_mod_cast (show 5 ≤ d-2+2 by omega)
      calc
        _ = z^((d-2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ z^((1/4 : ℝ)+1) := Real.rpow_le_rpow_of_exponent_ge hz hz₁ (by linarith)
        _ = _ := by rw [Real.rpow_add hz, Real.rpow_one]
    have henv := hbound a b A c u v i j huv
    have hmax : max 1 (1 + Real.log (1 / (c.vertex * m))) = ell := by
      exact max_eq_right (by dsimp [ell, z] at *; linarith)
    simp only [W, activeEnergyCut, ite_eq_left hE]
    calc
      _ ≤ (K a b * c.vertex^(d-2) * m^2 * ell^L d) * m^(a+b) := by
        change ‖ordinaryBlock A c u v i j‖ ≤ K a b * c.vertex^(d-2) * m^2 *
          (max 1 (1 + Real.log (1 / (c.vertex * m))))^L d at henv
        rw [hmax] at henv
        exact mul_le_mul_of_nonneg_right henv (pow_nonneg hm.le _)
      _ = K a b * z^(d-2) * ell^L d := by
        rw [show z^(d-2) = c.vertex^(d-2)*m^(d-2) from mul_pow _ _ _,
          show m^(d-2) = m^2 * m^(a+b) by
            rw [← pow_add]; congr 1; dsimp [d]; omega]
        ring
      _ ≤ (K a b * z^(1/4 : ℝ) * ell^L d) * z := by
        calc
          _ ≤ K a b * (z^(1/4 : ℝ) * z) * ell^L d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hK a b)) (pow_nonneg hell _)
          _ = _ := by ring
      _ ≤ Q := mul_le_mul hKsmall hzD
        (by positivity [hK a b, hz.le]) (div_nonneg (Real.exp_nonneg _) hG.le)
  · simpa [W, activeEnergyCut, hE] using hQ

end QG.Scalar.Scattering

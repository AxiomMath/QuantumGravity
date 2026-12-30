import QG.Scalar.Scattering.Clustering.FastShiftTaylor

/-! Fourth-order cancellation for the free-conjugated hard shift on soft inputs. -/

noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

private theorem softShift_orbit_derivative {c : Constants} (x : Realized c)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ) (u : x.H.E) (r : ℝ) :
    HasDerivAt
      (fun q => delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run q)) t u)
      (delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run r)) t
        (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u)) r := by
  let F := hardShiftGatedFlow (x := x) hB hb
  let J := hardShiftGatedSkew (x := x) hB hb
  have h₀ : HasDerivAt (fun q => F.run q (x.F.free t u)) (J (x.F.free t u)) 0 := by
    simpa only [F, J, hardShiftGatedFlow_apply] using
      skewExponential_deriv_zero J (x.F.free t u)
  have h := ((x.F.free (-t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
    (rareReturn_flow_derivative_at F h₀ r)
  change HasDerivAt (fun q => x.F.free (-t) (F.run q (x.F.free t u)))
    (x.F.free (-t) (F.run r (J (x.F.free t u)))) r at h
  change HasDerivAt (fun q => x.F.free (-t) (F.run q (x.F.free t u)))
    (x.F.free (-t) (F.run r (x.F.free t (x.F.free (-t) (J (x.F.free t u)))))) r
  rw [delay_free_cancel]
  exact h

/-- The first four powers retain their doubled energy ceilings and cost a soft factor per power. -/
private theorem softShift_power_bound {c : Constants} (x : Realized c) {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass / 2) :
    ∃ A ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → 32 * b^5 ≤ c.mass →
      ∀ {u : x.H.E}, boundedEnergy x (b^5) u → ∀ (t : ℝ) (n : ℕ), n ≤ 4 →
        let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
        boundedEnergy x (2^n * b^5) ((J t ^ n) u) ∧
          ‖(J t ^ n) u‖ ≤ (A * b^4)^n * ‖u‖ := by
  obtain ⟨K, hK, hTaylor⟩ := fastShift_taylor x hB hb (ρ := 1 / 5)
    (by norm_num) (by norm_num)
  refine ⟨8 * K, by positivity, ?_⟩
  intro b hPos hMass u hu t n
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hb) t
  change n ≤ 4 →
    boundedEnergy x (2^n * b^5) ((J ^ n) u) ∧
      ‖(J ^ n) u‖ ≤ (8 * K * b^4)^n * ‖u‖
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    intro hn
    obtain ⟨hEnergy, hNorm⟩ := ih (by omega)
    have hTwo : (2 : ℝ)^n ≤ 8 := by
      calc
        (2 : ℝ)^n ≤ (2 : ℝ)^3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 8 := by norm_num
    have hCeiling : 4 * ((2 : ℝ)^n * b^5) ≤ c.mass := by
      refine le_trans ?_ hMass
      calc
        _ ≤ 4 * (8 * b^5) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTwo (by positivity)) (by norm_num)
        _ = 32 * b^5 := by ring
    obtain ⟨hSupport, hStep, _⟩ := hTaylor (by positivity) hCeiling hEnergy t
    change boundedEnergy x (2 * (2^n * b^5)) (J ((J ^ n) u)) at hSupport
    change ‖J ((J ^ n) u)‖ ≤ K * (2^n * b^5)^(1 - 1 / 5 : ℝ) * ‖(J ^ n) u‖ at hStep
    have hScale : ((2 : ℝ)^n * b^5)^(1 - 1 / 5 : ℝ) ≤ 8 * b^4 := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)^n) (by positivity : 0 ≤ b^5)]
      have hExp : (b^5)^(1 - 1 / 5 : ℝ) = b^4 := by
        rw [← Real.rpow_natCast b 5, ← Real.rpow_mul hPos.le, ← Real.rpow_natCast b 4]
        congr 1
        norm_num
      rw [hExp]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (by norm_num)).trans hTwo
    rw [pow_succ' J, mul_apply_eq_comp]
    constructor
    · convert hSupport using 1
      rw [pow_succ']
      ring
    · calc
        _ ≤ K * (2^n * b^5)^(1 - 1 / 5 : ℝ) * ‖(J ^ n) u‖ := hStep
        _ ≤ (K * (8 * b^4)) * ((8 * K * b^4)^n * ‖u‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hScale hK.le) hNorm
            (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ']; ring

/-- Vanishing initial pairings through total degree three give the fourth-order soft miss. -/
theorem softShift_miss {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass / 2) :
    ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → 32 * b^5 ≤ c.mass →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
        ∀ t s : ℝ,
          let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
          let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1))
          (∀ i j : ℕ, i + j ≤ 3 → ⟪(J s ^ j) v, (J t ^ i) u⟫_ℂ = 0) →
          ‖⟪W s v, W t u⟫_ℂ‖ ≤ C * b^16 * ‖u‖ * ‖v‖ := by
  obtain ⟨A, hA, hBound⟩ := softShift_power_bound x hB hb
  refine ⟨2^4 * A^4, by positivity, ?_⟩
  intro b hPos hMass u v hu hv t s J W hZero
  let orbit (r a : ℝ) := delayFreeConjugate x
    (unitaryOp ((hardShiftGatedFlow hB hb).run r)) a
  let f (i j : ℕ) (r : ℝ) : ℂ :=
    ⟪orbit r s ((J s ^ j) v), orbit r t ((J t ^ i) u)⟫_ℂ
  have horbit₀ (a : ℝ) (z : x.H.E) : orbit 0 a z = z := by
    change x.F.free (-a) ((hardShiftGatedFlow hB hb).run 0 (x.F.free a z)) = z
    rw [(hardShiftGatedFlow hB hb).zero]
    simpa only [neg_neg] using delay_free_cancel x (-a) z
  have horbitNorm (r a : ℝ) (z : x.H.E) : ‖orbit r a z‖ = ‖z‖ := by
    change ‖x.F.free (-a) ((hardShiftGatedFlow hB hb).run r (x.F.free a z))‖ = ‖z‖
    rw [free_norm, ((hardShiftGatedFlow hB hb).run r).norm_map, free_norm]
  have hDerivative (i j : ℕ) (r : ℝ) :
      HasDerivAt (f i j) (f (i + 1) j r + f i (j + 1) r) r := by
    have hLeft := softShift_orbit_derivative x hB hb s ((J s ^ j) v) r
    have hRight := softShift_orbit_derivative x hB hb t ((J t ^ i) u) r
    simpa only [f, orbit, J, pow_succ', mul_apply_eq_comp] using HasDerivAt.inner ℂ hLeft hRight
  have hVanish (i j : ℕ) (hij : i + j ≤ 3) : f i j 0 = 0 := by
    simpa only [f, horbit₀] using hZero i j hij
  let M := A^4 * b^16 * ‖u‖ * ‖v‖
  -- Descend from total degree four, integrating once for each vanishing initial value.
  have hDescend (k : ℕ) : ∀ i j : ℕ, i + j + k = 4 →
      ∀ r ∈ Icc (0 : ℝ) 1, ‖f i j r‖ ≤ 2^k * M := by
    induction k with
    | zero =>
      intro i j hij r _
      have hi := (hBound hPos hMass hu t i (by omega)).2
      have hj := (hBound hPos hMass hv s j (by omega)).2
      calc
        _ ≤ ‖(J s ^ j) v‖ * ‖(J t ^ i) u‖ := by
          simpa only [f, horbitNorm] using norm_inner_le_norm
            (𝕜 := ℂ) (orbit r s ((J s ^ j) v)) (orbit r t ((J t ^ i) u))
        _ ≤ ((A * b^4)^j * ‖v‖) * ((A * b^4)^i * ‖u‖) :=
          mul_le_mul hj hi (norm_nonneg _) (by positivity)
        _ = (A * b^4)^(i + j) * ‖u‖ * ‖v‖ := by rw [pow_add]; ring
        _ = _ := by rw [show i + j = 4 by omega, pow_zero]; dsimp only [M]; ring
    | succ k ih =>
      intro i j hij r hr
      have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f i j) (f' := fun q => f (i + 1) j q + f i (j + 1) q)
        (C := 2^(k + 1) * M)
        (fun q _ => (hDerivative i j q).hasDerivWithinAt)
        (fun q hq => calc
          _ ≤ ‖f (i + 1) j q‖ + ‖f i (j + 1) q‖ := norm_add_le _ _
          _ ≤ 2^k * M + 2^k * M := add_le_add
            (ih (i + 1) j (by omega) q hq) (ih i (j + 1) (by omega) q hq)
          _ = _ := by rw [pow_succ]; ring)
        (by norm_num : (0 : ℝ) ∈ Icc 0 1) hr
      rw [hVanish i j (by omega), sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr.1]
        at hMean
      exact hMean.trans (mul_le_of_le_one_right (by dsimp only [M]; positivity) hr.2)
  have hFinal := hDescend 4 0 0 (by decide) 1 (by norm_num)
  simpa only [f, orbit, W, pow_zero, one_apply_eq_self] using
    hFinal.trans_eq (by dsimp only [M]; ring)

end QG.Scalar.Scattering

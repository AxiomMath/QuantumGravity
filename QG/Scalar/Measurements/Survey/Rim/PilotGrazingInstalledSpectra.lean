import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralBand

/-! A common rapid error and the enlargement to the registered bands. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem pilotGrazingWidth_sqrt (N : ℕ) (hN : 0 < N) :
    ((N:ℝ)^(-(1/4):ℝ))^2 = (Real.sqrt N)⁻¹ := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Real.rpow_mul_natCast hn.le, show (-(1/4):ℝ)*(2:ℕ) = -(1/2) by norm_num,
    Real.rpow_neg hn.le, Real.sqrt_eq_rpow]

/-- Choose error orders high enough to absorb the square root of the
dimension, then select one positive rapid error before both endpoint tests. -/
theorem pilotGrazingInstalled_rapidRates
    {δ κ₀ rankConst : ℝ} (hδ : 0 < δ) (hκ : 0 < κ₀) (hR : 0 ≤ rankConst)
    (F A : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) (hA : ∀ m, 0 ≤ A m) :
    ∃ err : ℕ → ℝ, (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
      ∀ᶠ N : ℕ in atTop,
        let ε := (N:ℝ)^(-(1/4):ℝ)
        let d := δ*ε^4
        let K := κ₀*(ε^9)⁻¹
        ∃ f a : ℕ, F f/(K*d^2)^f ≤ err N ∧
          ∀ n : ℕ, 0 < n → (n:ℝ) ≤ rankConst*(N:ℝ)^(3/4:ℝ) →
            A a*ε^(2*a+2)*Real.sqrt n ≤ err N := by
  let good (N : ℕ) (error : ℝ) : Prop :=
    let ε := (N:ℝ)^(-(1/4):ℝ)
    let d := δ*ε^4
    let K := κ₀*(ε^9)⁻¹
    ∃ f a : ℕ, F f/(K*d^2)^f ≤ error ∧
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ rankConst*(N:ℝ)^(3/4:ℝ) →
        A a*ε^(2*a+2)*Real.sqrt n ≤ error
  refine pilotRim_choose_rapid_bound good ?_ ?_
  · rintro N e e' ⟨f,a,hf,ha⟩ he
    exact ⟨f,a,hf.trans he,fun n hn hRank => (ha n hn hRank).trans he⟩
  · intro m
    let f := 4*m
    let a := 2*m+1
    let X := κ₀*δ^2
    let cf := F f/(X^4)^m
    let ca := A a*rankConst
    have hcf : 0 ≤ cf := div_nonneg (hF _) (by dsimp only [X]; positivity)
    have hca : 0 ≤ ca := mul_nonneg (hA _) hR
    refine ⟨max cf ca,hcf.trans (le_max_left _ _),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
    have hn₁ : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
    let ε := (N:ℝ)^(-(1/4):ℝ)
    have hε : 0 < ε := Real.rpow_pos_of_pos hn _
    have eWidth : ε^4 = (N:ℝ)⁻¹ := by
      dsimp only [ε]
      rw [← Real.rpow_mul_natCast hn.le, show (-(1/4):ℝ)*(4:ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
    have eScale : (κ₀*(ε^9)⁻¹)*(δ*ε^4)^2 = X/ε := by
      dsimp only [X]
      field_simp
    have eRate : ((κ₀*(ε^9)⁻¹)*(δ*ε^4)^2)^f = (X^4)^m*(N:ℝ)^m := by
      rw [eScale,show f = 4*m from rfl,pow_mul,div_pow,eWidth,div_inv_eq_mul,mul_pow]
    refine ⟨f,a,?_,fun n hnpos hRank => ?_⟩
    · rw [eRate,← div_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hRank' : Real.sqrt n ≤ rankConst*(N:ℝ) := by
        have hnpos' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hnpos
        calc
          _ ≤ (n:ℝ) := by
            apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).mp
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
            nlinarith [mul_nonneg (sub_nonneg.mpr hnpos') (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
          _ ≤ _ := hRank
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hR
            simpa only [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le hn₁ (show (3/4:ℝ) ≤ 1 by norm_num))
      change A a*ε^(2*a+2)*Real.sqrt n ≤ _
      have eA : ε^(2*a+2) = ((N:ℝ)^(m+1))⁻¹ := by
        rw [show 2*a+2 = 4*(m+1) by dsimp [a]; omega,pow_mul,eWidth,inv_pow]
      rw [eA]
      calc
        _ ≤ (A a*((N:ℝ)^(m+1))⁻¹)*(rankConst*(N:ℝ)) :=
          mul_le_mul_of_nonneg_left hRank' (mul_nonneg (hA a) (by positivity))
        _ = ca/(N:ℝ)^m := by
          dsimp [ca]
          rw [pow_succ]
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The registered angular band contains the rounded raw angular test
when the fixed lower and upper degree ratios pay one unit of rounding. -/
theorem pilotGrazing_registeredOddBand_subset
    {N : ℕ} {C d D separation M μ U : ℝ} {K : Fin 6 → ℝ}
    (B : PilotChosenBands N C d D separation K M) (i : Fin 6) (hi : 2 ≤ i.val)
    (hN : 0 < N) (hμ : 0 < μ) (hU : 0 ≤ U) (hμU : μ/2 ≤ 2*U)
    (hLarge : 2 ≤ (K i/Real.sqrt N)*μ/2)
    (hLower : 1 ≤ (μ/2-d)*(K i/Real.sqrt N)) (hUpper : 1 ≤ (D-2*U)*(K i/Real.sqrt N)) :
    (grazingOddAnnulus (K i/Real.sqrt N) μ U).band ⊆ (B.bands i).band := by
  intro j hj
  let Q := K i/Real.sqrt N
  have hK := B.carrierPositive i
  have hroot : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hQ : 0 < Q := div_pos hK hroot
  have hScale : pilotChosenScale N i (K i) = Q := ite_eq_right (not_lt_of_ge hi)
  obtain ⟨hLow,hHigh⟩ := Finset.mem_Icc.mp hj
  have hloFloor : (⌊Q*μ/2⌋₊ : ℝ) ≤ j := by
    exact_mod_cast (le_max_right 2 ⌊Q*μ/2⌋₊).trans hLow
  have hloL : d*Q ≤ j := by
    linarith [Nat.lt_floor_add_one (Q*μ/2),hloFloor,hLower]
  have hTop : (⌈2*Q*U⌉₊ : ℝ) ≤ D*Q := by
    have hn : 0 ≤ 2*Q*U := by positivity
    linarith [Nat.ceil_lt_add_one hn,hUpper]
  have hBase : Q*μ/2 ≤ D*Q := by
    linarith [mul_le_mul_of_nonneg_right hμU hQ.le,hUpper]
  have hTwo : (2:ℝ) ≤ D*Q := hLarge.trans hBase
  have hFloor : (⌊Q*μ/2⌋₊ : ℝ) ≤ D*Q :=
    (Nat.floor_le (by positivity)).trans hBase
  have hhiL : (j:ℝ) ≤ D*Q := by
    apply (Nat.cast_le.mpr hHigh).trans
    change (↑(max (max 2 ⌊Q*μ/2⌋₊) ⌈2*Q*U⌉₊) : ℝ) ≤ D*Q
    push_cast
    exact max_le (max_le hTwo hFloor) hTop
  exact B.bandContains i j (hScale.symm ▸ hloL) (hScale.symm ▸ hhiL)

end QG.Scalar.Measurements.Stations

import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGeometric

/-! Uniform tails and vanishing errors on a finite physical dyadic schedule. -/

noncomputable section

open Filter Set
open scoped BigOperators Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open Fields
open private calibrationGeometricWeight_summable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationDyadicSum
open private geometric_price_grid geometric_price_shift from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGeometric

set_option autoImplicit false

/-- The scale window can be chosen uniformly before the starting scale and the finite schedule. -/
theorem orbit_geometric_price_uniform_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {L : ℝ}, 0 < L → ∀ D : Finset ℕ,
      (∑ d ∈ D.filter (fun d => L / (2 : ℝ)^d ∉ Icc R⁻¹ R),
        orbitGeometricPrice (L / (2 : ℝ)^d)) < ε := by
  obtain ⟨F, hTail⟩ := summable_iff_vanishing_norm.mp calibrationGeometricWeight_summable
    (ε/2) (half_pos hε)
  let cap (e : ℤ) := 2 * (2 : ℝ)^e + ((2 : ℝ)^e)⁻¹
  let R := 1 + ∑ e ∈ F, cap e
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => by dsimp [cap]; positivity)
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hWindow (e : ℤ) (he : e ∈ F) : R⁻¹ ≤ (2 : ℝ)^e ∧ 2 * (2 : ℝ)^e ≤ R := by
    have hCap : cap e ≤ R := (Finset.single_le_sum (f := cap)
      (fun e _ => by dsimp [cap]; positivity) he).trans (le_add_of_nonneg_left zero_le_one)
    have hePos : 0 < (2 : ℝ)^e := by positivity
    have heInv : ((2 : ℝ)^e)⁻¹ ≤ R :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * (2 : ℝ)^e)).trans hCap
    refine ⟨?_, (le_add_of_nonneg_right (inv_nonneg.mpr hePos.le)).trans hCap⟩
    simpa only [inv_inv] using (inv_le_inv₀ hRPos (inv_pos.mpr hePos)).mpr heInv
  refine ⟨R, hR, ?_⟩
  intro L hL D
  let k := Int.log 2 L
  let P := L / (2 : ℝ)^k
  let shift (d : ℕ) : ℤ := k - (d : ℤ)
  let U := D.filter (fun d => L / (2 : ℝ)^d ∉ Icc R⁻¹ R)
  have hK : 0 < (2 : ℝ)^k := by positivity
  have hP₀ : 1 ≤ P := by
    apply (le_div_iff₀ hK).mpr
    simpa only [one_mul, k, Nat.cast_ofNat] using Int.zpow_log_le_self (b := 2) (by decide) hL
  have hP₁ : P ≤ 2 := by
    apply (div_le_iff₀ hK).mpr
    rw [mul_comm (2 : ℝ), ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [k, Nat.cast_ofNat] using (Int.lt_zpow_succ_log_self (b := 2) (by decide) L).le
  have hGrid (d : ℕ) : L / (2 : ℝ)^d = P * (2 : ℝ)^shift d := by
    change L / (2 : ℝ)^d = (L / (2 : ℝ)^k) * (2 : ℝ)^(k - (d : ℤ))
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    field_simp
  have hInj : Function.Injective shift := by
    intro a b hab
    dsimp only [shift] at hab
    omega
  have hDisj : Disjoint (U.image shift) F := Finset.disjoint_left.mpr fun e he hF => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hOut := (Finset.mem_filter.mp hd).2
    rw [hGrid d] at hOut
    have he₀ : 0 ≤ (2 : ℝ)^shift d := by positivity
    have hIn := hWindow (shift d) hF
    exact hOut ⟨hIn.1.trans (le_mul_of_one_le_left he₀ hP₀),
      (mul_le_mul_of_nonneg_right hP₁ he₀).trans hIn.2⟩
  have hSmall := hTail (U.image shift) hDisj
  have hNonneg : 0 ≤ ∑ e ∈ U.image shift, responseCalibrationGeometricWeight e :=
    Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hNonneg] at hSmall
  calc
    _ ≤ ∑ d ∈ U, 2 * responseCalibrationGeometricWeight (shift d) := by
      apply Finset.sum_le_sum
      intro d _
      rw [hGrid, ← geometric_price_grid]
      exact geometric_price_shift hP₀ hP₁
    _ = 2 * ∑ e ∈ U.image shift, responseCalibrationGeometricWeight e := by
      rw [Finset.sum_image hInj.injOn, Finset.mul_sum]
    _ < ε := by linarith only [hSmall]

private theorem orbit_geometric_price_window_lower {R B : ℝ} (hR : 1 ≤ R)
    (hB : B ∈ Icc R⁻¹ R) : (Real.sqrt R)⁻¹ ≤ orbitGeometricPrice B := by
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hBPos : 0 < B := (inv_pos.mpr hRPos).trans_le hB.1
  unfold orbitGeometricPrice
  refine le_min ?_ ((inv_le_inv₀ (Real.sqrt_pos.mpr hRPos) (Real.sqrt_pos.mpr hBPos)).mpr
    (Real.sqrt_le_sqrt hB.2))
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt hB.1

/-- Errors dominated by the geometric price and uniformly small on each fixed scale window sum to zero. -/
theorem orbit_dyadic_error_tendsto (D : ℕ → Finset ℕ) (L : ℕ → ℝ) (e : ℕ → ℕ → ℝ)
    (hL : ∀ n, 0 < L n) {C : ℝ}
    (hDom : ∀ᶠ n in atTop, ∀ d ∈ D n, |e n d| ≤ C * orbitGeometricPrice (L n / (2 : ℝ)^d))
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ d ∈ D n, L n / (2 : ℝ)^d ∈ Icc R⁻¹ R → |e n d| ≤ ε) :
    Tendsto (fun n => ∑ d ∈ D n, |e n d|) atTop (𝓝 0) := by
  obtain ⟨K, hK, hSum⟩ := orbit_geometric_price_nat_sum
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  let η := ε / (4 * (1+M))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hR, hTail⟩ := orbit_geometric_price_uniform_tail η hη
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hRoot : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  let δ := ε / (4 * (1+K) * Real.sqrt R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hDom, hLocal R hR δ hδ] with n hnDom hnLocal
  let inWindow (d : ℕ) : Prop := L n / (2 : ℝ)^d ∈ Icc R⁻¹ R
  let U := (D n).filter inWindow
  let V := (D n).filter (fun d => ¬ inWindow d)
  have hIn (d : ℕ) (hd : d ∈ U) :
      |e n d| ≤ δ * Real.sqrt R * orbitGeometricPrice (L n / (2 : ℝ)^d) := by
    obtain ⟨hdD, hdR⟩ := Finset.mem_filter.mp hd
    have hLower := orbit_geometric_price_window_lower hR hdR
    calc
      _ ≤ δ := hnLocal d hdD hdR
      _ = (δ * Real.sqrt R) * (Real.sqrt R)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hRoot.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower (mul_nonneg hδ.le hRoot.le)
  have hHead : (∑ d ∈ U, |e n d|) ≤ ε / 4 := by
    calc
      _ ≤ ∑ d ∈ U, δ * Real.sqrt R * orbitGeometricPrice (L n / (2 : ℝ)^d) :=
        Finset.sum_le_sum hIn
      _ = (δ * Real.sqrt R) * ∑ d ∈ U, orbitGeometricPrice (L n / (2 : ℝ)^d) := by rw [Finset.mul_sum]
      _ ≤ (δ * Real.sqrt R) * K :=
        mul_le_mul_of_nonneg_left (hSum (hL n) U) (mul_nonneg hδ.le hRoot.le)
      _ ≤ (δ * Real.sqrt R) * (1+K) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ.le hRoot.le)
      _ = _ := by
        dsimp only [δ]
        field_simp
  have hRest : (∑ d ∈ V, |e n d|) ≤ ε / 4 := by
    calc
      _ ≤ ∑ d ∈ V, M * orbitGeometricPrice (L n / (2 : ℝ)^d) := Finset.sum_le_sum fun d hd =>
        (hnDom d (Finset.mem_filter.mp hd).1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (orbit_geometric_price_nonneg _))
      _ = M * ∑ d ∈ V, orbitGeometricPrice (L n / (2 : ℝ)^d) := by rw [Finset.mul_sum]
      _ ≤ M * η := mul_le_mul_of_nonneg_left (hTail (hL n) (D n)).le hM
      _ ≤ (1+M) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := by
        dsimp only [η]
        field_simp
  change dist (∑ d ∈ D n, |e n d|) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  rw [← Finset.sum_filter_add_sum_filter_not (D n) inWindow (fun d => |e n d|)]
  change (∑ d ∈ U, |e n d|) + (∑ d ∈ V, |e n d|) < ε
  linarith only [hHead, hRest, hε]

end QG.Scalar.Dynamics.Einstein

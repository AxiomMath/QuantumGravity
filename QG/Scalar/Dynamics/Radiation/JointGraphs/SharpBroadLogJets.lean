import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Derivative and support bounds for the tangent profile factors. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open Fields
open private logTransition logTransition_smooth logTransition_left logTransition_right
  logArgument logArgument_smooth logArgument_jet logFactor_eventually_comp plateau_jets
  affineTransition affineTransition_smooth affineTransition_left affineTransition_right affineFactor_eq
  from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The logarithmic derivatives are controlled after multiplication by the
corresponding occupation power, and the affine jets use their exact scale. -/
theorem broad_tangent_jets {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ K ≥ (1:ℝ), ∀ j ≥ (2:ℝ), ∀ q ≥ (0:ℝ), ∀ z : ℝ,
      let χ := newtonColourLogFactor δ a j
      let ψ := newtonColourAffineFactor δ j
      |deriv χ q| * q ≤ K ∧ |iteratedDeriv 2 χ q| * q^2 ≤ K ∧
      |deriv ψ z| ≤ K*j^(1/64:ℝ) ∧ |iteratedDeriv 2 ψ z| ≤ K*(j^(1/64:ℝ))^2 ∧
      (χ q ≠ 0 ∨ deriv χ q ≠ 0 → Real.sqrt q ≤ K*(j^(1/8:ℝ))⁻¹) := by
  obtain ⟨C,hC,hLog⟩ := plateau_jets 2 logTransition_smooth
    (show (-1/2 : ℝ) ≤ -1/4 by norm_num) (fun {_} => logTransition_left)
    (fun {_} => logTransition_right)
  obtain ⟨D,hD,hAffine⟩ := plateau_jets 2 affineTransition_smooth
    (show (1/4 : ℝ) ≤ 1 by norm_num) (fun {_} => affineTransition_left)
    (fun {_} => affineTransition_right)
  let B : ℝ := max 1 (Real.log 2)⁻¹
  let E : ℝ := max 1 (δ ^ 2)⁻¹
  let K := max (2*C*B^2) (max (D*E^2) (Real.sqrt (δ^2/a)))
  have hB : 1 ≤ B := le_max_left ..
  have hE : 1 ≤ E := le_max_left ..
  have hKLog : 2*C*B^2 ≤ K := le_max_left ..
  have hKAffine : D*E^2 ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKSupport : Real.sqrt (δ^2/a) ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hK : 1 ≤ K := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (one_le_pow₀ hB)).trans hKLog
  refine ⟨K,hK,?_⟩
  intro j hj q hq z χ ψ
  have hj' : 1 < j := (by norm_num : (1 : ℝ) < 2).trans_le hj
  have hj₀ : 0 < j := zero_lt_one.trans hj'
  have hInvLog : (Real.log j)⁻¹ ≤ B :=
    (inv_anti₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) hj)).trans (le_max_right ..)
  have hLogPrice (n : ℕ) (hn : 1 ≤ n) (hn₂ : n ≤ 2) :
      |iteratedDeriv n χ q| * q^n ≤ K := by
    by_cases hq₀ : q = 0
    · simp only [hq₀, zero_pow (by omega : n ≠ 0), mul_zero]
      exact zero_le_one.trans hK
    have hPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
    have hInner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedDeriv i (logArgument δ a j) q‖ ≤ (B*q⁻¹)^i := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hFact : m.factorial = 1 := by
        have hm : m ≤ 1 := by omega
        interval_cases m <;> decide
      rw [logArgument_jet hδ ha hj' hq₀, hFact, Nat.cast_one, one_div, abs_of_pos hPos, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (hInvLog.trans (le_self_pow₀ hB (Nat.succ_ne_zero m))) (pow_nonneg (inv_nonneg.mpr hq) _)
    let S := ({0}ᶜ : Set ℝ)
    have hOpen : IsOpen S := isClosed_singleton.isOpen_compl
    have hMem : q ∈ S := hq₀
    have hChain := norm_iteratedFDerivWithin_comp_le
      (g := logTransition) (f := logArgument δ a j) (n := n) (N := ∞)
      (s := S) (t := univ) (x := q) (C := C) (D := B*q⁻¹)
      logTransition_smooth.contDiffOn (logArgument_smooth hδ ha j) (by simp)
      uniqueDiffOn_univ hOpen.uniqueDiffOn (mapsTo_univ _ _) hMem
      (fun i hi => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hLog i (hi.trans hn₂) _)
      (fun i hi hin => by
        rw [iteratedFDerivWithin_of_isOpen i hOpen hMem, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hInner i hi hin)
    rw [iteratedFDerivWithin_of_isOpen n hOpen hMem, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      at hChain
    have hFact : (n.factorial : ℝ) ≤ 2 := by
      have h := Nat.factorial_le hn₂
      exact_mod_cast h
    calc
      _ ≤ ((n.factorial : ℝ)*C*(B*q⁻¹)^n)*q^n := by
        change |iteratedDeriv n (newtonColourLogFactor δ a j) q| * q^n ≤ _
        rw [← Real.norm_eq_abs, (logFactor_eventually_comp hq₀).iteratedDeriv_eq]
        exact mul_le_mul_of_nonneg_right hChain (pow_nonneg hq _)
      _ = (n.factorial : ℝ)*C*B^n := by
        rw [mul_assoc, ← mul_pow, mul_assoc B, inv_mul_cancel₀ hq₀, mul_one]
      _ ≤ 2*C*B^2 := mul_le_mul (mul_le_mul_of_nonneg_right hFact (zero_le_one.trans hC))
        (pow_le_pow_right₀ hB hn₂) (pow_nonneg (zero_le_one.trans hB) _) (by positivity)
      _ ≤ K := hKLog
  have hAffinePrice (n : ℕ) (hn : n ≤ 2) :
      |iteratedDeriv n ψ z| ≤ K*(j^(1/64:ℝ))^n := by
    let J := j^(1/64:ℝ)
    have hJ : 0 ≤ J := Real.rpow_nonneg hj₀.le _
    change |iteratedDeriv n (newtonColourAffineFactor δ j) z| ≤ _
    rw [← Real.norm_eq_abs, affineFactor_eq]
    change ‖iteratedDeriv n (fun y => affineTransition (J / δ^2 * y)) z‖ ≤ K*J^n
    rw [iteratedDeriv_comp_const_mul (affineTransition_smooth.of_le (by simp)) (J / δ^2),
      norm_mul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hJ (sq_nonneg _)) n)]
    have hPow : ((δ ^ 2)⁻¹)^n ≤ E^2 :=
      (pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg δ)) (le_max_right ..) n).trans
        (pow_le_pow_right₀ hE hn)
    calc
      _ ≤ (J / δ^2)^n * D :=
        mul_le_mul_of_nonneg_left (hAffine n hn _) (pow_nonneg (div_nonneg hJ (sq_nonneg _)) _)
      _ = (D*((δ^2)⁻¹)^n)*J^n := by rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ (D*E^2)*J^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hD)) (pow_nonneg hJ _)
      _ ≤ K*J^n := mul_le_mul_of_nonneg_right hKAffine (pow_nonneg hJ _)
  refine ⟨?_,hLogPrice 2 (by norm_num) le_rfl,?_,hAffinePrice 2 le_rfl,?_⟩
  · simpa only [iteratedDeriv_one, pow_one] using hLogPrice 1 le_rfl (by norm_num)
  · simpa only [iteratedDeriv_one, pow_one] using hAffinePrice 1 (by norm_num)
  intro hActive
  have hTop : a*q ≤ δ^2*j^(-1/4:ℝ) := by
    by_contra! hLarge
    have hOpen : IsOpen {x : ℝ | δ^2*j^(-1/4:ℝ) < a*x} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hZero : χ =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
      filter_upwards [hOpen.mem_nhds hLarge] with x hx
      have hx' : δ^2*j^(-1/4:ℝ) < a*x := hx
      have hx₀ : 0 ≤ x := by
        apply nonneg_of_mul_nonneg_right _ ha
        exact (show 0 ≤ δ^2*j^(-1/4:ℝ) by positivity).trans hx'.le
      by_contra hNonzero
      exact (not_le_of_gt hx') (newtonColourCut_active δ a j x 0 hδ ha hj' hx₀ hNonzero)
    rcases hActive with hValue | hDerivative
    · exact hValue hZero.eq_of_nhds
    · exact hDerivative (by rw [hZero.deriv_eq, deriv_const])
  have hqBound : q ≤ (δ^2/a)*j^(-1/4:ℝ) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a*q ≤ _ := hTop
      _ = a*((δ^2/a)*j^(-1/4:ℝ)) := by rw [← mul_assoc, mul_comm a, div_mul_cancel₀ _ ha.ne']
  have hSqrt : Real.sqrt (j^(-1/4:ℝ)) = (j^(1/8:ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hj₀.le, ← Real.rpow_neg hj₀.le]
    congr 1
    norm_num
  calc
    _ ≤ Real.sqrt ((δ^2/a)*j^(-1/4:ℝ)) := Real.sqrt_le_sqrt hqBound
    _ = Real.sqrt (δ^2/a) * (j^(1/8:ℝ))⁻¹ := by rw [Real.sqrt_mul (by positivity), hSqrt]
    _ ≤ _ := mul_le_mul_of_nonneg_right hKSupport (by positivity)

end QG.Scalar.Dynamics.Radiation

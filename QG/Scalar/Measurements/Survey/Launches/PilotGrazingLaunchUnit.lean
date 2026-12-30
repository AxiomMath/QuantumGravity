import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchMass
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries

/-! Normalization of the compact launch and its finite polynomial hierarchy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

set_option autoImplicit false
set_option maxHeartbeats 1200000

private abbrev LaunchUnitPolynomial := MvPolynomial (Fin 3) ℂ

private def launchUnitHierarchy (c ε : ℂ)
    (P : ℕ → (Axis × Axis) → LaunchUnitPolynomial) :
    ℕ → (Axis × Axis) → LaunchUnitPolynomial
  | 0 => fun d => c • P 0 d + (c*ε) • P 1 d
  | i+1 => fun d => (c*ε) • P (i+1+1) d

private theorem launchUnit_series (l : ℝ) (y p : Space3) (Z : Matrix (Fin 3) (Fin 3) ℂ)
    (c : ℂ) (P : ℕ → (Axis × Axis) → LaunchUnitPolynomial) (k : ℕ)
    (d : Axis × Axis) (z : Space3) :
    pilotGrazingSeries l y p Z (launchUnitHierarchy c ((l⁻¹:ℝ):ℂ) P) k d z =
      c * pilotGrazingSeries l y p Z P (k+1) d z := by
  let ε : ℂ := (l⁻¹:ℝ)
  let wave (q : LaunchUnitPolynomial) := pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z q) z
  have hAdd (u v : LaunchUnitPolynomial) : wave (u+v) = wave u + wave v := by
    simp only [wave, pilotGrazingWave, pilotGrazingEval, map_add, mul_add]
  have hSmul (b : ℂ) (u : LaunchUnitPolynomial) : wave (b • u) = b * wave u := by
    simp only [wave, pilotGrazingWave, pilotGrazingEval, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C]
    ring
  change (∑ i ∈ Finset.range (k+1), ε^i * wave (launchUnitHierarchy c ε P i d)) =
    c * ∑ i ∈ Finset.range ((k+1)+1), ε^i * wave (P i d)
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hShift : (∑ i ∈ Finset.range k, ε^(i+1) * ((c*ε) * wave (P (i+1+1) d))) =
      ∑ i ∈ Finset.range k, c * (ε^(i+1+1) * wave (P (i+1+1) d)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ ε (i+1)]
    ring
  simp only [launchUnitHierarchy, pow_zero, one_mul, hAdd, hSmul, Nat.zero_add, pow_one,
    mul_add, Finset.mul_sum, hShift]
  ring

/-- The normalized launch is fixed before the truncation order.
The first correction is included in the leading polynomial so that
the remaining coefficients are uniformly bounded on the grazing cap. -/
theorem pilotGrazingLaunchUnit (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {c β V : ℝ} (hc' : 0 < c) (hβ : 0 < β) (hV : 1 ≤ V) :
    let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ∃ b > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ k : ℕ, ∃ n : ℕ, ∃ R ≥ (1:ℝ),
    ∀ (l w : ℝ) (y p : Space3),
      1 ≤ l → 0 < w → K ≤ l*w → χ.rOut ≤ ‖y‖ → ‖y‖ ≤ V → a y = 1 →
      c ≤ ‖p‖ → ‖p‖ ≤ V →
      (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖))^2) ∈ Set.Icc (β*w) (V*w) →
      let f := pilotGrazingLaunchTensor χ a (b:ℂ) l y p
      let m := Real.sqrt (∑ i, ∑ j, ∫ z, ‖f i j z‖^2)
      let g := fun (d : Axis × Axis) z => ((m⁻¹:ℝ):ℂ) * f d.1 d.2 z
      w/K ≤ m ∧ m ≤ K*w ∧ (∑ i, ∑ j, ∫ z, ‖g (i,j) z‖^2) = 1 ∧
      ∃ u : ℕ → (Axis × Axis) → MvPolynomial (Fin 3) ℂ,
        (∀ i ≤ k, ∀ d, (u i d).totalDegree ≤ n+i*(k+2) ∧
          ∀ h, ‖AddMonoidAlgebra.coeff (u i d) h‖ ≤ R) ∧
        ∀ d, let h := fun z => g d z - pilotGrazingSeries l y p Z u k d z
        Integrable (fun z => ‖h z‖^2) volume ∧ (∫ z, ‖h z‖^2) ≤ (R*(l⁻¹)^(k+1))^2 := by
  intro Z
  obtain ⟨b, hb, K, hK, hMass⟩ := pilotGrazingLaunchMass χ a ha hc hc' hβ hV
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hV₀ := zero_le_one.trans hV
  refine ⟨b, hb, K, hK, fun k => ?_⟩
  choose N C hC hApprox using fun d : Axis × Axis =>
    pilotGrazingLaunchApprox χ d.1 d.2 a ha hc (b:ℂ) (k+1) hV₀
  let n := ∑ d, N d
  let C₀ := max 1 (∑ d, C d)
  let R := K^2*b + C₀
  have hN₀ (d : Axis × Axis) : N d ≤ n :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (N d)) (Finset.mem_univ d)
  have hC₀ (d : Axis × Axis) : C d ≤ C₀ :=
    (Finset.single_le_sum (fun d _ => zero_le_one.trans (hC d)) (Finset.mem_univ d)).trans
      (le_max_right _ _)
  have hR₀ : C₀ ≤ R := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hb.le)
  refine ⟨n, R, (le_max_left 1 _).trans hR₀, ?_⟩
  intro l w y p hl₁ hw hCap hy hyV ha₁ hp hpV hAngle f m g
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  obtain ⟨_, hLo, hHi, hSym⟩ := hMass l w y p hl₁ hw hCap hy hyV ha₁ hp hpV hAngle
  let M := ∑ i : Axis, ∑ j : Axis, ∫ z, ‖f i j z‖^2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hm₂ : m^2 = M := Real.sq_sqrt hM
  have hLow : w/K ≤ m := le_of_sq_le_sq (hLo.trans hm₂.symm.le) (Real.sqrt_nonneg _)
  have hHigh : m ≤ K*w := le_of_sq_le_sq (hm₂.le.trans hHi) (mul_nonneg hKpos.le hw.le)
  have hm : 0 < m := (div_pos hw hKpos).trans_le hLow
  have hInv : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
  have hLinv : l⁻¹ ≤ w/K := by
    apply (le_div_iff₀ hKpos).mpr
    rw [mul_comm l⁻¹, ← div_eq_mul_inv]
    exact (div_le_iff₀ hl).mpr (by simpa only [mul_comm l w] using hCap)
  have hInvL : m⁻¹ * l⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hLinv.trans hLow) hInv
    rwa [inv_mul_cancel₀ hm.ne'] at h
  have hInvW : m⁻¹ * w ≤ K := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hm).mpr (by simpa only [mul_comm m K] using (div_le_iff₀ hKpos).mp hLow)
  have hUnit : (∑ i, ∑ j, ∫ z, ‖g (i,j) z‖^2) = 1 := by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hInv, mul_pow,
      integral_const_mul, ← Finset.mul_sum]
    change (m⁻¹)^2 * M = 1
    rw [← hm₂, ← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
  refine ⟨hLow, hHigh, hUnit, ?_⟩
  choose P hP₀ hP hE using fun d => hApprox d y p hy hpV
  let c₀ : ℂ := (m⁻¹:ℝ)
  let ε : ℂ := (l⁻¹:ℝ)
  let Q : ℕ → (Axis × Axis) → LaunchUnitPolynomial := fun i d => P d i
  let u := launchUnitHierarchy c₀ ε Q
  have hCoeffLead (d : Axis × Axis) (q : Fin 3 →₀ ℕ) :
      ‖AddMonoidAlgebra.coeff (c₀ • Q 0 d) q‖ ≤ K^2*b := by
    change ‖AddMonoidAlgebra.coeff (c₀ • P d 0) q‖ ≤ _
    rw [hP₀ d, ha₁, one_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C, norm_smul]
    have hc₀ : ‖c₀‖ = m⁻¹ := (Complex.norm_real _).trans (Real.norm_of_nonneg hInv)
    rw [hc₀]
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      calc
        _ ≤ m⁻¹ * (K*w*b) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hSym d.1 d.2) hb.le) hInv
        _ = K*(m⁻¹*w)*b := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvW hKpos.le) hb.le
          rwa [pow_two]
    · simp only [norm_zero, mul_zero]
      positivity
  have hCoeffShift (i : ℕ) (hi : i ≤ k+1) (d : Axis × Axis) (q : Fin 3 →₀ ℕ) :
      ‖AddMonoidAlgebra.coeff ((c₀*ε) • Q i d) q‖ ≤ C₀ := by
    have hScalar : ‖c₀*ε‖ ≤ 1 := by
      simpa only [c₀, ε, norm_mul, Complex.norm_real, Real.norm_of_nonneg hInv,
        Real.norm_of_nonneg (inv_nonneg.mpr hl.le)] using hInvL
    rw [MvPolynomial.coeff_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hScalar).trans
      (((hP d i hi).2 q).trans (hC₀ d))
  have hDeg (i : ℕ) (hi : i ≤ k+1) (d : Axis × Axis) :
      (Q i d).totalDegree ≤ n := ((hP d i hi).1).trans (hN₀ d)
  refine ⟨u, ?_, ?_⟩
  · intro i hi d
    cases i with
    | zero =>
      change (c₀ • Q 0 d + (c₀*ε) • Q 1 d).totalDegree ≤ n+0*(k+2) ∧ _
      refine ⟨?_, fun q => ?_⟩
      · simp only [zero_mul, add_zero]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_smul_le _ _).trans (hDeg 0 (Nat.zero_le _) d))
          ((MvPolynomial.totalDegree_smul_le _ _).trans (hDeg 1 (Nat.succ_le_succ (Nat.zero_le _)) d)))
      · change ‖AddMonoidAlgebra.coeff (c₀ • Q 0 d + (c₀*ε) • Q 1 d) q‖ ≤ R
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact (norm_add_le _ _).trans
          (add_le_add (hCoeffLead d q) (hCoeffShift 1 (Nat.succ_le_succ (Nat.zero_le _)) d q))
    | succ i =>
      have hi' : i+1+1 ≤ k+1 := Nat.succ_le_succ hi
      change (((c₀*ε) • Q (i+1+1) d).totalDegree ≤ n+(i+1)*(k+2)) ∧ _
      refine ⟨(MvPolynomial.totalDegree_smul_le _ _).trans
        ((hDeg (i+1+1) hi' d).trans (Nat.le_add_right _ _)), fun q => ?_⟩
      exact (hCoeffShift (i+1+1) hi' d q).trans hR₀
  · intro d
    let e := fun z => f d.1 d.2 z - pilotGrazingSeries l y p Z Q (k+1) d z
    have hErr : Integrable (fun z => ‖e z‖^2) volume ∧
        (∫ z, ‖e z‖^2) ≤ (C d * (l⁻¹)^(k+2))^2 := hE d l hl₁
    have hEq (z : Space3) : g d z - pilotGrazingSeries l y p Z u k d z = c₀ * e z := by
      change c₀ * f d.1 d.2 z - pilotGrazingSeries l y p Z (launchUnitHierarchy c₀ ε Q) k d z = _
      rw [launchUnit_series]
      exact (mul_sub _ _ _).symm
    have hSq (z : Space3) : ‖c₀ * e z‖^2 = (m⁻¹)^2 * ‖e z‖^2 := by
      change ‖((m⁻¹:ℝ):ℂ) * e z‖^2 = _
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hInv]
    simp_rw [hEq, hSq]
    refine ⟨hErr.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have hErrSize : m⁻¹ * (C d * (l⁻¹)^(k+2)) ≤ R * (l⁻¹)^(k+1) := by
      calc
        _ = (m⁻¹*l⁻¹) * (C d*(l⁻¹)^(k+1)) := by rw [pow_succ (l⁻¹) (k+1)]; ring
        _ ≤ C d*(l⁻¹)^(k+1) :=
          mul_le_of_le_one_left
            (mul_nonneg (zero_le_one.trans (hC d)) (pow_nonneg (inv_nonneg.mpr hl.le) _)) hInvL
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hC₀ d).trans hR₀) (pow_nonneg (inv_nonneg.mpr hl.le) _)
    calc
      _ ≤ (m⁻¹)^2 * (C d * (l⁻¹)^(k+2))^2 :=
        mul_le_mul_of_nonneg_left hErr.2 (sq_nonneg _)
      _ = (m⁻¹ * (C d * (l⁻¹)^(k+2)))^2 := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀
        (mul_nonneg hInv (mul_nonneg (zero_le_one.trans (hC d)) (pow_nonneg (inv_nonneg.mpr hl.le) _)))
        hErrSize _

end QG.Scalar.Measurements.Stations

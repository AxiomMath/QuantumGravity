import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchTaylor

/-! Collect the launch terms into a uniformly bounded polynomial expansion. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1200000

private abbrev LaunchPolynomial := MvPolynomial (Fin 3) ℂ

private def launchPolyWeight (q : LaunchPolynomial) : ℝ :=
  ∑ a ∈ q.support, ‖AddMonoidAlgebra.coeff q a‖

private theorem launchPolyWeight_nonneg (q : LaunchPolynomial) : 0 ≤ launchPolyWeight q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem launchPoly_eval_bound (q : LaunchPolynomial) (X : Space3) :
    ‖MvPolynomial.eval (fun i => (X i : ℂ)) q‖ ≤ launchPolyWeight q * (1+‖X‖)^q.totalDegree := by
  let z : Fin 3 → ℂ := fun i => X i
  let R := 1 + ‖X‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hMono (a : Fin 3 →₀ ℕ) (ha : a ∈ q.support) :
      ‖MvPolynomial.eval z (MvPolynomial.monomial a (AddMonoidAlgebra.coeff q a))‖ ≤
        ‖AddMonoidAlgebra.coeff q a‖ * R^q.totalDegree := by
    rw [MvPolynomial.eval_monomial, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖∏ i ∈ a.support, z i ^ a i‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ i ∈ a.support, R ^ a i := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_pow, show ‖z i‖ = ‖X i‖ from Complex.norm_real _]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((PiLp.norm_apply_le X i).trans (le_add_of_nonneg_left zero_le_one)) _
      _ = R ^ a.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ R ^ q.totalDegree := pow_le_pow_right₀ hR (MvPolynomial.le_totalDegree ha)
  change ‖MvPolynomial.eval z q‖ ≤ launchPolyWeight q * R^q.totalDegree
  conv_lhs => rw [q.as_sum, map_sum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hMono).trans (Finset.sum_mul ..).symm.le)

private theorem launchPoly_mul_coeff (q r : LaunchPolynomial) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a, ‖AddMonoidAlgebra.coeff q a‖ ≤ B) (a : Fin 3 →₀ ℕ) :
    ‖AddMonoidAlgebra.coeff (q * r) a‖ ≤ B * launchPolyWeight r := by
  conv_lhs => rw [r.as_sum]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [launchPolyWeight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [MvPolynomial.coeff_mul_monomial']
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg hB (norm_nonneg _)

private theorem launchPoly_word_bound (s : List Axis) {V : ℝ} (hV : 0 ≤ V)
    (p : Space3) (hp : ‖p‖ ≤ V) :
    ‖(s.map fun i => Complex.I * (p i : ℂ)).prod‖ ≤ V^s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, pow_succ']
    exact mul_le_mul ((PiLp.norm_apply_le p i).trans hp) ih (norm_nonneg _) hV

private def launchPolySeries (k : ℕ) (X : Space3) (d : ℝ) (P : ℕ → LaunchPolynomial) : ℂ :=
  ∑ j ∈ Finset.range (k+1), (d : ℂ)^j * MvPolynomial.eval (fun i => (X i : ℂ)) (P j)

private theorem launchPolySeries_shift (o n : ℕ) (X : Space3) (d : ℝ) (w : ℂ)
    (Q : ℕ → LaunchPolynomial) (q : LaunchPolynomial) :
    launchPolySeries (o+n) X d (fun j => if o ≤ j then w • (Q (j-o) * q) else 0) =
      (d : ℂ)^o * w * launchPolySeries n X d Q * MvPolynomial.eval (fun i => (X i : ℂ)) q := by
  let E := MvPolynomial.eval (fun i => (X i : ℂ))
  let f := fun j => (d : ℂ)^j * E (if o ≤ j then w • (Q (j-o) * q) else 0)
  change (∑ j ∈ Finset.range (o+n+1), f j) = (d : ℂ)^o * w * launchPolySeries n X d Q * E q
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hFirst : (∑ j ∈ Finset.range o, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h : ¬ o ≤ j := not_le.mpr (Finset.mem_range.mp hj)
    simp [f, h]
  rw [hFirst, zero_add]
  simp only [launchPolySeries, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h : o ≤ o+j := Nat.le_add_right o j
  simp only [f, ite_eq_left h, Nat.add_sub_cancel_left, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, E, pow_add]
  ring

private theorem launchPoly_term (t : PilotGrazingLaunchTerm) (k : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ∃ (m : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ y p : Space3, ‖p‖ ≤ V →
      ∃ P : ℕ → LaunchPolynomial,
        P 0 = (if t.order = 0 then t.value y p • t.poly else 0) ∧
        (∀ j ≤ k, (P j).totalDegree ≤ m ∧
          ∀ a, ‖AddMonoidAlgebra.coeff (P j) a‖ ≤ K) ∧
        ∀ (X : Space3) (d : ℝ), 0 ≤ d → d ≤ 1 →
          ‖(d : ℂ)^t.order * t.value (y + d • X) p * MvPolynomial.eval (fun i => (X i : ℂ)) t.poly -
            launchPolySeries k X d P‖ ≤ K * d^(k+1) * (1+‖X‖)^m := by
  let n := k - t.order
  obtain ⟨B, hB, Q, hQ₀, hQ, hTaylor⟩ := pilotGrazingLaunchTaylor t.coefficient t.smooth t.compact n
  let W := V^t.word.length
  let C := launchPolyWeight t.poly
  let m := n + 1 + t.poly.totalDegree
  let K := max 1 (B * W * C)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hW : 0 ≤ W := pow_nonneg hV _
  have hC : 0 ≤ C := launchPolyWeight_nonneg _
  have hK : B * W * C ≤ K := le_max_right _ _
  refine ⟨m, K, le_max_left _ _, fun y p hp => ?_⟩
  let w := (t.word.map fun i => Complex.I * (p i : ℂ)).prod
  have hw : ‖w‖ ≤ W := launchPoly_word_bound t.word hV p hp
  let P := fun j => if t.order ≤ j then w • (Q y (j-t.order) * t.poly) else 0
  refine ⟨P, ?_, ?_, ?_⟩
  · by_cases h : t.order = 0
    · simp only [P, h, le_refl, ite_true, Nat.sub_zero, hQ₀, MvPolynomial.C_mul',
        smul_smul, PilotGrazingLaunchTerm.value]
      rw [mul_comm w]
    · have h' : ¬ t.order ≤ 0 := fun hn => h (Nat.le_zero.mp hn)
      simp [P, h, h']
  · intro j hj
    by_cases h : t.order ≤ j
    · obtain ⟨hDeg, hCoeff⟩ := hQ y (j-t.order) (Nat.sub_le_sub_right hj _)
      simp only [P, ite_eq_left h]
      refine ⟨(MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_mul _ _).trans ?_), fun a => ?_⟩
      · dsimp [m, n] at *
        omega
      · rw [MvPolynomial.coeff_smul, norm_smul]
        calc
          _ ≤ W * (B * C) :=
            mul_le_mul hw (launchPoly_mul_coeff _ _ hB₀ hCoeff a) (norm_nonneg _) hW
          _ = B * W * C := by ring
          _ ≤ K := hK
    · simpa only [P, ite_eq_right h, MvPolynomial.totalDegree_zero, zero_le, true_and,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, norm_zero] using
        (fun _ : Fin 3 →₀ ℕ => zero_le_one.trans (le_max_left 1 (B * W * C)))
  · intro X d hd hd₁
    let E := MvPolynomial.eval (fun i => (X i : ℂ))
    let R := 1 + ‖X‖
    have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hE : ‖E t.poly‖ ≤ C * R^t.poly.totalDegree := launchPoly_eval_bound _ _
    change ‖(d : ℂ)^t.order * t.value (y+d • X) p * E t.poly - launchPolySeries k X d P‖ ≤
      K * d^(k+1) * R^m
    by_cases ho : t.order ≤ k
    · have hOrder : t.order + n = k := Nat.add_sub_of_le ho
      have hExpand := launchPolySeries_shift t.order n X d w (Q y) t.poly
      change launchPolySeries (t.order+n) X d P =
        (d : ℂ)^t.order * w * launchPolySeries n X d (Q y) * E t.poly at hExpand
      rw [hOrder] at hExpand
      rw [hExpand, show t.value (y+d • X) p = t.coefficient (y+d • X) * w from rfl]
      have hDiff : (d : ℂ)^t.order * (t.coefficient (y+d • X) * w) * E t.poly -
          (d : ℂ)^t.order * w * launchPolySeries n X d (Q y) * E t.poly =
          (d : ℂ)^t.order * w *
            (t.coefficient (y+d • X) - launchPolySeries n X d (Q y)) * E t.poly := by ring
      rw [hDiff]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd]
      have hErr : ‖t.coefficient (y+d • X) - launchPolySeries n X d (Q y)‖ ≤
          B * d^(n+1) * R^(n+1) := by
        refine (hTaylor y X d hd).trans ?_
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (by positivity)
      calc
        _ ≤ d^t.order * W * (B * d^(n+1) * R^(n+1)) * (C * R^t.poly.totalDegree) := by
          gcongr
        _ = (B * W * C) * d^(k+1) * R^m := by
          have hSum : k+1 = t.order + (n+1) := by omega
          rw [hSum, pow_add d, show m = n+1+t.poly.totalDegree from rfl, pow_add R]
          ring
        _ ≤ _ := by gcongr
    · have hZero : launchPolySeries k X d P = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have h : ¬ t.order ≤ j := fun h => ho (h.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        simp [P, h]
      have hPoint : ‖t.coefficient (y+d • X)‖ ≤ B := by
        have h := (hQ (y+d • X) 0 (Nat.zero_le _)).2 0
        simpa [hQ₀, MvPolynomial.coeff_C] using h
      rw [hZero, sub_zero, show t.value (y+d • X) p = t.coefficient (y+d • X) * w from rfl]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd]
      have hPow : d^t.order ≤ d^(k+1) := pow_le_pow_of_le_one hd hd₁ (by omega)
      have hGrow : R^t.poly.totalDegree ≤ R^m := pow_le_pow_right₀ hR (Nat.le_add_left _ _)
      have hE' := hE.trans (mul_le_mul_of_nonneg_left hGrow hC)
      calc
        _ ≤ d^(k+1) * (B * W) * (C * R^m) := by gcongr
        _ = (B * W * C) * d^(k+1) * R^m := by ring
        _ ≤ _ := by gcongr

/-- The finite launch hierarchy has uniformly bounded degrees and
coefficients. Its constant term comes exactly from order-zero launch terms. -/
theorem pilotGrazingLaunchPoly (s : List PilotGrazingLaunchTerm) (k : ℕ)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ (m : ℕ) (K : ℝ), 1 ≤ K ∧
      ∀ y p : Space3, ‖p‖ ≤ V →
        ∃ P : ℕ → MvPolynomial (Fin 3) ℂ,
          P 0 = ((s.filter (fun t => t.order == 0)).map fun t => t.value y p • t.poly).sum ∧
          (∀ j ≤ k, (P j).totalDegree ≤ m ∧
            ∀ h, ‖AddMonoidAlgebra.coeff (P j) h‖ ≤ K) ∧
          ∀ (X : Space3) (d : ℝ), 0 ≤ d → d ≤ 1 →
            let E := MvPolynomial.eval (fun i => (X i : ℂ))
            ‖(s.map fun t => (d:ℂ)^t.order * t.value (y + d • X) p * E t.poly).sum -
              ∑ j ∈ Finset.range (k+1), (d:ℂ)^j * E (P j)‖ ≤
                K * d^(k+1) * (1+‖X‖)^m := by
  induction s with
  | nil =>
    refine ⟨0, 1, le_rfl, fun _ _ _ => ⟨fun _ => 0, rfl, ?_, ?_⟩⟩
    · simp
    · intro X d hd _
      simp [pow_nonneg hd]
  | cons t s ih =>
    obtain ⟨m₁, K₁, hK₁, hTerm⟩ := launchPoly_term t k hV
    obtain ⟨m₂, K₂, hK₂, hTail⟩ := ih
    refine ⟨max m₁ m₂, K₁+K₂, by linarith, fun y p hp => ?_⟩
    obtain ⟨P, hP₀, hP, hPE⟩ := hTerm y p hp
    obtain ⟨Q, hQ₀, hQ, hQE⟩ := hTail y p hp
    refine ⟨fun j => P j + Q j, ?_, ?_, ?_⟩
    · change P 0 + Q 0 = _
      rw [hP₀, hQ₀]
      by_cases h : t.order = 0 <;> simp [h]
    · intro j hj
      obtain ⟨hPd, hPc⟩ := hP j hj
      obtain ⟨hQd, hQc⟩ := hQ j hj
      refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le_max hPd hQd), fun a => ?_⟩
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hPc a) (hQc a))
    · intro X d hd hd₁
      let E := MvPolynomial.eval (fun i => (X i : ℂ))
      let f := fun t : PilotGrazingLaunchTerm => (d : ℂ)^t.order * t.value (y+d • X) p * E t.poly
      let R := 1 + ‖X‖
      have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
      have hSeries : launchPolySeries k X d (fun j => P j + Q j) =
          launchPolySeries k X d P + launchPolySeries k X d Q := by
        simp only [launchPolySeries, map_add, mul_add, Finset.sum_add_distrib]
      change ‖f t + (s.map f).sum - launchPolySeries k X d (fun j => P j + Q j)‖ ≤
        (K₁+K₂) * d^(k+1) * R^(max m₁ m₂)
      rw [hSeries, add_sub_add_comm]
      have h₁ : ‖f t - launchPolySeries k X d P‖ ≤ K₁ * d^(k+1) * R^m₁ := hPE X d hd hd₁
      have h₂ : ‖(s.map f).sum - launchPolySeries k X d Q‖ ≤ K₂ * d^(k+1) * R^m₂ := hQE X d hd hd₁
      calc
        _ ≤ ‖f t - launchPolySeries k X d P‖ + ‖(s.map f).sum - launchPolySeries k X d Q‖ :=
          norm_add_le _ _
        _ ≤ K₁ * d^(k+1) * R^m₁ + K₂ * d^(k+1) * R^m₂ := add_le_add h₁ h₂
        _ ≤ K₁ * d^(k+1) * R^(max m₁ m₂) + K₂ * d^(k+1) * R^(max m₁ m₂) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity))
        _ = _ := by ring

end QG.Scalar.Measurements.Stations

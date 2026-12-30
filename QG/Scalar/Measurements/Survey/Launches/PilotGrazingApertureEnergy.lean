import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
import QG.Scalar.Geometry.Flow.LabelHessianEnergy

/-! The physical energy of a compact aperture error is controlled by four scalar jets. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry QG.Boson QG.Canonical
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff Topology

set_option autoImplicit false

open private TensorExpression TensorExpression.physical TensorExpression.eval
  TensorExpression.physical_smooth compactTensorExpression from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

private theorem aperture_coefficient_bound {H : Set Space3} (hH : IsCompact H)
    {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) :
    ∃ B ≥ (1:ℝ), ∀ m ≤ 4, ∀ x ∈ H, ‖iteratedFDeriv ℝ m a x‖ ≤ B := by
  have hEach (k : Fin 5) : ∃ B : ℝ, ∀ x ∈ H, ‖iteratedFDeriv ℝ k.val a x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hH.bddAbove_image
      (ha.continuous_iteratedFDeriv (by simp : (k.val : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose b hb using hEach
  let B := 1 + ∑ k, max 0 (b k)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left 0 (b k))
  refine ⟨B, hB, fun m hm x hx => ?_⟩
  let k : Fin 5 := ⟨m, by omega⟩
  exact (hb k x hx).trans ((le_max_right 0 (b k)).trans
    ((Finset.single_le_sum (fun j _ => le_max_left 0 (b j)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one)))

/-- An expression of grade `n` uses at most `m + n` scalar derivatives in its `m`th jet. -/
private theorem aperture_expression_bound {H : Set Space3} (hH : IsCompact H)
    {n : ℕ} (e : TensorExpression n) :
    ∃ A ≥ (1:ℝ), ∀ {u : Space3 → ℂ} {δ : ℝ}, ContDiff ℝ ∞ u → 0 ≤ δ →
      (∀ m ≤ 4, ∀ x ∈ H, ‖iteratedFDeriv ℝ m u x‖ ≤ δ) →
      ∀ m, m+n ≤ 4 → ∀ x ∈ H, ‖iteratedFDeriv ℝ m (TensorExpression.physical e u) x‖ ≤ A * δ := by
  induction e with
  | input =>
    refine ⟨1, le_rfl, fun {u δ} _ _ h m hm x hx => ?_⟩
    simpa only [TensorExpression.physical, TensorExpression.eval, one_mul] using h m (by omega) x hx
  | @add n e₁ e₂ ih₁ ih₂ =>
    obtain ⟨A, hA, h₁⟩ := ih₁
    obtain ⟨B, hB, h₂⟩ := ih₂
    refine ⟨A+B, by linarith, fun {u δ} hu hδ h m hm x hx => ?_⟩
    change ‖iteratedFDeriv ℝ m (TensorExpression.physical e₁ u + TensorExpression.physical e₂ u) x‖ ≤ _
    rw [iteratedFDeriv_add_apply
      ((TensorExpression.physical_smooth e₁ hu).of_le (by simp)).contDiffAt
      ((TensorExpression.physical_smooth e₂ hu).of_le (by simp)).contDiffAt, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ hu hδ h m hm x hx) (h₂ hu hδ h m hm x hx))
  | @coefficient n a ha e ih =>
    let b (x : Space3) := (a x : ℂ)
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
    obtain ⟨B, hB, hCoe⟩ := aperture_coefficient_bound hH hb
    obtain ⟨A, hA, hJet⟩ := ih
    refine ⟨16*B*A, by nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) (show 0 ≤ A-1 by linarith)],
      fun {u δ} hu hδ h m hm x hx => ?_⟩
    change ‖iteratedFDeriv ℝ m (fun y => b y * TensorExpression.physical e u y) x‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le hb (TensorExpression.physical_smooth e hu) x (by simp)).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) * B * (A*δ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkm := Finset.mem_range_succ_iff.mp hk
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCoe k (by omega) x hx) (by positivity))
          (hJet hu hδ h (m-k) (by omega) x hx) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ)^m * B * (A*δ) := by
        have hChoose : (∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)) = (2 : ℝ)^m := by
          exact_mod_cast Nat.sum_range_choose m
        simp only [← Finset.sum_mul, hChoose]
      _ ≤ 16*B*A*δ := by
        have hPow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show m ≤ 4 by omega)
        calc
          _ ≤ (2 : ℝ)^4 * B * (A*δ) := by gcongr
          _ = _ := by ring
  | @differentiate n i e ih =>
    obtain ⟨A, hA, hJet⟩ := ih
    refine ⟨A, hA, fun {u δ} hu hδ h m hm x hx => ?_⟩
    change ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ (TensorExpression.physical e u) y (axis i)) x‖ ≤ _
    have hDeriv := norm_iteratedFDeriv_clm_apply_const (c := axis i) (x := x) (n := m)
      (((TensorExpression.physical_smooth e hu).fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)
    rw [norm_iteratedFDeriv_fderiv, show ‖axis i‖ = 1 by simp [axis], one_mul] at hDeriv
    exact hDeriv.trans (hJet hu hδ h (m+1) (by omega) x hx)
  | @lift n e ih =>
    obtain ⟨A, hA, hJet⟩ := ih
    refine ⟨A, hA, fun {u δ} hu hδ h m hm x hx => ?_⟩
    change ‖iteratedFDeriv ℝ m (fun y => (1:ℂ) * TensorExpression.physical e u y) x‖ ≤ _
    simp only [one_mul]
    exact hJet hu hδ h m (by omega) x hx

/-- The squared energy on the support is the integral of the tensor gradient
of the configuration error and the tensor square of the momentum error. -/
theorem pilotGrazingApertureEnergy (c : Constants) (χ : ContDiffBump (0 : Space3)) (R : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ {δ : ℝ}, 0 ≤ δ → ∀ (f g : Bool → Space3 → ℂ),
      (∀ s, ContDiff ℝ ∞ (f s)) → (∀ s, ContDiff ℝ ∞ (g s)) →
      (∀ s x, R < ‖x‖ → f s x = g s x) →
      (∀ s m, m ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ m (f s - g s) x‖ ≤ δ) →
      ∀ (q p q' p' : TT),
      (∀ i j x, q.val i j x = (grazingCartesianTensor χ i j (f false) x).re) →
      (∀ i j x, p.val i j x = (grazingCartesianTensor χ i j (f true) x).re) →
      (∀ i j x, q'.val i j x = (grazingCartesianTensor χ i j (g false) x).re) →
      (∀ i j x, p'.val i j x = (grazingCartesianTensor χ i j (g true) x).re) →
      normAmp (energyData c ((q,0),(p,0)) - energyData c ((q',0),(p',0))) ≤ A * δ := by
  let H := closedBall (0 : Space3) R
  have hCompact : IsCompact H := isCompact_closedBall _ _
  have hBound (v : Axis × Axis) := aperture_expression_bound hCompact
    (compactTensorExpression χ v.1 v.2)
  choose B hB hJet using hBound
  let M := 1 + ∑ v, B v
  have hB₀ (v : Axis × Axis) : 0 ≤ B v := zero_le_one.trans (hB v)
  have hM₀ : 0 ≤ M := by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => hB₀ v)
  have hBM (v : Axis × Axis) : B v ≤ M :=
    (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  let V := (volume : Measure Space3).real H
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let A := 1 + Real.sqrt (18 * V) * M
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hM₀)
  refine ⟨A, hA, fun {δ} hδ f g hf hg hOff hErr q p q' p' hq hp hq' hp' => ?_⟩
  let U (s : Bool) := f s - g s
  let F (s : Bool) (i j : Axis) := grazingCartesianTensor χ i j (U s)
  have hU (s : Bool) : ContDiff ℝ ∞ (U s) := (hf s).sub (hg s)
  have hU₀ (s : Bool) (x : Space3) (hx : x ∉ H) : U s x = 0 := by
    have hNorm : R < ‖x‖ := by simpa [H, Metric.mem_closedBall, not_le] using hx
    exact sub_eq_zero.mpr (hOff s x hNorm)
  have hF₀ (s : Bool) (i j : Axis) (x : Space3) (hx : x ∉ H) : F s i j x = 0 :=
    grazingCartesianTensor_zero_off χ i j hCompact.isClosed (hU₀ s) x hx
  have hF (s : Bool) (i j : Axis) (m : ℕ) (hm : m ≤ 1) (x : Space3) (hx : x ∈ H) :
      ‖iteratedFDeriv ℝ m (F s i j) x‖ ≤ M*δ :=
    (hJet (i,j) (hU s) hδ (fun k hk y _ => hErr s k hk y) m (by omega) x hx).trans
      (mul_le_mul_of_nonneg_right (hBM (i,j)) hδ)
  have hSub (s : Bool) (i j : Axis) (x : Space3) :
      (F s i j x).re = (grazingCartesianTensor χ i j (f s) x).re -
        (grazingCartesianTensor χ i j (g s) x).re := by
    have h := congrFun (grazingCartesianTensor_linear χ i j (hf s) (hg s) 1 (-1)) x
    change (grazingCartesianTensor χ i j (fun y => f s y - g s y) x).re = _
    simpa only [sub_eq_add_neg, one_mul, neg_one_mul, Complex.add_re, Complex.neg_re]
      using congrArg Complex.re h
  have hQ (i j : Axis) : ((q-q').val i j : Space3 → ℝ) = fun x => (F false i j x).re := by
    funext x
    change q.val i j x - q'.val i j x = _
    rw [hq, hq', hSub]
  have hP (i j : Axis) : ((p-p').val i j : Space3 → ℝ) = fun x => (F true i j x).re := by
    funext x
    change p.val i j x - p'.val i j x = _
    rw [hp, hp', hSub]
  have hGradient (i j k : Axis) (x : Space3) (hx : x ∈ H) :
      |partialD ((q-q').val i j) k x| ≤ M*δ := by
    have hSmooth := grazingCartesianTensor_smooth χ i j (hU false)
    have hFirst := hF false i j 1 le_rfl x hx
    rw [norm_iteratedFDeriv_one] at hFirst
    have hRe : fderiv ℝ (fun y => (F false i j y).re) x =
        Complex.reCLM.comp (fderiv ℝ (F false i j) x) :=
      (Complex.reCLM.hasFDerivAt.comp x (hSmooth.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [partialD, hQ, hRe]
    change |(fderiv ℝ (F false i j) x (axis k)).re| ≤ _
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa only [show ‖axis k‖ = 1 by simp [axis], mul_one] using
      ((fderiv ℝ (F false i j) x).le_opNorm (axis k)).trans
        (mul_le_mul_of_nonneg_right hFirst (norm_nonneg _))
  have hMomentum (i j : Axis) (x : Space3) (hx : x ∈ H) :
      |(p-p').val i j x| ≤ M*δ := by
    have hZero := hF true i j 0 (by omega) x hx
    rw [norm_iteratedFDeriv_zero] at hZero
    change |((p-p').val i j : Space3 → ℝ) x| ≤ _
    rw [hP]
    exact (Complex.abs_re_le_norm _).trans hZero
  have hGradient₀ (i j k : Axis) (x : Space3) (hx : x ∉ H) :
      partialD ((q-q').val i j) k x = 0 := by
    have he : ((q-q').val i j : Space3 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hQ]
      change (F false i j y).re = 0
      rw [hF₀ false i j y hy, Complex.zero_re]
    rw [partialD, he.fderiv_eq, fderiv_const_apply, zero_apply]
  let z : Label := ((q-q',0),(p-p',0))
  have hDensity (x : Space3) :
      freeDensity z x ≤ H.indicator (fun _ => 18*(M*δ)^2) x := by
    have hz : freeDensity z x =
        ((∑ i : Axis, ∑ j : Axis, ∑ k : Axis, partialD ((q-q').val i j) k x ^ 2) +
          ∑ i : Axis, ∑ j : Axis, ((p-p').val i j x)^2) / 2 := by
      simp [z, freeDensity, tensorGradient, tensorSquare, gradientSquare]
    rw [hz]
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]
      have hGrad :
          (∑ i : Axis, ∑ j : Axis, ∑ k : Axis, partialD ((q-q').val i j) k x ^ 2) ≤
            27*(M*δ)^2 := by
        calc
          _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _k : Axis, (M*δ)^2 := by
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
              sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg hM₀ hδ)] using hGradient i j k x hx)
          _ = _ := by simp [Axis]; ring
      have hMom : (∑ i : Axis, ∑ j : Axis, ((p-p').val i j x)^2) ≤ 9*(M*δ)^2 := by
        calc
          _ ≤ ∑ _i : Axis, ∑ _j : Axis, (M*δ)^2 := by
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              sq_le_sq.mpr (by simpa only [abs_of_nonneg (mul_nonneg hM₀ hδ)] using hMomentum i j x hx)
          _ = _ := by simp [Axis]; ring
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hP₀ (i j : Axis) : (p-p').val i j x = 0 := by
        rw [hP]
        change (F true i j x).re = 0
        rw [hF₀ true i j x hx, Complex.zero_re]
      simp_rw [fun i j k => hGradient₀ i j k x hx, hP₀]
      norm_num
  have hMaj : Integrable (H.indicator (fun _ => 18*(M*δ)^2)) :=
    (integrableOn_const hCompact.measure_lt_top.ne).integrable_indicator hCompact.measurableSet
  have hEnergy : freeEnergy z ≤ 18 * V * (M*δ)^2 := by
    unfold freeEnergy
    refine (integral_mono (freeDensity_integrable z) hMaj hDensity).trans_eq ?_
    rw [integral_indicator hCompact.measurableSet, integral_const, measureReal_restrict_apply_univ]
    change V * (18*(M*δ)^2) = _
    ring
  have hData : energyData c z =
      energyData c ((q,0),(p,0)) - energyData c ((q',0),(p',0)) := by
    have hZ : z = ((q,0),(p,0)) - ((q',0),(p',0)) := by simp [z]
    rw [hZ]
    funext k
    simp only [energyData, Boson.amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  rw [← hData]
  have hSquare : normAmp (energyData c z)^2 ≤ (A*δ)^2 := by
    rw [← freeEnergy_eq_normAmp_sq c]
    calc
      _ ≤ 18*V*(M*δ)^2 := hEnergy
      _ = (Real.sqrt (18*V)*M*δ)^2 := by
        simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 18*V)]
        ring
      _ ≤ (A*δ)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ) 2
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans hA) hδ) hSquare

end QG.Scalar.Measurements.Stations

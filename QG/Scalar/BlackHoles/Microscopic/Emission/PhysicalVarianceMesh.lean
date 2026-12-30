import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Deterministic quadrature on the exact completed-contact mesh. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalVarianceQuadrature

open QG.Scalar.Evaporation AutonomousScoreTransport AutonomousScoreVariance
open AutonomousScoreLimit (Cut)
open private rowPair_abs_le from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
open private gridDate_monotone gridDate_step from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreVariance

variable {F : Barrier}

/-- Calendar times of the actual completed contacts, including the cut. -/
def cutDate (W : Cut F) : ℕ → ℝ :=
  gridDate W.startDate (W.contactLength / W.radius ^ 2)

private theorem derivative_slope {u v : ℝ} {f q : ℝ → ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Icc u v))
    (hderiv : ∀ w ∈ Ioo u v, HasDerivAt f (q w) w) :
    ∃ w ∈ Ioo u v, f v - f u = (v - u) * q w := by
  obtain ⟨w, hw, hs⟩ := exists_hasDerivAt_eq_slope f q huv hcont hderiv
  exact ⟨w, hw, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hs).symm.trans (mul_comm _ _)⟩

private theorem abs_sub_le_of_interior_derivative {lo hi C : ℝ} {f q : ℝ → ℝ}
    (hc : ContinuousOn f (Icc lo hi))
    (hd : ∀ t ∈ Ioo lo hi, HasDerivAt f (q t) t)
    (hC : ∀ t ∈ Ioo lo hi, |q t| ≤ C) {u v : ℝ}
    (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) :
    |f u - f v| ≤ C * |u - v| := by
  have hordered (u v : ℝ) (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) (huv : u ≤ v) :
      |f v - f u| ≤ C * |v - u| := by
    rcases lt_or_eq_of_le huv with huv | rfl
    · have hsub : Icc u v ⊆ Icc lo hi := Icc_subset_Icc hu.1 hv.2
      have hsub' : Ioo u v ⊆ Ioo lo hi := Ioo_subset_Ioo hu.1 hv.2
      obtain ⟨w, hw, hw'⟩ := derivative_slope huv (hc.mono hsub) (fun t ht => hd t (hsub' ht))
      rw [hw', abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC w (hsub' hw)) (abs_nonneg _)
    · simp
  rcases le_total u v with h | h
  · rw [abs_sub_comm (f u), abs_sub_comm u]
    exact hordered u v hu hv h
  · exact hordered v u hv hu h

/-- Quantitative comparison on the same calendar interval and terminal
target. The in-cell loss is proportional to the physical mesh, and the
derivative discrepancy is paid after backward propagation. -/
theorem cut_variance_error_of_profile (W : Cut F)
    (X : ℝ → ℝ) (f Df : ℝ → Fin 2 → ℝ)
    {rmax Y Dcap G b C L η : ℝ} (hcontact : 0 < W.contactLength)
    (hrmax : W.mesh.rate ≤ rmax) (hY : 0 ≤ Y) (hDcap : 0 ≤ Dcap)
    (hG : 0 ≤ G) (hb : 0 < b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hcount : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y)
    (hDcap' : ∀ j < W.steps, ∀ i, |W.derivative j i| ≤ Dcap)
    (hflow : ∀ t ∈ Icc W.startDate (cutDate W W.steps), W.flow t = X t)
    (hdrift : ∀ t ∈ Icc W.startDate (cutDate W W.steps), W.drift (X t) = f (X t))
    (href : ∀ j ≤ W.steps, W.reference j 0 = X (cutDate W j))
    (hXcont : ContinuousOn X (Icc W.startDate (cutDate W W.steps)))
    (hXderiv : ∀ t ∈ Ioo W.startDate (cutDate W W.steps), HasDerivAt X (f (X t) 0) t)
    (hXrange : X (cutDate W W.steps) ∈ Icc (0 : ℝ) 2)
    (hf : ∀ t ∈ Icc W.startDate (cutDate W W.steps), ∀ i,
      HasDerivAt (fun z => f z i) (Df (X t) i) (X t) ∧ |f (X t) i| ≤ G ∧ |Df (X t) i| ≤ G)
    (hfloor : ∀ t ∈ Icc W.startDate (cutDate W W.steps), b ≤ |f (X t) 0|)
    (hDlip : ∀ u ∈ Icc W.startDate (cutDate W W.steps), ∀ v ∈ Icc W.startDate (cutDate W W.steps),
      ∀ i, |Df (X u) i - Df (X v) i| ≤ G * |X u - X v|)
    (hS : ∀ t ∈ Icc W.startDate (cutDate W W.steps), ∀ i k, |W.covariance (X t) i k| ≤ C)
    (hSlip : ∀ u ∈ Icc W.startDate (cutDate W W.steps), ∀ v ∈ Icc W.startDate (cutDate W W.steps),
      ∀ i k, |W.covariance (X u) i k - W.covariance (X v) i k| ≤ L * |X u - X v|)
    (hderivative : ∀ j < W.steps, ∀ i, |W.derivative j i - Df (X (cutDate W j)) i| ≤ η) :
    let A := W.contactLength / W.radius ^ 2
    let P := (4 * rmax * G + 2 * G) / b + 1
    let T := Real.exp (Y * Dcap) * (4 * rmax + 1)
    let Krow := (T + P) * C * (Real.exp (Y * Dcap) * (Y * P))
    let Kcell := P ^ 2 * (L * G) + (P + P) * (P * G) * C
    |(∑ j ∈ Finset.range W.steps, W.varianceStep j) - W.variance| ≤
      Y * (Krow * (2 * G ^ 2 + 1) + Kcell) * (A + η) := by
  let A := W.contactLength / W.radius ^ 2
  let date := cutDate W
  let n := W.steps
  let I := Icc W.startDate (date n)
  let z := X (date n)
  let ℓ := terminalScoreRow W.mesh z
  let p (t : ℝ) := continuousScoreRow f ℓ z (X t)
  let S (t : ℝ) := W.covariance (X t)
  let P := (4 * rmax * G + 2 * G) / b + 1
  let T := Real.exp (Y * Dcap) * (4 * rmax + 1)
  let Krow := (T + P) * C * (Real.exp (Y * Dcap) * (Y * P))
  let Kcell := P ^ 2 * (L * G) + (P + P) * (P * G) * C
  have hA : 0 < A := div_pos hcontact (sq_pos_of_pos W.radius_pos)
  have hr₀ := W.mesh.allowed.2.2.2.2.1.1.le
  have hrmax₀ := hr₀.trans hrmax
  have hP : 0 ≤ P := by unfold P; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hmono : Monotone date := gridDate_monotone W.startDate hA.le
  have hzero : date 0 = W.startDate := by simp [date, cutDate, gridDate]
  have htotal : W.startDate ≤ date n := hzero ▸ hmono (Nat.zero_le n)
  have hdate {j : ℕ} (hj : j ≤ n) : date j ∈ I :=
    ⟨hzero ▸ hmono (Nat.zero_le j), hmono hj⟩
  have hnmem := hdate (le_refl n)
  have hstep (j : ℕ) : date (j + 1) - date j = A := gridDate_step W.startDate A j
  have hterminal : terminalScoreRow W.mesh (W.reference n 0) = ℓ := by rw [href n le_rfl]
  have hnone (t : ℝ) (ht : t ∈ I) : f (X t) 0 ≠ 0 := by
    intro h
    have hh := hfloor t ht
    rw [h, abs_zero] at hh
    exact hb.not_ge hh
  have hpterminal : p (date n) = ℓ := continuousScoreRow_terminal f ℓ z (hnone _ hnmem)
  have hℓ₁ : ℓ 1 = 1 := rfl
  have hℓ₀ : |ℓ 0| ≤ 4 * rmax := by
    change |-2 * W.mesh.rate * z| ≤ _
    rw [show -2 * W.mesh.rate * z = -(2 * (W.mesh.rate * z)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr₀ hXrange.1))]
    have h := mul_le_mul hrmax hXrange.2 hXrange.1 hrmax₀
    linarith only [h]
  have hpbound (t : ℝ) (ht : t ∈ I) : rowNorm (p t) ≤ P := by
    have hu : |f z 0| ≤ G := (hf _ hnmem 0).2.1
    have hv : |f z 1| ≤ G := (hf _ hnmem 1).2.1
    have hw : |f (X t) 1| ≤ G := (hf _ ht 1).2.1
    change |(ℓ 0 * f z 0 + ℓ 1 * (f z 1 - f (X t) 1)) / f (X t) 0| + |ℓ 1| ≤ _
    rw [hℓ₁, abs_one, one_mul, abs_div]
    have hnum : |ℓ 0 * f z 0 + (f z 1 - f (X t) 1)| ≤ 4 * rmax * G + 2 * G := calc
      _ ≤ |ℓ 0 * f z 0| + |f z 1 - f (X t) 1| := abs_add_le _ _
      _ ≤ (4 * rmax) * G + (G + G) := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hℓ₀ hu (abs_nonneg _) (by positivity))
          ((abs_sub _ _).trans (add_le_add hv hw))
      _ = _ := by ring
    exact add_le_add (div_le_div₀ (by positivity) hnum hb (hfloor t ht)) le_rfl
  have hrbound (j : ℕ) (hj : j < n) :
      rowNorm (backwardRow A W.derivative (terminalScoreRow W.mesh (W.reference n 0)) n (j + 1)) ≤ T := by
    have hc := backwardRow_norm_le hA.le hDcap W.derivative
      (terminalScoreRow W.mesh (W.reference n 0)) (Nat.succ_le_of_lt hj) hDcap'
    rw [hterminal] at hc ⊢
    refine hc.trans ?_
    have htime : ((n - (j + 1) : ℕ) : ℝ) * A ≤ Y :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hA.le).trans hcount
    have hterm : rowNorm ℓ ≤ 4 * rmax + 1 := by
      unfold rowNorm
      rw [hℓ₁, abs_one]
      exact add_le_add hℓ₀ le_rfl
    exact mul_le_mul (Real.exp_le_exp.mpr (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htime hDcap)) hterm (by unfold rowNorm; positivity) (by positivity)
  have hfcont (i : Fin 2) : ContinuousOn (fun t => f (X t) i) I :=
    fun t ht => (hf t ht i).1.continuousAt.comp_continuousWithinAt (hXcont t ht)
  have hpcont (i : Fin 2) : ContinuousOn (fun t => p t i) I := by
    by_cases hi : i = 0
    · have he : (fun t => p t i) = fun t => (ℓ 0 * f z 0 + ℓ 1 * (f z 1 - f (X t) 1)) / f (X t) 0 := by
        funext t
        simp [p, continuousScoreRow, hi]
      rw [he]
      apply ContinuousOn.div _ (hfcont 0) hnone
      exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub (hfcont 1)))
    · have he : (fun t => p t i) = fun _ : ℝ => ℓ 1 := by
        funext t
        simp [p, continuousScoreRow, hi]
      rw [he]
      exact continuousOn_const
  have hpderiv (t : ℝ) (ht : t ∈ Ioo W.startDate (date n)) :
      HasDerivAt (fun t => p t 0) (-rowPair (p t) (Df (X t))) t := by
    have ht' := Ioo_subset_Icc_self ht
    exact continuousScoreRow_hasDerivAt f ℓ (Df (X t)) z X t (hXderiv t ht)
      (fun i => (hf t ht' i).1) (hnone t ht')
  have hpL (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      rowNorm (p u - p v) ≤ P * G * |u - v| := by
    have h := abs_sub_le_of_interior_derivative (hpcont 0) hpderiv
      (fun t ht => by
        have ht' := Ioo_subset_Icc_self ht
        rw [abs_neg]
        exact (rowPair_abs_le _ _ fun i => (hf t ht' i).2.2).trans
          (mul_le_mul_of_nonneg_right (hpbound t ht') hG)) hu hv
    simpa only [rowNorm, Pi.sub_apply, p, continuousScoreRow_one, sub_self, abs_zero, add_zero] using h
  have hXL (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) : |X u - X v| ≤ G * |u - v| :=
    abs_sub_le_of_interior_derivative hXcont hXderiv (fun t ht => (hf t (Ioo_subset_Icc_self ht) 0).2.1) hu hv
  have hSL (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) (i k : Fin 2) :
      |S u i k - S v i k| ≤ (L * G) * |u - v| :=
    (hSlip u hu v hv i k).trans ((mul_le_mul_of_nonneg_left (hXL u hu v hv) hL).trans_eq (by ring))
  have hScont (i k : Fin 2) : ContinuousOn (fun t => S t i k) I := by
    let B : ℝ≥0 := ⟨L * G, mul_nonneg hL hG⟩
    have hh : LipschitzOnWith B (fun t => S t i k) I := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      rw [Real.dist_eq, Real.dist_eq]
      exact hSL u hu v hv i k
    exact hh.continuousOn
  have hInt : ContinuousOn (fun t => covarianceForm (p t) (S t)) I := by
    unfold covarianceForm covariancePair
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro k _
    exact ((hpcont i).mul (hScont i k)).mul (hpcont k)
  let e := P * (2 * G ^ 2 * A + η) * A
  have he : 0 ≤ e := by unfold e; positivity
  have hdefect (j : ℕ) (hj : j < n) :
      rowNorm (pullbackRow A (W.derivative j) (p (date (j + 1))) - p (date j)) ≤ e := by
    let u := date j
    let v := date (j + 1)
    have hgap : v - u = A := hstep j
    have huv : u < v := by linarith only [hgap, hA]
    have hu := hdate hj.le
    have hv := hdate (Nat.succ_le_of_lt hj)
    have hsub : Icc u v ⊆ I := Icc_subset_Icc hu.1 hv.2
    have hsub' : Ioo u v ⊆ Ioo W.startDate (date n) := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hslope⟩ := derivative_slope huv ((hpcont 0).mono hsub)
      (fun t ht => hpderiv t (hsub' ht))
    have hc' := hsub (Ioo_subset_Icc_self hc)
    have huc : |u - c| ≤ A := by rw [abs_of_nonpos (sub_nonpos.mpr hc.1.le)]; linarith only [hc.2, hgap]
    have hvc : |v - c| ≤ A := by rw [abs_of_nonneg (sub_nonneg.mpr hc.2.le)]; linarith only [hc.1, hgap]
    have hd (i : Fin 2) : |(W.derivative j - Df (X c)) i| ≤ η + G ^ 2 * A := by
      simp only [Pi.sub_apply]
      refine (abs_sub_le _ (Df (X u) i) _).trans (add_le_add (hderivative j hj i) ?_)
      exact (hDlip u hu c hc' i).trans ((mul_le_mul_of_nonneg_left
        ((hXL u hu c hc').trans (mul_le_mul_of_nonneg_left huc hG)) hG).trans_eq (by ring))
    have hpc : rowNorm (p v - p c) ≤ P * G * A :=
      (hpL v hv c hc').trans (mul_le_mul_of_nonneg_left hvc (mul_nonneg hP hG))
    have hpair : |rowPair (p v) (W.derivative j) - rowPair (p c) (Df (X c))| ≤
        P * (2 * G ^ 2 * A + η) := by
      rw [show rowPair (p v) (W.derivative j) - rowPair (p c) (Df (X c)) =
        rowPair (p v) (W.derivative j - Df (X c)) + rowPair (p v - p c) (Df (X c)) by
        simp only [rowPair, Pi.sub_apply]; ring]
      refine (abs_add_le _ _).trans ((add_le_add
        ((rowPair_abs_le _ _ hd).trans (mul_le_mul_of_nonneg_right (hpbound v hv) (by positivity)))
        ((rowPair_abs_le _ _ fun i => (hf c hc' i).2.2).trans (mul_le_mul_of_nonneg_right hpc hG))).trans_eq ?_)
      ring
    change |p v 0 + A * rowPair (p v) (W.derivative j) - p u 0| + |p v 1 - p u 1| ≤ e
    have h₁ : p v 1 = p u 1 := rfl
    rw [h₁, sub_self, abs_zero, add_zero,
      show p v 0 + A * rowPair (p v) (W.derivative j) - p u 0 =
        A * (rowPair (p v) (W.derivative j) - rowPair (p c) (Df (X c))) by
        rw [show p v 0 + A * rowPair (p v) (W.derivative j) - p u 0 =
          (p v 0 - p u 0) + A * rowPair (p v) (W.derivative j) by ring, hslope, hgap]
        ring, abs_mul, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left hpair hA.le).trans_eq (mul_comm _ _)
  let Er := Real.exp (Y * Dcap) * (Y * (P * (2 * G ^ 2 * A + η)))
  have hEr : ∀ j < n, rowNorm
      (backwardRow A W.derivative (terminalScoreRow W.mesh (W.reference n 0)) n (j + 1) -
        p (date (j + 1))) ≤ Er := by
    intro j hj
    have heuler := backwardRow_error_le hA.le hDcap he W.derivative (fun k => p (date k))
      (terminalScoreRow W.mesh (W.reference n 0)) (Nat.succ_le_of_lt hj) hDcap' hdefect
    rw [hterminal, hpterminal] at heuler
    rw [hterminal]
    have hd : rowNorm (ℓ - ℓ) = 0 := by rw [sub_self]; simp [rowNorm]
    rw [hd, zero_add] at heuler
    have htime : ((n - (j + 1) : ℕ) : ℝ) * A ≤ Y :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hA.le).trans hcount
    refine heuler.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (by positivity))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htime hDcap
    · unfold e
      rw [mul_comm (P * (2 * G ^ 2 * A + η)) A, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right htime (by positivity)
  have hcell (j : ℕ) (hj : j < n) (t : ℝ) (ht : t ∈ Icc (date j) (date (j + 1))) :
      rowNorm (p (date (j + 1)) - p t) ≤ P * G * A ∧
      ∀ i k, |S (date j) i k - S t i k| ≤ (L * G) * A := by
    have hl := hdate hj.le
    have hr := hdate (Nat.succ_le_of_lt hj)
    have ht' := Icc_subset_Icc hl.1 hr.2 ht
    refine ⟨(hpL _ hr t ht').trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP hG)), ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← hstep j]
      exact sub_le_sub_left ht.1 _
    · intro i k
      refine (hSL _ hl t ht' i k).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hG))
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub, ← hstep j]
      exact sub_le_sub_right ht.2 _
  have hvar : W.variance = continuousScoreVariance p S W.startDate (date n) := by
    unfold Cut.variance continuousScoreVariance
    apply intervalIntegral.integral_congr
    intro t ht
    change t ∈ uIcc W.startDate (date n) at ht
    rw [uIcc_of_le htotal] at ht
    have hti : t ∈ I := ht
    change covarianceForm (continuousScoreRow W.drift
      (terminalScoreRow W.mesh (W.flow (date n))) (W.flow (date n)) (W.flow t))
        (W.covariance (W.flow t)) = covarianceForm (p t) (S t)
    rw [hflow _ hnmem, hflow _ hti]
    have hf₀ := hdrift _ hnmem
    have hf₁ := hdrift _ hti
    simp only [p, S, ℓ, z]
    congr 1
    funext i
    simp only [continuousScoreRow, hf₀, hf₁]
  have hbound := scoreVarianceSteps_integral_error W.mesh n W.radius_pos hcontact.le hT hP hC
    (Es := 0) (Er := Er) (Wr := P * G * A) (Ws := L * G * A)
    le_rfl (by positivity) W.reference W.derivative W.covariance p S
    hrbound hpbound hS hEr (fun j hj i k => by
      change |W.covariance (W.reference j 0) i k - W.covariance (X (date j)) i k| ≤ 0
      rw [href j hj.le, sub_self, abs_zero]) hcell hInt
  change |_ - continuousScoreVariance p S W.startDate (date n)| ≤ _ at hbound
  rw [← hvar] at hbound
  change |(∑ j ∈ Finset.range n, W.varianceStep j) - W.variance| ≤
    Y * (Krow * (2 * G ^ 2 + 1) + Kcell) * (A + η)
  refine hbound.trans ?_
  have hnonneg : 0 ≤ Krow * (2 * G ^ 2 * A + η) + Kcell * A := by
    unfold Krow Kcell
    positivity
  calc
    _ = (n : ℝ) * A * (Krow * (2 * G ^ 2 * A + η) + Kcell * A) := by unfold Er Krow Kcell; ring
    _ ≤ Y * (Krow * (2 * G ^ 2 * A + η) + Kcell * A) := mul_le_mul_of_nonneg_right hcount hnonneg
    _ ≤ Y * (Krow * ((2 * G ^ 2 + 1) * (A + η)) + Kcell * (A + η)) := by
      apply mul_le_mul_of_nonneg_left _ hY
      have hc : 2 * G ^ 2 * A + η ≤ (2 * G ^ 2 + 1) * (A + η) := by
        nlinarith only [hA, mul_nonneg (sq_nonneg G) hη]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (by unfold Krow; positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) (by unfold Kcell; positivity))
    _ = _ := by ring

end QG.Scalar.Microscopic.PhysicalVarianceQuadrature

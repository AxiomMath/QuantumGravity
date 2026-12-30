import QG.Scalar.Geometry.Flow.CutStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCoercive
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordGrowth

/-! Higher energy growth using only prices along the solved trajectory. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_nonneg)
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem orbit_higher_word {m : ℕ} (hm : 6 ≤ m) {D P V : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → (∀ b x, f (newtonTranslate b x) = f x) →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t : ℝ}, t ∈ Icc (-T) T → xNorm (m - 1) (y t) ≤ P →
      X 2 (grad (y t)) → newtonPoint (grad (y t)) =
        newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      ‖newtonPoint (vectorField (grad (y t)))‖ ≤ V →
      ∀ {A B : ℝ}, NewtonKernelJets 0 (newtonPoint (y t)) f A B 1 →
      NewtonKernelJets m (newtonPoint (y t)) f A B D →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
        ∃ d, HasDerivAt (fun s => newtonWordEnergy f a (y s)) d t ∧
          |d| ≤ C * xNorm m (y t) ^ 2 := by
  obtain ⟨K, hK, hTame⟩ := newton_tame_remainder hm
  let KR := K * D * (max 1 P) ^ (m + 1) * P
  let C := 1 + D * V + 6 * KR
  have hKR : 0 ≤ KR := by dsimp only [KR]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro f hf hInvariant ρ T y z grad hSol t ht hPrev hGradX hGrad hSpeed A B h0 hM n hn a
  have hy : SmoothEnergy (y t) := (hSol.2 t ht).2.1
  have h1 := hM.lower (show 1 ≤ m by omega)
  have hMStrong : NewtonKernelJets m (trialStrongPoint (hy 2)) f A B D := by
    simpa only [newton_point_eq (hy 2)] using hM
  let g := grad (y t) - y t
  have hg₂ : X 2 g := x_sub hGradX (hy 2)
  have hgRep : trialStrongPoint hg₂ = newtonGradient f (trialStrongPoint (hy 2)) := by
    rw [← newton_point_eq hg₂]
    change newtonPoint (grad (y t) - y t) = _
    rw [newton_point_sub hGradX (hy 2), hGrad, add_sub_cancel_left, newton_point_eq (hy 2)]
  have hg : SmoothEnergy g :=
    newton_gradient_smooth_energy hf hM.gradient.smooth hInvariant hy hg₂ hgRep
  have hGradEq : y t + g = grad (y t) := by dsimp only [g]; abel
  let w := spatialWord a (y t)
  let u := spatialWord a g
  have hw : SmoothEnergy w := smooth_spatialWord hy a
  have hu : SmoothEnergy u := smooth_spatialWord hg a
  obtain ⟨l, hl, hlRep⟩ := newton_linearization_smooth_rep hf hM.gradient.smooth hInvariant hy hw
  have hlPoint : newtonPoint l =
      fderiv ℝ (newtonGradient f) (newtonPoint (y t)) (newtonPoint w) := by
    rw [newton_point_eq (hl 2), newton_point_eq (hy 2), newton_point_eq (hw 2)]
    exact hlRep
  have hWordGrad : spatialWord a (grad (y t)) = w + u := by
    rw [← hGradEq, spatialWord_add]
  have hxDeriv : HasDerivAt (fun s => newtonPoint (y s))
      (newtonPoint (vectorField (grad (y t)))) t :=
    newton_point_derivative (solves_coordinates_hasDerivAt hSol 2 t ht)
  have hwDeriv : HasDerivAt (fun s => newtonPoint (spatialWord a (y s)))
      (newtonPoint (vectorField (w + u))) t := by
    apply newton_point_derivative
    rw [← hWordGrad, ← spatialWord_vectorField]
    exact solves_spatialWord_hasDerivAt hSol ht a 2
  have hCancel := newton_word_cancellation hw hu hl
  rw [hlPoint] at hCancel
  obtain ⟨d, hd, hBound⟩ := newton_word_derivative hxDeriv hwDeriv hf h0 h1 hCancel
  refine ⟨d, hd, ?_⟩
  have hLower := xNorm_nonneg (m - 1) (y t)
  have hHigh := xNorm_nonneg m (y t)
  have hW : weakNorm (newtonPoint w) ≤ xNorm m (y t) := by
    rw [newton_point_eq (hw 2), weakNorm_physical]
    exact spatialWord_norm_le hy hn a
  have hRem : weakNorm (newtonPoint (vectorField (u - l))) ≤ KR * xNorm m (y t) := by
    have hDiff : SmoothEnergy (u - l) := fun k => x_sub (hu k) (hl k)
    rw [newton_point_eq ((newton_vector_smooth hDiff) 2), weakNorm_physical]
    refine (hTame hf hInvariant hy hMStrong hg hl hgRep hn a hlRep).trans ?_
    have hPow := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 _))
      (max_le_max le_rfl hPrev) (m + 1)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hPow (mul_nonneg hK.le hD))
        hPrev hLower (by positivity)) hHigh
  calc
    |d| ≤ _ := hBound
    _ ≤ D * V * xNorm m (y t) ^ 2 + 6 * xNorm m (y t) * (KR * xNorm m (y t)) :=
      add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hSpeed hD) (pow_le_pow_left₀ (weakNorm_nonneg _) hW 2)
          (sq_nonneg _) (mul_nonneg hD hV))
        (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) hRem
          (weakNorm_nonneg _) (by positivity))
    _ = (D * V + 6 * KR) * xNorm m (y t) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)

private theorem orbit_higher_sobolev {m : ℕ} (hm : 6 ≤ m) {D P V : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → (∀ b x, f (newtonTranslate b x) = f x) →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t : ℝ}, t ∈ Icc (-T) T → xNorm (m - 1) (y t) ≤ P →
      X 2 (grad (y t)) → newtonPoint (grad (y t)) =
        newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      ‖newtonPoint (vectorField (grad (y t)))‖ ≤ V →
      ∀ {A B : ℝ}, NewtonKernelJets 0 (newtonPoint (y t)) f A B 1 →
      NewtonKernelJets m (newtonPoint (y t)) f A B D →
      ∃ d, HasDerivAt (fun s => newtonSobolevEnergy f m (y s)) d t ∧
        |d| ≤ C * xNorm m (y t) ^ 2 := by
  classical
  obtain ⟨K, hK, hWord⟩ := orbit_higher_word hm hD hP hV
  let count := ∑ n ∈ Finset.range (m + 1), (Fintype.card (Fin n → Axis) : ℝ)
  have hCount : 0 ≤ count := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(count + 1) * K, mul_pos (add_pos_of_nonneg_of_pos hCount zero_lt_one) hK, ?_⟩
  intro f hf hInvariant ρ T y z grad hSol t ht hPrev hX hGrad hSpeed A B h0 hM
  let xSq := xNorm m (y t) ^ 2
  have hWordAt (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :=
    hWord hf hInvariant hSol ht hPrev hX hGrad hSpeed h0 hM hn a
  let d (n : ℕ) (a : Fin n → Axis) : ℝ := if hn : n ≤ m then (hWordAt n hn a).choose else 0
  have hd (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) :
      HasDerivAt (fun s => newtonWordEnergy f a (y s)) (d n a) t ∧ |d n a| ≤ K * xSq := by
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simpa only [d, dite_eq_left hn', xSq] using (hWordAt n hn' a).choose_spec
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, d n a, ?_, ?_⟩
  · unfold newtonSobolevEnergy
    exact HasDerivAt.fun_sum fun n hn => HasDerivAt.fun_sum fun a _ => (hd n hn a).1
  · calc
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, |d n a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun n _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, K * xSq :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => (hd n hn a).2
      _ = count * (K * xSq) := by simp [count, Finset.sum_mul]
      _ ≤ _ := by
        change _ ≤ (count + 1) * K * xSq
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hK.le (sq_nonneg _))

/-- A uniform bound at order `m - 1` propagates the initial order-`m`
bound using pointwise Hessian prices and speed on the signed interval. -/
theorem orbit_higher_growth {m : ℕ} (hm : 6 ≤ m) {D P U τ V : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hU : 0 ≤ U) (hτ : 0 ≤ τ) (hV : 0 ≤ V) :
    ∃ B > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → (∀ b x, f (newtonTranslate b x) = f x) →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      T ≤ τ → xNorm m (y 0) ≤ U →
      (∀ t, |t| ≤ T → xNorm (m - 1) (y t) ≤ P ∧ X 2 (grad (y t)) ∧
        newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) ∧
        ‖newtonPoint (vectorField (grad (y t)))‖ ≤ V ∧
        ∃ A B, NewtonKernelJets 0 (newtonPoint (y t)) f A B 1 ∧
          NewtonKernelJets m (newtonPoint (y t)) f A B D) →
      ∀ t, |t| ≤ T → xNorm m (y t) ≤ B := by
  obtain ⟨Q, hQ, hGrowth⟩ := orbit_higher_sobolev hm hD hP hV
  obtain ⟨A, hA, hCoerce⟩ := newton_sobolev_coercive m
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let Λ := Q * A
  have hΛ : 0 ≤ Λ := mul_nonneg hQ.le hApos.le
  let F := Real.exp (((1 + Λ) * τ) / 2)
  have hF₀ : 0 ≤ F := zero_le_one.trans (Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg (add_nonneg zero_le_one hΛ) hτ) zero_le_two))
  have hF₂ : F ^ 2 = Real.exp ((1 + Λ) * τ) := by
    rw [show F = Real.exp (((1 + Λ) * τ) / 2) from rfl, pow_two, ← Real.exp_add]
    congr 1
    ring
  let B := 1 + A * U * F
  have hAUF : 0 ≤ A * U * F := mul_nonneg (mul_nonneg hApos.le hU) hF₀
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one hAUF, ?_⟩
  intro f hf hInvariant ρ T y z grad hSol hTime hInit hData t ht
  let energy (s : ℝ) := newtonSobolevEnergy f m (y s)
  have hEcmp (s : ℝ) (hs : s ∈ Icc (-T) T) :
      xNorm m (y s) ^ 2 ≤ A * energy s ∧ energy s ≤ A * xNorm m (y s) ^ 2 := by
    obtain ⟨_, _, _, _, _, _, h0, _⟩ := hData s (abs_le.mpr hs)
    exact hCoerce (hSol.2 s hs).2.1 h0
  have hE₀ (s : ℝ) (hs : s ∈ Icc (-T) T) : 0 ≤ energy s :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hEcmp s hs).1) hApos
  have hDer (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt energy (deriv energy s) s ∧ |deriv energy s| ≤ Λ * energy s := by
    obtain ⟨hp, hx, hg, hSpeed, _, _, h0, hM⟩ := hData s (abs_le.mpr hs)
    obtain ⟨d, hd, hdBound⟩ := hGrowth hf hInvariant hSol hs hp hx hg hSpeed h0 hM
    have hEq : deriv energy s = d := hd.deriv
    refine ⟨hEq.symm ▸ hd, ?_⟩
    rw [hEq]
    exact hdBound.trans ((mul_le_mul_of_nonneg_left (hEcmp s hs).1 hQ.le).trans_eq
      (mul_assoc Q A (energy s)).symm)
  have hGr := gronwall_with_error_two_sided hΛ (le_refl (0 : ℝ)) hE₀
    (fun s hs => (hDer s hs).1) (fun s hs => by simpa only [add_zero] using (hDer s hs).2) ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hInitE : energy 0 ≤ A * U ^ 2 :=
    (hEcmp 0 hzero).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (xNorm_nonneg _ _) hInit 2) hApos.le)
  have hExp : Real.exp ((1 + Λ) * |t|) ≤ F ^ 2 := by
    rw [hF₂]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hTime) (by positivity))
  have hEt : energy t ≤ A * U ^ 2 * F ^ 2 :=
    (by simpa only [add_zero] using hGr :
      energy t ≤ energy 0 * Real.exp ((1 + Λ) * |t|)).trans
      (mul_le_mul hInitE hExp (Real.exp_pos _).le (mul_nonneg hApos.le (sq_nonneg _)))
  have hSquare : xNorm m (y t) ^ 2 ≤ (A * U * F) ^ 2 := calc
    _ ≤ A * energy t := (hEcmp t (abs_le.mp ht)).1
    _ ≤ A * (A * U ^ 2 * F ^ 2) := mul_le_mul_of_nonneg_left hEt hApos.le
    _ = _ := by ring
  exact ((sq_le_sq₀ (xNorm_nonneg _ _) hAUF).mp hSquare).trans
    (le_add_of_nonneg_left zero_le_one)

end QG.Scalar.Dynamics.Einstein

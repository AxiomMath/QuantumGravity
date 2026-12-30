import QG.Scalar.Geometry.Flow.WordDynamics
import QG.Scalar.Geometry.Dirichlet.WeakJets

/-! Uniform growth of the sum of reduced Hessian forms for the projected
Einstein flow. The Hessian contribution cancels in each word velocity,
leaving only the derivative of the Hessian and the word remainder. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000

variable {c : Constants} {B : StationaryEnergy c}

private theorem cut_vector_split (N : ℕ) (u s : Amp) :
    vectorField (energyCutoff N u) =
      vectorField (energyCutoff N s) + vectorField (energyCutoff N (u - s)) := by
  classical
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;>
    simp only [energyCutoff, hk, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
      vectorField, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] <;> ring

private theorem pair_cut_vector_remainder (N : ℕ) {u s : Amp} (hu : X 2 u) (hs : X 2 s) :
    (pairAmp s (vectorField (energyCutoff N u))).re =
      (pairAmp s (vectorField (energyCutoff N (u - s)))).re := by
  rw [cut_vector_split N u s,
    pair_add_right (amplitude_norm_of_X (cutJ_X N hs)).1
      (amplitude_norm_of_X (cutJ_X N (x_sub hu hs))).1 (amplitude_norm_of_X hs).1,
    Complex.add_re, pairAmp_cutJ_self, zero_add]

private theorem hessian_derivative_jet (G : PhaseGradient B) {y v w : Amp}
    (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 y)
        (coordinates 2 v) (coordinates 2 w) (coordinates 2 w) =
      2 * (pairAmp (G.jet y (Fin.snoc (fun _ : Fin 1 => v) w)) w).re := by
  let u : Fin 2 → Amp := Fin.snoc (fun _ : Fin 1 => v) w
  have hu (i : Fin 2) : X 2 (u i) :=
    Fin.lastCases (by simpa only [u, Fin.snoc_last] using hw)
      (fun j => by simpa only [u, Fin.snoc_castSucc] using hv) i
  have h := G.jet_pair hy hu hw
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] at h
  rw [show coordinates 2 ∘ u = Fin.snoc (fun _ : Fin 1 => coordinates 2 v) (coordinates 2 w) by
    simp only [u, Fin.comp_snoc]
    rfl,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, iteratedFDeriv_one_apply] at h
  exact h

private theorem hessian_derivative_bound (G : PhaseGradient B) {y v w : Amp}
    (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 y)
      (coordinates 2 v) (coordinates 2 w) (coordinates 2 w)| ≤
      2 * ‖iteratedFDeriv ℝ 2 (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        ‖coordinates 2 v‖ * normAmp w ^ 2 := by
  rw [hessian_derivative_jet G hy hv hw, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  let u : Fin 1 → Amp := fun _ => v
  have hwp := amplitude_norm_of_X hw
  have hj := G.jet_weak_last hy (u := u) (fun _ => hv) hw
  simp only [Fin.prod_univ_one, u] at hj
  have hjp := (amplitude_norm_of_X (G.jet_X y (Fin.snoc u w))).1
  have hpair := (Complex.abs_re_le_norm _).trans (pair_bound hjp hwp.1)
  calc
    _ ≤ 2 * ((‖iteratedFDeriv ℝ 2 (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        ‖coordinates 2 v‖ * normAmp w) * normAmp w) :=
      mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _))) zero_le_two
    _ = _ := by ring

/-- The derivative of one word's reduced Hessian form. The two terms in
which the word is differentiated combine, and the principal term vanishes
by skewness of the projected Hamiltonian multiplier. -/
theorem PhaseGradient.wordEnergy_hasDerivAt (G : PhaseGradient B) {s T : ℝ} {N n : ℕ}
    {y : Amp} {f : ℝ → Amp} (hs : s ≤ G.radius)
    (hf : solves s (fun z => energyCutoff N (G.grad z)) y f T)
    {t : ℝ} (ht : t ∈ Icc (-T) T) (a : Fin n → Axis) :
    let z := f t
    let w := spatialWord a z
    let v := vectorField (energyCutoff N (G.grad z))
    let R := vectorField (energyCutoff N (G.wordRemainder a z))
    HasDerivAt (fun u => B.wordEnergy a (f u))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 z)
        (coordinates 2 v) (coordinates 2 w) (coordinates 2 w) +
        4 * (pairAmp (G.linearization z w) R).re) t := by
  dsimp only
  let z := f t
  let w := spatialWord a z
  let v := vectorField (energyCutoff N (G.grad z))
  let dz := spatialWord a (G.grad z)
  let dw := vectorField (energyCutoff N dz)
  let S := G.linearization z w
  let R := vectorField (energyCutoff N (G.wordRemainder a z))
  let H := fderiv ℝ (fderiv ℝ B.e)
  have hz : inBall G.radius z := ⟨(hf.2 t ht).1.1, (hf.2 t ht).1.2.trans_le hs⟩
  have hzS := (hf.2 t ht).2.1
  have hw : X 2 w := (spatialWord_bound 2 a (hzS (2+n))).1
  have hdz : X 2 dz := (G.grad_spatialWord hz hzS a).1
  have hdw : X 2 dw := cutJ_X N hdz
  have hS : X 2 S := G.linearization_X _ _
  have hv : HasDerivAt (fun u => coordinates 2 (f u)) (coordinates 2 v) t :=
    solves_coordinates_hasDerivAt hf 2 t ht
  have hW : HasDerivAt (fun u => coordinates 2 (spatialWord a (f u))) (coordinates 2 dw) t :=
    cutSolves_spatialWord_hasDerivAt G hf ht a
  have hH : HasDerivAt (H ∘ fun u => coordinates 2 (f u))
      (fderiv ℝ H (coordinates 2 z) (coordinates 2 v)) t :=
    (G.energy_analytic hz).fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv
  have hp : (pairAmp S dw).re = (pairAmp S R).re := pair_cut_vector_remainder N hdz hS
  have hsum :
      H (coordinates 2 z) (coordinates 2 dw) (coordinates 2 w) +
        H (coordinates 2 z) (coordinates 2 w) (coordinates 2 dw) = 4 * (pairAmp S R).re := by
    rw [show H = fderiv ℝ (fderiv ℝ B.e) from rfl,
      G.hessian_eq hz hdw hw, G.hessian_eq hz hw hdw, G.symmetric hz hdw hw]
    change 2 * (pairAmp S dw).re + 2 * (pairAmp S dw).re = _
    rw [hp]
    ring
  refine ((hH.clm_apply hW).clm_apply hW).congr_deriv ?_
  change ((fderiv ℝ H (coordinates 2 z) (coordinates 2 v) (coordinates 2 w) +
      H (coordinates 2 z) (coordinates 2 dw)) (coordinates 2 w)) +
      H (coordinates 2 z) (coordinates 2 w) (coordinates 2 dw) =
    fderiv ℝ H (coordinates 2 z) (coordinates 2 v) (coordinates 2 w) (coordinates 2 w) +
      4 * (pairAmp S R).re
  rw [add_apply, add_assoc, hsum]

private theorem normAmp_add_bound {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    normAmp (u + v) ≤ normAmp u + normAmp v := by
  rw [← ampLp_norm (amplitude_add hu hv), ampLp_add hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
  exact norm_add_le _ _

/-- Uniform single-word growth. The word length enters only through the
norm of the word and the norm of its projected remainder. -/
theorem PhaseGradient.word_growth (G : PhaseGradient B) :
    ∃ r > 0, r ≤ G.radius ∧ ∃ C > 0, ∀ {s T : ℝ} {N n : ℕ} {y : Amp} {f : ℝ → Amp},
      s ≤ r → solves s (fun z => energyCutoff N (G.grad z)) y f T → ∀ t, |t| ≤ T →
      ∀ a : Fin n → Axis, ∃ d, HasDerivAt (fun u => B.wordEnergy a (f u)) d t ∧
        |d| ≤ C * (xNorm 3 (f t) * normAmp (spatialWord a (f t)) ^ 2 +
          normAmp (vectorField (energyCutoff N (G.wordRemainder a (f t)))) *
            normAmp (spatialWord a (f t))) := by
  obtain ⟨rS, hrS, hrSG, Cspeed, hCspeed, hspeed⟩ := G.hamiltonian_speed
  obtain ⟨rJ, hrJ, hrJG, Cjet, hCjet, hjet⟩ := G.jet_bounds 2
  obtain ⟨rW, hrW, hrWG, K, hK, hweak⟩ := G.weak_bound
  let r := min rS (min rJ (min rW (1 / K)))
  have hr : 0 < r := lt_min hrS (lt_min hrJ (lt_min hrW (one_div_pos.mpr hK)))
  have hrS' : r ≤ rS := min_le_left _ _
  have hrJ' : r ≤ rJ := (min_le_right _ _).trans (min_le_left _ _)
  have hrW' : r ≤ rW := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : r ≤ 1 / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrG : r ≤ G.radius := hrS'.trans hrSG
  let C := 2 * Cjet * Cspeed + 8
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r, hr, hrG, C, hC, ?_⟩
  intro s T N n y f hs hf t ht a
  have htt := abs_le.mp ht
  let z := f t
  let w := spatialWord a z
  let S := G.linearization z w
  let v := vectorField (energyCutoff N (G.grad z))
  let R := vectorField (energyCutoff N (G.wordRemainder a z))
  have hzS := (hf.2 t htt).2.1
  have hzs : inBall s z := (hf.2 t htt).1
  have hball {r' : ℝ} (hh : r ≤ r') : inBall r' z := ⟨hzs.1, hzs.2.trans_le (hs.trans hh)⟩
  have hw : X 2 w := (spatialWord_bound 2 a (hzS (2+n))).1
  have hS : X 2 S := G.linearization_X _ _
  have hv : X 2 v := cutJ_X N (G.grad_X z)
  have hR : X 2 R := cutJ_X N (x_sub (G.grad_spatialWord (hball hrG) hzS a).1 hS)
  have hvbound : ‖coordinates 2 v‖ ≤ Cspeed * xNorm 3 z := by
    have hsp := hspeed z (hball hrS') hzS
    have hcut : xNorm 2 v ≤ xNorm 2 (vectorField (G.grad z)) := by
      simpa only [v, energyCutoff_vectorField] using xNorm_cutoff_le N hsp.1
    exact (coordinates_norm_le_xNorm hv).trans (hcut.trans hsp.2)
  have hSw : normAmp S ≤ 2 * normAmp w := by
    have hnorm : K * xNorm 2 z ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hzs.2.le.trans (hs.trans hrK))
    have hleft := (amplitude_norm_of_X (x_sub hS hw)).1
    have hright := (amplitude_norm_of_X hw).1
    calc
      _ = normAmp ((S - w) + w) := by rw [sub_add_cancel]
      _ ≤ normAmp (S - w) + normAmp w := normAmp_add_bound hleft hright
      _ ≤ K * xNorm 2 z * normAmp w + normAmp w :=
        add_le_add (hweak z (hball hrW') w hw) le_rfl
      _ ≤ 2 * normAmp w := by
        rw [two_mul]
        exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) hnorm) le_rfl
  have hthird :
      |fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 z)
        (coordinates 2 v) (coordinates 2 w) (coordinates 2 w)| ≤
        (2 * Cjet * Cspeed) * (xNorm 3 z * normAmp w ^ 2) := by
    refine (hessian_derivative_bound G (hball hrG) hv hw).trans ?_
    calc
      _ ≤ (2 * Cjet * (Cspeed * xNorm 3 z)) * normAmp w ^ 2 := by
        gcongr
        exact hjet z (hball hrJ') 2 le_rfl
      _ = _ := by ring
  have hpair : |4 * (pairAmp S R).re| ≤ 8 * (normAmp R * normAmp w) := by
    have hP := (Complex.abs_re_le_norm _).trans
      (pair_bound (amplitude_norm_of_X hS).1 (amplitude_norm_of_X hR).1)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      _ ≤ 4 * ((2 * normAmp w) * normAmp R) :=
        mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_right hSw (Real.sqrt_nonneg _))) (by norm_num)
      _ = _ := by ring
  refine ⟨_, G.wordEnergy_hasDerivAt (hs.trans hrG) hf htt a, ?_⟩
  change |fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 z)
      (coordinates 2 v) (coordinates 2 w) (coordinates 2 w) + 4 * (pairAmp S R).re| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add hthird hpair).trans ?_)
  rw [mul_add]
  have hco₁ : 2 * Cjet * Cspeed ≤ C := le_add_of_nonneg_right (by norm_num)
  have hco₂ : 8 ≤ C := le_add_of_nonneg_left (by positivity)
  exact add_le_add
    (mul_le_mul_of_nonneg_right hco₁ (mul_nonneg (xNorm_nonneg _ _) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right hco₂ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem normAmp_word_le {n m : ℕ} {y : Amp} (hy : SmoothEnergy y) (hn : n ≤ m)
    (a : Fin n → Axis) : normAmp (spatialWord a y) ≤ xNorm m y := by
  have h₀ : xNorm 0 (spatialWord a y) = normAmp (spatialWord a y) := by
    have he : xWeight 0 (spatialWord a y) = spatialWord a y := by
      funext k
      simp [xWeight, weightedAmp]
    rw [xNorm, he]
  rw [← h₀]
  exact ((spatialWord_bound 0 a (by simpa only [zero_add] using hy n)).2).trans
    (by simpa only [zero_add] using (lower_X hn (hy m)).2)

/-- Growth of the Sobolev energy, uniform in the frequency cutoff, with a
single common bound for all projected word remainders at the stated time. -/
theorem PhaseGradient.sobolev_growth (G : PhaseGradient B) :
    ∃ r > 0, r ≤ G.radius ∧ ∀ m : ℕ, ∃ C > 0, ∀ {s T : ℝ} {N : ℕ} {y : Amp} {f : ℝ → Amp},
      s ≤ r → solves s (fun z => energyCutoff N (G.grad z)) y f T → ∀ t, |t| ≤ T →
      ∀ R : ℝ, 0 ≤ R →
        (∀ n ≤ m, ∀ a : Fin n → Axis,
          normAmp (vectorField (energyCutoff N (G.wordRemainder a (f t)))) ≤ R) →
        ∃ d, HasDerivAt (fun u => B.sobolevEnergy m (f u)) d t ∧
          |d| ≤ C * (xNorm 3 (f t) * xNorm m (f t) ^ 2 + R * xNorm m (f t)) := by
  obtain ⟨r, hr, hrG, K, hK, hword⟩ := G.word_growth
  refine ⟨r, hr, hrG, fun m => ?_⟩
  let M := ∑ n ∈ Finset.range (m + 1), (Fintype.card (Fin n → Axis) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(M + 1) * K, mul_pos (by linarith) hK, ?_⟩
  intro s T N y f hs hf t ht R hR hrem
  have hS := (hf.2 t (abs_le.mp ht)).2.1
  have hex (n : ℕ) (a : Fin n → Axis) := hword hs hf t ht a
  choose d hd hb using hex
  let A := xNorm 3 (f t) * xNorm m (f t) ^ 2 + R * xNorm m (f t)
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (xNorm_nonneg _ _) (sq_nonneg _))
    (mul_nonneg hR (xNorm_nonneg _ _))
  have hdb (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) : |d n a| ≤ K * A := by
    have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hw := normAmp_word_le hS hn' a
    exact (hb n a).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2) (xNorm_nonneg _ _))
      (mul_le_mul (hrem n hn' a) hw (Real.sqrt_nonneg _) hR)) hK.le)
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, d n a, ?_, ?_⟩
  · unfold StationaryEnergy.sobolevEnergy
    exact HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun a _ => hd n a
  · change |∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, d n a| ≤ ((M + 1) * K) * A
    calc
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, |d n a| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun n _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, K * A :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => hdb n hn a
      _ = M * (K * A) := by simp [M, Finset.sum_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hK.le hA)

end QG.Scalar.Geometry.Dirichlet

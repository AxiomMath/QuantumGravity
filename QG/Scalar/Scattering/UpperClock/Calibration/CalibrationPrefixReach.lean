import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationExterior
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationWindowBounds
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Energy and count reach of the bounded calibration prefixes on the
original Fock space. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel BoundedInteraction

variable {H : Hilbert}

local instance prefixReachNormedAlgebraRat : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

/-- The evolution stays in the exterior cut and in any cap that fixes
the input and the image of the generator on that exterior cut. -/
private theorem exponentialGroup_reach {A B P : Op H} (hs : IsSelfAdjoint A)
    (hComm : Commute A B) (hAct : ∀ u, P (A (B u)) = A (B u))
    (t : ℝ) (v : H.E) (hb : B v = v) (hp : P v = v) :
    P ((Group.exponentialGroup A hs).U t v) = (Group.exponentialGroup A hs).U t v := by
  let X : Op H := t • (Complex.I • A)
  let Q : Op H := (1 - P) * B
  have hB : Commute B (exp X) := ((hComm.symm.smul_right Complex.I).smul_right t).exp_right
  have hBv : B (exp X v) = exp X v := by
    have h := DFunLike.congr_fun hB.eq v
    change B (exp X v) = exp X (B v) at h
    simpa only [hb] using h
  have hQA : SemiconjBy Q A 0 := by
    change (1 - P) * B * A = 0 * Q
    rw [mul_assoc, ← hComm.eq, sub_mul, one_mul, zero_mul]
    exact sub_eq_zero.mpr (ContinuousLinearMap.ext fun u => (hAct u).symm)
  have hQX : SemiconjBy Q X 0 := by
    simpa only [X, smul_zero] using (hQA.smul_right Complex.I).smul_right t
  have hQexp : Q * exp X = Q := by
    simpa only [exp_zero, one_mul] using hQX.exp_right.eq
  have hz := DFunLike.congr_fun hQexp v
  change B (exp X v) - P (B (exp X v)) = B v - P (B v) at hz
  rw [hBv, hb, hp, sub_self] at hz
  exact (sub_eq_zero.mp hz).symm

variable {c : Constants} (x : Realized c)

private theorem exteriorCut_fixed {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ) (v : x.H.E)
    (hv : ∀ n, ∀ᵐ k ∂volume, k ∉ exterior f b n → x.F.wave n v k = 0) :
    exteriorCut x hf b v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [exteriorCut_wave x hf b n v, hv n] with k hcut hzero
  by_cases hk : k ∈ exterior f b n
  · simpa only [ite_eq_left hk] using hcut
  · simpa only [ite_eq_right hk, hzero hk] using hcut

private theorem prefix_exterior_wave_zero (D : ℕ) (A : Op x.H)
    (hw : ∀ (v : x.H.E) n, ∀ᵐ k ∂volume,
      (∀ d ≤ D, k ∉ window c d n) → x.F.wave n (A v) k = 0)
    {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ)
    (hc : Commute A (exteriorCut x hf b)) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, (∀ d ≤ D, k ∈ window c d n → k ∉ exterior f b n) →
      x.F.wave n (A (exteriorCut x hf b v)) k = 0 := by
  have h := DFunLike.congr_fun hc.eq v
  change A (exteriorCut x hf b v) = exteriorCut x hf b (A v) at h
  filter_upwards [hw (exteriorCut x hf b v) n, exteriorCut_wave x hf b n (A v)]
    with k hWindow hCut hExcluded
  by_cases hk : k ∈ exterior f b n
  · exact hWindow fun d hd hdWindow => hExcluded d hd hdWindow hk
  · rw [h, hCut, ite_eq_right hk]

private theorem hardEnergy_le (c : Constants) (k : Space3) : hardEnergy c k ≤ c.hbar * ‖k‖ := by
  unfold hardEnergy
  split
  · rfl
  · exact mul_nonneg c.quantum.le (norm_nonneg _)

private theorem softCount_le (D : ℕ) (k : Space3) : softCount D k ≤ 1 := by
  unfold softCount
  split <;> norm_num

/-- A finite prefix whose changed legs preserve exterior hard energy
has the stated upper energy reach at every signed time. -/
theorem prefix_energy (D : ℕ) (A : Op x.H) (hs : IsSelfAdjoint A)
    (hw : ∀ (v : x.H.E) n, ∀ᵐ k ∂volume,
      (∀ d ≤ D, k ∉ window c d n) → x.F.wave n (A v) k = 0)
    (hE : ∀ b, Commute A (exteriorCut x (hardEnergy_measurable c) b))
    (t b : ℝ) (v : x.H.E) (hv : boundedEnergy x b v) :
    boundedEnergy x (b + ((2 : ℝ)^D)^3) ((Group.exponentialGroup A hs).U t v) := by
  let B := exteriorCut x (hardEnergy_measurable c) b
  have hInput : B v = v := by
    apply exteriorCut_fixed
    intro n
    filter_upwards [(boundedEnergy_iff b v).mp hv n] with k hk hOut
    apply hk
    apply lt_of_lt_of_le (lt_of_not_ge hOut)
    rw [Boson.freeTotal_time]
    exact Finset.sum_le_sum fun i _ => hardEnergy_le c (k i)
  have hAct (u : x.H.E) : boundedEnergy x (b + ((2 : ℝ)^D)^3) (A (B u)) := by
    apply (boundedEnergy_iff _ _).mpr
    intro n
    filter_upwards [prefix_exterior_wave_zero x D A hw (hardEnergy_measurable c) b (hE b) u n]
      with k hk hHigh
    exact hk fun d hd hWindow hExterior => (not_le_of_gt hHigh) (window_hardEnergy c hd hWindow hExterior)
  have hCap := boundedEnergy_mono (le_add_of_nonneg_right (by positivity : 0 ≤ ((2 : ℝ)^D)^3)) hv
  exact exponentialGroup_reach hs (hE b) hAct t v hInput hCap

/-- The exterior soft count is preserved, so the remaining occupied
legs contribute at most the displayed natural-number excess. -/
theorem prefix_count (D : ℕ) (A : Op x.H) (hs : IsSelfAdjoint A)
    (hw : ∀ (v : x.H.E) n, ∀ᵐ k ∂volume,
      (∀ d ≤ D, k ∉ window c d n) → x.F.wave n (A v) k = 0)
    (hN : ∀ b, Commute A (exteriorCut x (softCount_measurable (2*D)) b))
    (t : ℝ) (N : ℕ) (v : x.H.E) (hv : finiteCount x N v) :
    finiteCount x (N + ⌊((2 : ℝ)^D)^4 / c.hbar⌋₊) ((Group.exponentialGroup A hs).U t v) := by
  let B := exteriorCut x (softCount_measurable (2*D)) (N : ℝ)
  let C : ℝ := ((2 : ℝ)^D)^4 / c.hbar
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by positivity) c.quantum.le
  have hInput : B v = v := by
    apply exteriorCut_fixed
    intro n
    by_cases hn : n ≤ N
    · refine Eventually.of_forall fun k hOut => (hOut ?_).elim
      change (∑ i, softCount (2*D) (k i)) ≤ (N : ℝ)
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => softCount_le (2*D) (k i)
        _ = (n : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hn
    · exact ((finiteCount_iff N v).mp hv n (lt_of_not_ge hn)).mono fun _ h _ => h
  have hAct (u : x.H.E) : finiteCount x (N + ⌊C⌋₊) (A (B u)) := by
    apply (finiteCount_iff _ _).mpr
    intro n hn
    filter_upwards [prefix_exterior_wave_zero x D A hw (softCount_measurable (2*D))
      (N : ℝ) (hN (N : ℝ)) u n] with k hk
    apply hk
    intro d hd hWindow hExterior
    have hMax : n ≤ ⌊(N : ℝ) + C⌋₊ :=
      Nat.le_floor (window_softCount c hd hWindow hExterior)
    rw [add_comm (N : ℝ) C, Nat.floor_add_natCast hC, Nat.add_comm] at hMax
    exact (not_le_of_gt hn) hMax
  have hCap := finiteCount_mono (Nat.le_add_right N ⌊C⌋₊) hv
  exact exponentialGroup_reach hs (hN (N : ℝ)) hAct t v hInput hCap

end QG.Scalar.Scattering.ParticleCalibration

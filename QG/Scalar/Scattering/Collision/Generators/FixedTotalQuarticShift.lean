import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCorrectionLogCoeff
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit

/-! Exact shift and finite profile superposition of the quartic rest cut. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private restTrialPoint quarticRestWickCut from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private fixedTotalTrialQuarticBlock_sum from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private quarticWickTerm from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)

private theorem sum_sub_eq_weighted_sum {ι : Type*} (s : Finset ι) (a : ℕ → ℝ) (J : ℕ)
    {f g : ι → ℂ} {F G : ℕ → ι → ℂ}
    (he : ∀ z ∈ s, f z - g z = ∑ d ∈ Finset.range J, (a d : ℂ) * (F d z - G d z)) :
    (∑ z ∈ s, f z) - (∑ z ∈ s, g z) =
      ∑ d ∈ Finset.range J, (a d : ℂ) * ((∑ z ∈ s, F d z) - (∑ z ∈ s, G d z)) := by
  calc
    _ = ∑ z ∈ s, (f z - g z) := by rw [Finset.sum_sub_distrib]
    _ = ∑ z ∈ s, ∑ d ∈ Finset.range J, (a d : ℂ) * (F d z - G d z) := Finset.sum_congr rfl he
    _ = ∑ d ∈ Finset.range J, ∑ z ∈ s, (a d : ℂ) * (F d z - G d z) := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_sub_distrib, Finset.mul_sum]

private theorem mul_sub_eq_weighted_sum (D : ℂ) (a : ℕ → ℝ) (J : ℕ)
    {f g : ℂ} {F G : ℕ → ℂ}
    (he : f - g = ∑ d ∈ Finset.range J, (a d : ℂ) * (F d - G d)) :
    D * f - D * g = ∑ d ∈ Finset.range J, (a d : ℂ) * (D * F d - D * G d) := by
  rw [← mul_sub, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_sub]
  ring

private theorem trialPairCorrection_shiftedSum (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (J : ℕ) (h : ℝ)
    (he : ∀ y, Real.exp (y+h) * γ (Real.exp (y+h)) =
      ∑ d ∈ Finset.range J, a d * (Real.exp y * β d (Real.exp y)))
    (p q : Shell 2) (hp : total p ∈ futureCone) (hpq : total p = total q) (i j : Spins 2) (x : ℝ) :
    trialPairCorrection A c γ (Real.exp (logMassOfLogCollision c (x+h)) • p)
      (Real.exp (logMassOfLogCollision c (x+h)) • q) i j =
      ∑ d ∈ Finset.range J, (a d : ℂ) * trialPairCorrection A c (β d)
        (Real.exp (logMassOfLogCollision c x) • p) (Real.exp (logMassOfLogCollision c x) • q) i j := by
  simp only [trialPairCorrection_logMass_dilation A c _ p q hp hpq i j]
  by_cases hm : mixedPair i ∧ mixedPair j
  · simp only [ite_eq_left hm]
    rw [add_right_comm x h, he]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  · simp only [ite_eq_right hm, mul_zero, Finset.sum_const_zero]

private theorem ae_quarticCorrectionCoeff_shiftedSum (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (J : ℕ) (h : ℝ)
    (he : ∀ y, Real.exp (y+h) * γ (Real.exp (y+h)) =
      ∑ d ∈ Finset.range J, a d * (Real.exp y * β d (Real.exp y)))
    (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (x : ℝ) :
    ∀ᵐ z ∂μ n,
      fixedTotalQuarticCorrectionCoeff A c γ n i j k l r (restTrialPoint c (x+h)) z =
        ∑ d ∈ Finset.range J, (a d : ℂ) *
          fixedTotalQuarticCorrectionCoeff A c (β d) n i j k l r (restTrialPoint c x) z := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0)] with z hp hpq
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 0 n z.2
  simp only [restTrialPoint, fixedTotalQuarticCorrectionCoeff_rest _ _ _ _ _ _ _ _ _ (Real.exp_pos _) _]
  rw [trialPairCorrection_shiftedSum A c γ β a J h he p q hp hpq i j x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

private theorem integral_quarticWickTerm_shiftedSum (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (J : ℕ) (h : ℝ)
    (hm : Measurable γ) (hm' : ∀ d < J, Measurable (β d)) {B : ℝ}
    (hg : ∀ t > 0, |γ t| ≤ B) (hb : ∀ d < J, ∀ t > 0, |β d t| ≤ B)
    (he : ∀ y, Real.exp (y+h) * γ (Real.exp (y+h)) =
      ∑ d ∈ Finset.range J, a d * (Real.exp y * β d (Real.exp y)))
    (n : ℕ) (u v : RestSum) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (x : ℝ) :
    let F (χ : ℝ → ℝ) (y : ℝ) := quarticWickTerm A c χ n u v i j k l r (restTrialPoint c y)
    (∫ z, F γ (x+h) z ∂μ n) - (∫ z, F 0 (x+h) z ∂μ n) =
      ∑ d ∈ Finset.range J, (a d : ℂ) * ((∫ z, F (β d) x z ∂μ n) - (∫ z, F 0 x z ∂μ n)) := by
  intro F
  have hB : 0 ≤ B := (abs_nonneg (γ 1)).trans (hg 1 zero_lt_one)
  have hInt (χ : ℝ → ℝ) (hmχ : Measurable χ) (hbχ : ∀ t > 0, |χ t| ≤ B) (y : ℝ) :
      Integrable (F χ y) (μ n) :=
    integrable_fixedTotalQuarticCoeff A c χ hmχ hbχ n i j k l r (u (0+n)) (v (0+n))
      (restTrialPoint c y).property
  have hIntZero (y : ℝ) : Integrable (F 0 y) (μ n) :=
    hInt 0 measurable_const (fun _ _ => by simpa only [Pi.zero_apply, abs_zero] using hB) y
  have hEq : (fun z => F γ (x+h) z - F 0 (x+h) z) =ᵐ[μ n]
      fun z => ∑ d ∈ Finset.range J, (a d : ℂ) * (F (β d) x z - F 0 x z) := by
    filter_upwards [ae_quarticCorrectionCoeff_shiftedSum A c γ β a J h he n i j k l r x] with z hz
    have hw (χ : ℝ → ℝ) (y : ℝ) : F χ y z - F 0 y z =
        conj (fixedTotalOccupationSumWave v (0+n) z.2 r) *
          fixedTotalQuarticCorrectionCoeff A c χ n i j k l r (restTrialPoint c y) z *
          fixedTotalOccupationSumWave u (0+n) z.1 l := by
      simp only [F, quarticWickTerm, ← sub_mul, ← mul_sub, fixedTotalQuarticCorrectionCoeff]
      rfl
    simp only [hw]
    rw [hz, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [← integral_sub (hInt γ hm hg (x+h)) (hIntZero (x+h)), integral_congr_ae hEq]
  have hWeighted (d : ℕ) (hd : d ∈ Finset.range J) :
      Integrable (fun z => (a d : ℂ) * (F (β d) x z - F 0 x z)) (μ n) := by
    have hd' := Finset.mem_range.mp hd
    exact ((hInt (β d) (hm' d hd') (hb d hd') x).sub (hIntZero x)).const_mul _
  rw [integral_finsetSum _ hWeighted]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  rw [integral_const_mul, integral_sub (hInt (β d) (hm' d hd') (hb d hd') x) (hIntZero x)]

private def quarticRestLift (A : CollisionData) (c : Constants) (χ : ℝ → ℝ)
    (n : ℕ) (u v : RestSum) (y : ℝ) : ℂ :=
  let P := restTrialPoint c y
  let e := fixedTotalOccupationSumUnitary P P.property
  fixedTotalLifted (trialQuarticBlock A c χ) P 0 0 n
    (fixedTotalOccupationSumWave (e u)) (fixedTotalOccupationSumWave (e v))

private theorem quarticRestLift_shiftedSum (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (J : ℕ) (h : ℝ)
    (hm : Measurable γ) (hm' : ∀ d < J, Measurable (β d)) {B : ℝ}
    (hg : ∀ t > 0, |γ t| ≤ B) (hb : ∀ d < J, ∀ t > 0, |β d t| ≤ B)
    (he : ∀ y, Real.exp (y+h) * γ (Real.exp (y+h)) =
      ∑ d ∈ Finset.range J, a d * (Real.exp y * β d (Real.exp y)))
    (n : ℕ) (u v : RestSum) (x : ℝ) :
    quarticRestLift A c γ n u v (x+h) - quarticRestLift A c 0 n u v (x+h) =
      ∑ d ∈ Finset.range J, (a d : ℂ) *
        (quarticRestLift A c (β d) n u v x - quarticRestLift A c 0 n u v x) := by
  let D := ((Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ)) : ℝ) : ℂ)
  let I (χ : ℝ → ℝ) (y : ℝ) := ∑ i : Spins 2, ∑ j : Spins 2, ∑ k : Spins n,
    ∑ r : Spins (2+(0+n)), ∑ l : Spins (2+(0+n)),
      ∫ z, quarticWickTerm A c χ n u v i j k l r (restTrialPoint c y) z ∂μ n
  have hExpand (χ : ℝ → ℝ) (hmχ : Measurable χ) (hbχ : ∀ t > 0, |χ t| ≤ B) (y : ℝ) :
      quarticRestLift A c χ n u v y = D * I χ y :=
    fixedTotalLifted_quartic_eq_restTerms A c χ hmχ hbχ n u v (restTrialPoint c y).property
  have hB : 0 ≤ B := (abs_nonneg (γ 1)).trans (hg 1 zero_lt_one)
  have hZero (y : ℝ) : quarticRestLift A c 0 n u v y = D * I 0 y :=
    hExpand 0 measurable_const (fun _ _ => by simpa only [Pi.zero_apply, abs_zero] using hB) y
  rw [hExpand γ hm hg, hZero]
  calc
    D * I γ (x+h) - D * I 0 (x+h) =
        ∑ d ∈ Finset.range J, (a d : ℂ) * (D * I (β d) x - D * I 0 x) := by
      apply mul_sub_eq_weighted_sum
      dsimp only [I]
      apply sum_sub_eq_weighted_sum _ a J
      intro i _
      apply sum_sub_eq_weighted_sum _ a J
      intro j _
      apply sum_sub_eq_weighted_sum _ a J
      intro k _
      apply sum_sub_eq_weighted_sum _ a J
      intro r _
      apply sum_sub_eq_weighted_sum _ a J
      intro l _
      exact integral_quarticWickTerm_shiftedSum A c γ β a J h hm hm' hg hb he n u v i j k l r x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      rw [hExpand (β d) (hm' d hd') (hb d hd'), hZero]

/-- The profile-dependent quartic cut on the common rest carrier shifts
by the exact finite sum of its weighted logarithmic profiles. -/
theorem quarticRestWickCut_shiftedSum (A : CollisionData) (c : Constants)
    (γ : ℝ → ℝ) (β : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (j : ℕ) (h : ℝ)
    (hm : Measurable γ) (hm' : ∀ i < j, Measurable (β i)) {B : ℝ}
    (hg : ∀ t > 0, |γ t| ≤ B) (hb : ∀ i < j, ∀ t > 0, |β i t| ≤ B)
    (he : ∀ y, Real.exp (y+h) * γ (Real.exp (y+h)) =
      ∑ i ∈ Finset.range j, a i * (Real.exp y * β i (Real.exp y)))
    (N : ℕ) (u v : RestSum) (x : ℝ) :
    quarticRestWickCut A c γ N u v (x+h) - quarticRestWickCut A c 0 N u v (x+h) =
      ∑ i ∈ Finset.range j, (a i : ℂ) *
        (quarticRestWickCut A c (β i) N u v x - quarticRestWickCut A c 0 N u v x) := by
  have hCut (χ : ℝ → ℝ) (y : ℝ) : quarticRestWickCut A c χ N u v y =
      ∑ n ∈ Finset.range (N+1), quarticRestLift A c χ n u v y := by
    rw [quarticRestWickCut, fixedTotalTrialQuarticBlock_sum]
    rfl
  simp only [hCut]
  exact sum_sub_eq_weighted_sum _ a j fun n _ =>
    quarticRestLift_shiftedSum A c γ β a j h hm hm' hg hb he n u v x

end QG.Scalar.Scattering

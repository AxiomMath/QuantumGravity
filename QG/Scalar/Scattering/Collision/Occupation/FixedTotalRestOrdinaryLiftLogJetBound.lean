import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLiftLogJet
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestBlockWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryArity

/-! Physical Schur bounds for logarithmic ordinary arity jets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private integrable_fixedTotalOrdinaryWickLogJet_of_pointwise from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetIntegral
open private ordinaryWickFactor from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
open private fixedTotalLifted_le_of_balanced_pointwise from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryArity

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

/-- The derivatives use the same sharp Wick factor and the same arity
price as a compensated ordinary block. The estimate is uniform in
spectator count and holds in the original physical sector norms. -/
theorem norm_fixedTotalRestOrdinaryLiftLogJet_le
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n order : ℕ) (u v : RestSum)
    (x : ℝ) (hd : 5 ≤ 2+a+(2+b)) {B : ℝ} (hB : 0 ≤ B)
    (hR : A.R (2+a+(2+b)) ≤ Real.exp (-2))
    (hpoint : ∀ (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b)),
      total p = total q → (total p).1 ≤ Real.exp (logMassOfLogCollision c x) →
      ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖energyNormalizedOrdinaryDerivative A c (2+a+(2+b)) order t p q i j‖ *
          invariantMass (total p)^(a+b) ≤ B) :
    ‖fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v x‖ ≤
      ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
      (Real.sqrt ((occupationRestMeasure a univ).toReal) *
        Real.sqrt ((occupationRestMeasure b univ).toReal) * B *
        Real.sqrt ((Real.exp (logMassOfLogCollision c x))^(2+a+(2+b)))) *
      ‖u (a+n)‖ * ‖v (b+n)‖ := by
  let d := 2+a+(2+b)
  let y := logMassOfLogCollision c x
  let E := Real.exp y
  have hE : 0 < E := Real.exp_pos _
  let P : Four := (E,0)
  have hP : P ∈ futureCone := by simpa [P,futureCone] using hE
  have hmass : invariantMass P = E := invariantMass_rest _ hE.le
  have hDilation {r : ℕ} (p : Shell r) : shellAt p (invariantMass P) P = E • p :=
    shellAt_rest_dilation p hE
  let ξ : ℝ := (1/2 : ℝ)^order
  have hξ : 0 < ξ := pow_pos (by norm_num) _
  have hξ₁ : ξ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let W : KernelRS (2+a) (2+b) :=
    if d ∈ S then energyNormalizedOrdinaryDerivative A c d order 0 else 0
  let M : BlockLaw := fun r s p q i j =>
    if 5 ≤ r+s ∧ r+s ∈ S then energyNormalizedOrdinaryDerivative A c d order 0 p q i j *
      (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ) else 0
  have hFact (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b)) :
      M (2+a) (2+b) p q i j =
        W p q i j * (Real.sqrt (activeEnergyProduct p) * Real.sqrt (activeEnergyProduct q) : ℝ) := by
    by_cases h : d ∈ S
    · simp only [M,W,d,hd, true_and, show 2+a+(2+b) ∈ S from h, ite_eq_left]
    · have hdS : ¬ 2+a+(2+b) ∈ S := h
      simp [M,W,hdS,hd,d]
  have hW (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fun z : Shell (2+a) × Shell (2+b) => W z.1 z.2 i j) := by
    by_cases h : d ∈ S
    · simp only [W,ite_eq_left h]
      exact measurable_energyNormalizedOrdinaryDerivative A c (by omega) (by omega) d order 0 i j
    · simp only [W,ite_eq_right h,Pi.zero_apply]
      exact measurable_const
  have hM (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j) := by
    simp_rw [hFact]
    exact (hW i j).mul (Complex.measurable_ofReal.comp
      (((continuous_activeEnergyProduct.measurable.comp measurable_fst).sqrt).mul
      ((continuous_activeEnergyProduct.measurable.comp measurable_snd).sqrt)))
  have hPoint (p : Shell (2+a)) (q : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b))
      (hT : total p = total q) (hP : (total p).1 ≤ E) :
      ‖W p q i j‖ * invariantMass (total p)^(a+b) ≤ B := by
    by_cases h : d ∈ S
    · simpa only [W,ite_eq_left h] using hpoint p q i j hT hP 0 (by norm_num)
    · simpa only [W,ite_eq_right h,Pi.zero_apply,norm_zero,zero_mul] using hB
  have hExp : Real.exp (((d : ℝ)-4)*y) = E^(a+b) := by
    dsimp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [d]
    push_cast
    ring
  have hTerm (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) :
      fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r (u (a+n)) (v (b+n)) x
        =ᵐ[μ[a,b,n]] fun z => (ξ : ℂ) * fixedTotalRestBlockWickTerm M a b n u v i j k l r P z := by
    filter_upwards [ae_fixedTotalSpectatorMeasure_active_total a b n (1,0)] with z hz
    dsimp only [fixedTotalOrdinaryWickLogJet, fixedTotalRestBlockWickTerm]
    rw [iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision, hDilation, hDilation, hmass]
    by_cases h : d ∈ S
    · have hdS : 5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S := ⟨hd,h⟩
      have hEqual :
          total (E • spectatorActiveShell a n z.1) = total (E • spectatorActiveShell b n z.2) := by
        rw [total_smul _ hE.le,total_smul _ hE.le,hz]
      dsimp only [P]
      simp only [ite_eq_left hdS, M, ← Complex.real_smul]
      rw [ordinaryScaleDerivative_eq_relative A c d order _ _ (by omega) (by omega) y y,
        sub_self, hExp, ordinaryScaleDerivative_eq_normalized_mul A c (by omega) (by omega)
          d order _ _ i j hEqual hR (by norm_num)]
      simp only [fixedTotalSpinCoeff_rest _ _ _ hE, E, y, ξ, Complex.real_smul, fixedTotalOccupationSumWave]
      ring
    · have hdS : ¬(5 ≤ 2+a+(2+b) ∧ 2+a+(2+b) ∈ S) := fun hh => h hh.2
      simp only [M,ite_eq_right hdS,mul_zero,zero_mul]
  have hI (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))) :
      Integrable (fixedTotalRestBlockWickTerm M a b n u v i j k l r P) (μ[a,b,n]) := by
    have h0 : logMassOfLogCollision c x-y ∈ Icc (-1 : ℝ) 1 := by
      change y-y ∈ Icc (-1 : ℝ) 1
      rw [sub_self]
      exact ⟨by norm_num, by norm_num⟩
    have hJet := integrable_fixedTotalOrdinaryWickLogJet_of_pointwise A c S a b n order i j k l r
      (u (a+n)) (v (b+n)) y hB hR (fun p q hpq hPE => hpoint p q i j hpq hPE) h0
    have hf := ((hJet.congr (hTerm i j k l r)).const_mul (ξ : ℂ)⁻¹)
    refine hf.congr (Eventually.of_forall fun z => ?_)
    have hn := Complex.ofReal_ne_zero.mpr hξ.ne'
    dsimp only
    rw [← mul_assoc,inv_mul_cancel₀ hn, one_mul]
  have hIeq (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))) :
      (∫ z, fixedTotalOrdinaryWickLogJet A c S a b n order i j k l r (u (a+n)) (v (b+n)) x z
        ∂μ[a,b,n]) = (ξ : ℂ) * ∫ z, fixedTotalRestBlockWickTerm M a b n u v i j k l r P z
        ∂μ[a,b,n] := (integral_congr_ae (hTerm i j k l r)).trans (integral_const_mul _ _)
  let U := fixedTotalOccupationSumUnitary P hP u
  let V := fixedTotalOccupationSumUnitary P hP v
  have hEq : fixedTotalRestOrdinaryLiftLogJet A c S a b n order u v x =
      (ξ : ℂ) * fixedTotalLifted M P a b n (fixedTotalOccupationSumWave U) (fixedTotalOccupationSumWave V) := by
    rw [fixedTotalLifted_eq_restBlockWickTerms M a b n u v hP hM hI]
    simp only [fixedTotalRestOrdinaryLiftLogJet,hIeq,← Finset.mul_sum]
    ring
  rw [hEq,norm_mul, Complex.norm_real,Real.norm_of_nonneg hξ.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) hξ₁).trans ?_
  have hBound := (fixedTotalLifted_le_of_balanced_pointwise M a b n W hW hM hFact hB hPoint hP
    (le_rfl : P.1 ≤ E) U V).2
  have hU : ‖U (a+n)‖ = ‖u (a+n)‖ :=
    (fixedTotalOccupationUnitary (a+n) P hP).norm_map _
  have hV : ‖V (b+n)‖ = ‖v (b+n)‖ :=
    (fixedTotalOccupationUnitary (b+n) P hP).norm_map _
  rw [hU,hV] at hBound
  exact hBound

end QG.Scalar.Scattering

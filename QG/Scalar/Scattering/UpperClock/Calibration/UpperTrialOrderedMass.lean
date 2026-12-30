import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStagePhysical
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! Selection of one saturated mass polynomial before the lower edge
and the dyadic radius are applied. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)

theorem trialStagePhysicalTaylorWick_norm (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) :
    ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤
      ‖trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps‖ := by
  let P := x.F.energy.P (Iic (c.mass * (4*a*r)))
  let N := trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps
  have hI : IsIdempotentElem P := by
    show P*P = P
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hI, x.F.energy.symm _ measurableSet_Iic⟩
  change ‖P * carry (x.F.scaling r) N * P‖ ≤ ‖N‖
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans
    ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans (carryBound _ _)))

theorem trialStagePhysicalTaylorWick_transfer (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) :
    TrialTransferUp x.F.energy (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps)
      (c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r) := by
  unfold trialStagePhysicalTaylorWick
  have hP := TrialTransferUp.of_commutes (S := x.F.energy)
    (fun b => projectionsCommute x.F.energy (s := Iic (c.mass * (4*a*r))) measurableSet_Iic
      (t := Iic b) measurableSet_Iic)
  have h := trialFockDilation_transfer x (zero_lt_one.trans_le hr)
    (trialStageTaylorWickAtLowerEdge_transfer x F j hj ha hq hr L hL β ps N hN)
  simpa only [zero_add, add_zero] using (hP.mul h).mul hP

/-- The same saturation polynomial works on both lower edges at every
radius of the stage, between their original physical energy cuts. -/
theorem exists_trialOrderedMass_saturation (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) {b : ℝ} (hb : 0 < b) :
    ∃ (C : ℝ) (p : ℝ[X]), 1 ≤ C ∧ p.eval 0 = 0 ∧
      (∀ t ∈ Icc (-C) C, |p.eval t| ≤ 2*b*a^3) ∧
      (∀ k ≤ j, ∀ t ∈ Icc (-(b*a^3)) (b*a^3),
        |iteratedDeriv k p.eval t - iteratedDeriv k id t| ≤ Real.exp (-8*(j : ℝ)^4)*b*a^3) ∧
      (∀ q : ℝ, (q = 1 ∨ q = 2) → ∀ hq : 1 ≤ q, ∀ r : ℝ, ∀ hr : 1 ≤ r,
        ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_trialStageTaylorWickAtLowerEdge_uniform_bound x F j hj ha
    (q := 1) le_rfl L hL β ps
  obtain ⟨C₂, _, h₂⟩ := exists_trialStageTaylorWickAtLowerEdge_uniform_bound x F j hj ha
    (q := 2) (by norm_num) L hL β ps
  let C := max (b*a^3) (max C₁ C₂)
  have hBa : 0 < b*a^3 := mul_pos hb (pow_pos ha _)
  have hε : 0 < Real.exp (-8*(j : ℝ)^4)*b*a^3 := by positivity
  obtain ⟨p, hp₀, hp, hjets⟩ := exists_trialSaturation hBa (le_max_left (b*a^3) (max C₁ C₂)) hε j
  refine ⟨C, p, hC₁.trans ((le_max_left _ _).trans (le_max_right _ _)), hp₀,
    by simpa only [mul_assoc] using hp, hjets, ?_⟩
  intro q hq' hq r hr
  refine (trialStagePhysicalTaylorWick_norm x F j hj ha hq hr L hL β ps).trans ?_
  rcases hq' with rfl | rfl
  · exact (h₁ r hr).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₂ r hr).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem trialOrderedBias_range (hj : 3 ≤ j) :
    1 - 3 * Real.exp (-(j : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have h : 3 ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hx : Real.exp (-(j : ℝ)) ≤ 1/3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

/-- The biased mass on a copy is the real polynomial of that copy's
measured compressed Wick row. -/
def trialOrderedPhysicalMass (p : ℝ[X]) (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) : Op x.H :=
  (1 - 3 * Real.exp (-(j : ℝ))) •
    Polynomial.aeval (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps) p

theorem trialOrderedPhysicalMass_spec (p : ℝ[X]) (hp₀ : p.eval 0 = 0)
    (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm)
    (ϑ : Canonical.LogMass.Cutoff) {C D : ℝ} (hD : 0 ≤ D)
    (hC : ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hp : ∀ t ∈ Icc (-C) C, |p.eval t| ≤ D) :
    let M := trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps
    IsSelfAdjoint M ∧ ‖M‖ ≤ D ∧ decaysOnFree x M := by
  let A := trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps
  obtain ⟨hA, _, hFree⟩ := trialStagePhysicalTaylorWick_spec x F j hj ha hq hr L hL β ps ϑ
  have hReal : IsSelfAdjoint (Polynomial.aeval A p) := by
    rw [← cfc_polynomial p A hA]
    exact cfc_predicate p.eval A
  have hNorm : ‖Polynomial.aeval A p‖ ≤ D := by
    rcases subsingleton_or_nontrivial x.H.E with h | h
    · rw [Subsingleton.elim (Polynomial.aeval A p) (0 : Op x.H), norm_zero]
      exact hD
    rw [← cfc_polynomial p A hA]
    refine norm_cfc_le hD fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact hp t (abs_le.mp ((spectrum.norm_le_norm_of_mem ht).trans hC))
  have hz : p.coeff 0 = 0 := p.coeff_zero_eq_eval_zero.trans hp₀
  have hFactor : Polynomial.aeval A p = Polynomial.aeval A p.divX * A := by
    have he : p.divX * Polynomial.X = p := by simpa [hz] using p.divX_mul_X_add
    rw [← he, map_mul, Polynomial.aeval_X]
    simp [he]
  let b : ℝ := 1 - 3 * Real.exp (-(j : ℝ))
  have hb := trialOrderedBias_range j hj
  change IsSelfAdjoint (b • Polynomial.aeval A p) ∧
    ‖b • Polynomial.aeval A p‖ ≤ D ∧ decaysOnFree x (b • Polynomial.aeval A p)
  refine ⟨(IsSelfAdjoint.all b).smul hReal, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans hNorm
  · rw [hFactor, ← smul_mul_assoc]
    intro out v
    let L := b • Polynomial.aeval A p.divX
    have hz := (L.continuous.tendsto 0).comp (hFree out v)
    rw [map_zero] at hz
    exact hz

theorem trialOrderedPhysicalMass_transfer (p : ℝ[X]) (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N) :
    TrialTransferUp x.F.energy (trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps)
      ((p.natDegree : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r)) := by
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hR : 0 ≤ 2 * bandScale j ^ 16 / c.length := by positivity
  have hw : 0 ≤ c.hbar * ((N+3 : ℕ) : ℝ) * (2 * bandScale j ^ 16 / c.length) / r :=
    div_nonneg (mul_nonneg (mul_nonneg c.quantum.le (Nat.cast_nonneg _)) hR)
      (zero_le_one.trans hr)
  exact ((trialStagePhysicalTaylorWick_transfer x F j hj ha hq hr L hL β ps N hN).aeval hw
    p).smulReal (1 - 3 * Real.exp (-(j : ℝ)))

theorem trialOrderedPhysicalMass_charge (p : ℝ[X]) (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (ϑ : Canonical.LogMass.Cutoff)
    {V : Set Space3} (hV : MeasurableSet V) :
    Commute (trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps)
      (x.F.charge.P (Prod.snd ⁻¹' V)) := by
  let A := trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps
  obtain ⟨hA, hCharge, _⟩ := trialStagePhysicalTaylorWick_spec x F j hj ha hq hr L hL β ps ϑ
  unfold trialOrderedPhysicalMass
  change Commute ((1 - 3 * Real.exp (-(j : ℝ))) • Polynomial.aeval A p) _
  rw [← cfc_polynomial p A hA]
  exact ((hCharge V hV).cfc_real p.eval).smul_left _

end QG.Scalar.Scattering

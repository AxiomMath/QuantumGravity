import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareFlow
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Arbitrary inverse-power upper square-energy tails for the opening flow. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral Fields Einstein
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The generator form bound controls upward transfer by a gap of a
fixed fraction of the square cap, with any inverse-power rate uniformly
through one physical time unit. -/
theorem broad_square_flow (c : Constants) (p : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
      {C : ℝ} {A : Set ℝ} (g : Interval c s visible first stage K near T C A),
      OpeningSquareForm c g.generator d R →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    ∀ {a : ℝ}, 0 ≤ a → a + R/8 ≤ R →
    let E := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    ∀ v : completedHilbert.E, E.P (Iic a) v = v →
      ‖g.flow t v - E.P (Iic (a+R/8)) (g.flow t v)‖ ≤ (d^p)⁻¹ * ‖v‖ := by
  have hExp : Tendsto (fun d : ℝ => d^p * Real.exp (-(7/64 : ℝ) * d^(1/8 : ℝ)))
      atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 * (p : ℝ)) (7/64)
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
    change (d^(1/8 : ℝ))^(8 * (p : ℝ)) * Real.exp (-(7/64 : ℝ) * d^(1/8 : ℝ)) = _
    rw [← Real.rpow_mul (zero_le_one.trans hd), show (1/8 : ℝ) * (8 * (p : ℝ)) = (p : ℝ) by ring, Real.rpow_natCast]
  filter_upwards [eventually_ge_atTop (1 : ℝ), hExp.eventually_le_const zero_lt_one]
    with d hd hDecay
  intro R hR s visible first stage K near T C A g hForm t ht a _ha hCap E v hv
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hR₀ : 0 ≤ R := (Real.rpow_pos_of_pos hd₀ _).le.trans hR
  let θ := d^(1/4 : ℝ)
  have hθ : 0 ≤ θ := Real.rpow_nonneg hd₀.le _
  let f := closingColourExpSymbol R θ
  let W := E.bounded f
  let b := a+R/8
  have hf : IsBoundedBorel f := closingColourExpSymbol_borel R hθ
  have hvW : ‖W v‖ ≤ Real.exp (θ*a) * ‖v‖ := by
    have hEq : W v = E.bounded (f * ind (Iic a)) v := by
      rw [← boundedMul E hf (indBB measurableSet_Iic), boundedInd E measurableSet_Iic, hv]
    rw [hEq]
    apply (E.bounded _).le_of_opNorm_le
    apply boundedNorm E (bbMul hf (indBB measurableSet_Iic)) (Real.exp_nonneg _)
    intro e
    by_cases he : e ∈ Iic a
    · rw [Pi.mul_apply, show ind (Iic a) e = 1 by simp [ind, he], mul_one]
      change ‖(Real.exp (θ * min e R) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans he) hθ)
    · simpa only [Pi.mul_apply, show ind (Iic a) e = 0 by simp [ind, he], mul_zero, norm_zero]
        using Real.exp_nonneg (θ*a)
  let flow : BoundedInteraction.Group completedHilbert :=
    { U := g.flow
      add := stone_add g.stone
      continuous := fun x => by
        simp_rw [g.stone.1]
        exact continuousBoundedOrbit g.generator x (f := Recognition.wave)
          (by unfold Function.uncurry Recognition.wave; fun_prop)
          zero_le_one (fun u e => (waveNorm u e).le) }
  have hRate : 0 ≤ c.hbar * (θ * R) / 64 :=
    div_nonneg (mul_nonneg c.quantum.le (mul_nonneg hθ hR₀)) (by norm_num)
  have hGrowth : ‖W (g.flow t v)‖ ≤ Real.exp (θ*R/64) * ‖W v‖ := by
    refine (radialCore_norm_le flow g.stone g.core W hRate ?_ t v).trans ?_
    · intro u hu y hy
      let z := (-Complex.I) • y
      have hz : Complex.I • z = y := by
        simp [z, smul_smul, Complex.I_mul_I]
      have hzGraph : Graph g.generator.operator u z :=
        (g.stone.2 u z).mp (hz.symm ▸ hy)
      rw [← hz, map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, abs_neg]
      exact hForm u hu z hzGraph
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_left ht hRate).trans_eq ?_
      rw [show c.hbar * (θ*R) / 64 * c.hbar⁻¹ =
          (θ*R/64) * (c.hbar * c.hbar⁻¹) by ring, mul_inv_cancel₀ c.quantum.ne', mul_one]
  have hDom (e : ℝ) : ‖ind (Ioi b) e‖ ≤ Real.exp (-(θ*b)) * ‖f e‖ := by
    by_cases he : e ∈ Ioi b
    · rw [show ind (Ioi b) e = 1 by simp [ind, he], norm_one]
      change 1 ≤ Real.exp (-(θ*b)) * ‖(Real.exp (θ * min e R) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      have he' : b ≤ min e R := le_min (mem_Ioi.mp he).le hCap
      exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left he' hθ])
    · rw [show ind (Ioi b) e = 0 by simp [ind, he], norm_zero]
      positivity
  let w := g.flow t v
  obtain ⟨u, hu, huN⟩ := graphOfDomination (indBB (measurableSet_Ioi (a := b))).1 hf.1
    (graphBounded E hf w) (Real.exp_nonneg _) (ae_of_all _ hDom)
  rw [graphUnique hu (graphBounded E (indBB measurableSet_Ioi) _), boundedInd E measurableSet_Ioi]
    at huN
  change ‖w - E.P (Iic b) w‖ ≤ _
  rw [shell_impulse_projection_error E measurableSet_Iic, compl_Iic]
  refine huN.trans ?_
  calc
    _ ≤ Real.exp (-(θ*b)) * (Real.exp (θ*R/64) * (Real.exp (θ*a) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (hGrowth.trans
        (mul_le_mul_of_nonneg_left hvW (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = Real.exp (-(7/64 : ℝ) * (θ*R)) * ‖v‖ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      rw [show -(θ*b) + θ*R/64 + θ*a = -(7/64 : ℝ) * (θ*R) by dsimp only [b]; ring]
    _ ≤ Real.exp (-(7/64 : ℝ) * d^(1/8 : ℝ)) * ‖v‖ := by
      have hRoot : d^(1/8 : ℝ) = θ * d^(-1/8 : ℝ) := by
        change d^(1/8 : ℝ) = d^(1/4 : ℝ) * d^(-1/8 : ℝ)
        rw [← Real.rpow_add hd₀]
        norm_num
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rw [hRoot]
      exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hR hθ) (by norm_num)
    _ ≤ (d^p)⁻¹ * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← one_div, le_div_iff₀ (pow_pos hd₀ p), mul_comm]
      exact hDecay

/-- The square cut at twice the incident threshold retains the flow up
to any inverse power of the opening scale. -/
theorem broad_square_flow_double (c : Constants) (p : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
      {C : ℝ} {A : Set ℝ} (D : Interval c s visible first stage K near T C A),
      OpeningSquareForm c D.generator d R →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    ∀ v : completedHilbert.E, Sq.P (Iic (R/2)) v = v →
      ‖D.flow t v - Sq.P (Iic R) (D.flow t v)‖ ≤ (d^p)⁻¹ * ‖v‖ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_square_flow c p] with d hd hFlow
  intro R hR s visible first stage K near T C A D hForm t ht Sq v hv
  have hR₀ : 0 ≤ R := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) _).le.trans hR
  have hCut : R/2 + R/8 ≤ R := by linarith
  have hTail := hFlow R hR D hForm ht (a := R/2) (by positivity) hCut v hv
  change ‖D.flow t v - Sq.P (Iic (R/2 + R/8)) (D.flow t v)‖ ≤ _ at hTail
  rw [shell_impulse_projection_error Sq measurableSet_Iic, compl_Iic] at hTail ⊢
  exact (shell_impulse_projection_mono Sq measurableSet_Ioi measurableSet_Ioi
    (Ioi_subset_Ioi hCut) (D.flow t v)).trans hTail

end QG.Scalar.Dynamics.Radiation

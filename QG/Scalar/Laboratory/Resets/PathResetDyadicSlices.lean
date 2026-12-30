import QG.Scalar.Laboratory.Paths.PathComovingGram

/-! Arbitrary polynomially weighted Riesz slices of the physical comoving reset. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private whiteVal from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
open private resetRowWeight_pos resetInverseWeight_fibre from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteInverseWeight
open private resetSpinRow_squareSum from QG.Scalar.Laboratory.Resets.ResetComovingRows

private def inverseRowPower : ℕ → realFrameSpace → realFrameSpace
  | 0 => id
  | q + 1 => fun v => resetInverseWeight (inverseRowPower q v)

private theorem inverseRowPower_fibre (q : ℕ) (v : realFrameSpace) :
    whiteVal (inverseRowPower q v) =ᵐ[volume] fun p => ((resetRowWeight p)^q)⁻¹ • whiteVal v p := by
  induction q with
  | zero => exact ae_of_all _ fun p => by simp [inverseRowPower]
  | succ q ih =>
    filter_upwards [resetInverseWeight_fibre (inverseRowPower q v), ih] with p hp hq
    change whiteVal (resetInverseWeight (inverseRowPower q v)) p = _
    rw [hp, hq, smul_smul, pow_succ', mul_inv]

private theorem inverseRowPower_comm (q : ℕ) (x : realFrameSpace) :
    inverseRowPower q (resetInverseWeight x) = resetInverseWeight (inverseRowPower q x) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg resetInverseWeight ih

private theorem inverseRowPower_inner (q : ℕ) (u v : realFrameSpace) :
    ⟪u, inverseRowPower q v⟫_ℝ = ⟪inverseRowPower q u, v⟫_ℝ := by
  induction q generalizing u v with
  | zero => rfl
  | succ q ih =>
    change ⟪u, resetInverseWeight (inverseRowPower q v)⟫_ℝ = _
    rw [resetInverseWeight_inner, ih, inverseRowPower_comm]
    rfl

private theorem inverseRowPower_graph (q : ℕ) (v : realFrameSpace) :
    let w (p : Space3) := (1 + ‖p‖)^q
    ∃ hv : inverseRowPower q v ∈ whiteWeightedDomain w,
      whiteGraphSize w ⟨inverseRowPower q v, hv⟩ ≤ 2 * ‖v‖ := by
  intro w
  have hp (p : Space3) : 0 < w p := by dsimp [w]; positivity
  have h1 (p : Space3) : 1 ≤ w p := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg p))
  have hproduct : (fun p => w p • whiteVal (inverseRowPower q v) p) =ᵐ[volume] whiteVal v := by
    filter_upwards [inverseRowPower_fibre q v] with p hp'
    change whiteVal (inverseRowPower q v) p = (w p)⁻¹ • whiteVal v p at hp'
    rw [hp', smul_smul, mul_inv_cancel₀ (hp p).ne', one_smul]
  have hv : inverseRowPower q v ∈ whiteWeightedDomain w :=
    (Lp.memLp (v : RealFrameAmbient)).ae_eq hproduct.symm
  have hvw : whiteWeightedMap w ⟨inverseRowPower q v, hv⟩ = (v : RealFrameAmbient) :=
    Lp.ext ((whiteWeightedMap_ae _ _).trans hproduct)
  have hn : ‖inverseRowPower q v‖ ≤ ‖v‖ := by
    change ‖(inverseRowPower q v : RealFrameAmbient)‖ ≤ ‖(v : RealFrameAmbient)‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [inverseRowPower_fibre q v] with p h
    change ‖whiteVal (inverseRowPower q v) p‖ ≤ ‖whiteVal v p‖
    change whiteVal (inverseRowPower q v) p = (w p)⁻¹ • whiteVal v p at h
    rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp p).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (h1 p))
  refine ⟨hv, ?_⟩
  change ‖inverseRowPower q v‖ + ‖whiteWeightedMap w ⟨inverseRowPower q v, hv⟩‖ ≤ _
  rw [hvw, two_mul]
  exact add_le_add_left hn _

private def weightedOutgoingLeg (q : ℕ) (L : ℝ) (K : Shell 3 → Spins 3 → ℂ)
    (a : Spins 3) (k : Shell 3) : ℂ :=
  ((resetRowWeight (k 1)^q : ℝ) : ℂ) * resetComovingSymbol L K k a

private theorem weightedOutgoingLeg_mass (q : ℕ) (cut : ShearCut) {C L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ} (a : Spins 3)
    (hm : Measurable fun k => K k a) (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {f : Amp} (hf : Amplitude f)
    (hF : Integrable (fun p : Space3 => (1 + ‖p‖^2)^(q+1) * ‖f p (a 0)‖^2)) :
    let D := 18432 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal * C^2 * 25^q
    MemLp (firstLeg (a 0) (weightedOutgoingLeg q L K a) f) 2 volume ∧
      (∫ p, ‖firstLeg (a 0) (weightedOutgoingLeg q L K a) f p‖^2) ≤
        (D / L^2 * (1 + Real.log (2 + 2*L))^(q+3)) *
          ∫ p, (1 + ‖p‖^2)^(q+1) * ‖f p (a 0)‖^2 := by
  intro D
  obtain ⟨hW, hmass⟩ := resetWeightedContraction_kernel cut hL hm hK hf q hF
  have hm' : Measurable (weightedOutgoingLeg q L K a) := by
    unfold weightedOutgoingLeg resetRowWeight resetComovingSymbol
    have hscale : Measurable (fun k : Shell 3 => fun i : Fin 3 => L⁻¹ • k i) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_smul L⁻¹
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.add ((measurable_pi_apply 1).norm)).pow_const q)).mul
      (measurable_const.mul (hm.comp hscale))
  have hdom (p : Space3 × Space3) :
      ‖firstLeg (a 0) (weightedOutgoingLeg q L K a) f p‖ ≤
        ‖firstLeg (a 0) (resetWeightedSymbol L q K a) f p‖ := by
    simp only [firstLeg, weightedOutgoingLeg, resetWeightedSymbol, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (pow_nonneg (resetRowWeight_pos _).le q), Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_left₀ (resetRowWeight_pos _).le
      (le_add_of_nonneg_right (norm_nonneg (planeTriple (-p.1-p.2,p.1) 2))) q
  have ha := hW.norm.mono' (firstLeg_meas (a 0) hm' hf) (ae_of_all _ hdom)
  exact ⟨ha, (integral_mono (sqInt ha) (sqInt hW) (fun p =>
    pow_le_pow_left₀ (norm_nonneg _) (hdom p) _)).trans hmass⟩

private theorem inverseRowPower_rep (q : ℕ) (v : realFrameSpace) :
    frameRep (inverseRowPower q v) =ᵐ[volume]
      weightAmp (fun p => ((resetRowWeight p)^q)⁻¹) (frameRep v) := by
  filter_upwards [inverseRowPower_fibre q v] with p hp
  funext a
  exact congrArg (fun z : RealFrameFibre => z a) hp

private theorem weightedOutgoingLeg_unweight {L : ℝ} {K : Shell 3 → Spins 3 → ℂ}
    (q : ℕ) (a : Spins 3) (f : Amp) (v w : realFrameSpace) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (weightedOutgoingLeg q L K a)
      f (frameRep (inverseRowPower q v)) (frameRep w) p) =
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a)
      f (frameRep v) (frameRep w) p := by
  rw [integral_congr_ae (spinTriple_congr _ _ _ _ EventuallyEq.rfl
    ((inverseRowPower_rep q v).mono fun k hk => congrFun hk (a 1)) EventuallyEq.rfl)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hw : (((resetRowWeight p.2)^q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (resetRowWeight_pos p.2) q).ne'
  simp only [spinTriple, weightedOutgoingLeg, weightAmp, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_inv]
  change (((resetRowWeight p.2)^q : ℝ) : ℂ) * _ * _ *
    ((((resetRowWeight p.2)^q : ℝ) : ℂ)⁻¹ * _) * _ = _
  field_simp

private theorem weightedOutgoingLeg_uniform (q : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (1 + Real.log (2 + 2*L))^(q+3) / L^2 ≤
      ((q+3).factorial : ℝ) * (4 * Real.exp 1) / L := by
  let X : ℝ := 2 + 2*L
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h := (div_le_iff₀ (show (0 : ℝ) < ((q+3).factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp (1 + Real.log X) (by linarith [Real.log_nonneg hX] : 0 ≤ 1 + Real.log X) (q+3))
  rw [Real.exp_add, Real.exp_log hX₀] at h
  change (1 + Real.log X)^(q+3) / L^2 ≤ _
  calc
    _ ≤ (Real.exp 1 * X * ((q+3).factorial : ℝ)) / L^2 :=
      div_le_div_of_nonneg_right h (sq_nonneg L)
    _ ≤ (Real.exp 1 * (4*L) * ((q+3).factorial : ℝ)) / L^2 := by
      gcongr
      dsimp [X]
      linarith
    _ = _ := by field_simp

set_option maxHeartbeats 1800000 in
/-- With one actual reset head coefficient fixed, the remaining comoving
kernel has an outgoing Riesz slice in the ordinary momentum graph of
order q. The squared graph costs sum to at most C/L over any prefix. -/
theorem pathReset_comovingDyadicSlices {c : Constants} (b : WhiteBasis) (head q : ℕ)
    (hF : ∀ a : Component, Integrable (fun p : Space3 =>
      (1 + ‖p‖^2)^(q+1) * ‖Boson.frame b head p a‖^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L →
      let w (p : Space3) := (1 + ‖p‖)^q
      ∃ u : ℕ → whiteWeightedDomain w,
        (∀ i d : ℕ, ⟪b i, (u d).val⟫_ℝ = comovingResetCoeff A hL b head i d) ∧
        ∀ n : ℕ, ∑ d ∈ Finset.range n, whiteGraphSize w (u d)^2 ≤ C / L := by
  classical
  obtain ⟨C₀, _, hphysical⟩ := resetPhysicalSymbol_exists c
  let N : ℝ := Fintype.card (Spins 3)
  let f := Boson.frame b head
  let P := ∑ a : Spins 3, ∫ p, (1 + ‖p‖^2)^(q+1) * ‖f p (a 0)‖^2
  let D := 18432 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal * C₀^2 * 25^q
  let C := 4 * (N * (D * (((q+3).factorial : ℝ) * (4 * Real.exp 1)))) * P
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro A L hL hL₁ w
  obtain ⟨K, hm, _, hK, hCoeff⟩ := hphysical A
  have hplane (a : Spins 3) := weightedOutgoingLeg_mass q A.cut hL a (hm a)
    (fun k => hK k a) (f := f) (frame_real b |>.1 head).1 (hF (a 0))
  choose v hv hnorm using fun a : Spins 3 =>
    resetSpinRow_squareSum b (a 0) (a 1) (a 2) (hplane a).1
  let z (d : ℕ) := ∑ a : Spins 3, v a d
  let M := D / L^2 * (1 + Real.log (2 + 2*L))^(q+3)
  have hz (n : ℕ) : ∑ d ∈ Finset.range n, ‖z d‖^2 ≤ N * (M * P) := by
    calc
      _ ≤ ∑ d ∈ Finset.range n, N * ∑ a : Spins 3, ‖v a d‖^2 := by
        apply Finset.sum_le_sum
        intro d _
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (by simpa only [N, Finset.card_univ] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖v a d‖))
      _ = N * ∑ a : Spins 3, ∑ d ∈ Finset.range n, ‖v a d‖^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hN
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => (hnorm a n).trans (hplane a).2
  choose hdom hb using fun d => inverseRowPower_graph q (z d)
  let u (d : ℕ) : whiteWeightedDomain w := ⟨inverseRowPower q (z d), hdom d⟩
  refine ⟨u, fun i d => ?_, fun n => ?_⟩
  · change ⟪b i, inverseRowPower q (z d)⟫_ℝ =
      A.A (resetDilateReal hL (b head)) (resetDilateReal hL (b i))
        (resetDilateReal hL (b d))
    rw [inverseRowPower_inner, resetComovingTrilinear_eq A hL hCoeff]
    simp only [z, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hv a d (inverseRowPower q (b i))]
    exact congrArg Complex.re (weightedOutgoingLeg_unweight q a f (b i) (b d))
  · have hM : M ≤ D * (((q+3).factorial : ℝ) * (4 * Real.exp 1) / L) := by
      rw [show M = D * ((1 + Real.log (2 + 2*L))^(q+3) / L^2) by dsimp [M]; ring]
      exact mul_le_mul_of_nonneg_left (weightedOutgoingLeg_uniform q hL₁) hD
    calc
      _ ≤ 4 * ∑ d ∈ Finset.range n, ‖z d‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro d _
        exact (pow_le_pow_left₀ (by unfold whiteGraphSize; positivity) (hb d) 2).trans_eq
          (by rw [mul_pow]; norm_num)
      _ ≤ 4 * (N * (M * P)) := mul_le_mul_of_nonneg_left (hz n) (by norm_num)
      _ ≤ 4 * (N * ((D * (((q+3).factorial : ℝ) * (4 * Real.exp 1) / L)) * P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hP) hN)
          (by norm_num)
      _ = C / L := by dsimp only [C]; ring

end QG.Scalar.Laboratory

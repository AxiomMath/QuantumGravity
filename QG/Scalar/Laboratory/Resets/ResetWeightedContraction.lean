import QG.Scalar.Laboratory.Resets.ResetComovingSymbol

/-! Hilbert–Schmidt contraction with the outgoing comoving weights. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Laboratory
open ScalarModel Boson

/-- Put the comoving graph weight on the two free slots of the cubic. -/
def resetWeightedSymbol (L : ℝ) (m : ℕ) (K : Shell 3 → Spins 3 → ℂ)
    (a : Spins 3) (k : Shell 3) : ℂ :=
  (↑((1 + ‖k 1‖ + ‖k 2‖) ^ m) : ℂ) * resetComovingSymbol L K k a

private theorem resetWeightedSymbol_measurable {L : ℝ} {m : ℕ}
    {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3} (hm : Measurable (fun k => K k a)) :
    Measurable (resetWeightedSymbol L m K a) := by
  unfold resetWeightedSymbol resetComovingSymbol
  have hp : Measurable (fun k : Shell 3 => fun i : Fin 3 => L⁻¹ • k i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_smul L⁻¹
  apply Measurable.mul _ (measurable_const.mul (hm.comp hp))
  apply Measurable.complex_ofReal
  exact ((measurable_const.add ((measurable_pi_apply 1).norm)).add
    ((measurable_pi_apply 2).norm)).pow_const _

/-- Weighted Hilbert–Schmidt bound in Lebesgue measure for one spin
coefficient of the comoving physical cubic, over the whole plane.
The estimate is uniform in the orthonormal real frame. -/
theorem resetWeightedContraction_hs (cut : ShearCut) {C L : ℝ}
    (hL : 0 < L) {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3}
    (hm : Measurable fun k => K k a)
    (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hF : Integrable (fun w : Space3 => (1 + ‖w‖^2)^(m+1) * ‖f w (a 0)‖^2))
    {e : ℕ → Amp} (he : RealFrame e) :
    let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
    let D := (18432 * V * C^2 * 25^m / L^2) * (1 + Real.log (2 + 2 * L))^(m+3)
    let S (ij : ℕ × ℕ) := ‖∫ p, spinTriple (a 0) (a 1) (a 2)
      (resetWeightedSymbol L m K a) f (e ij.1) (e ij.2) p‖^2
    Summable S ∧ (∑' ij, S ij) ≤ D * ∫ w, (1 + ‖w‖^2)^(m+1) * ‖f w (a 0)‖^2 := by
  let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
  let D := (18432 * V * C^2 * 25^m / L^2) * (1 + Real.log (2 + 2 * L))^(m+3)
  let F (p : Space3 × Space3) := ‖resetWeightedSymbol L m K a (planeTriple p) * f p.1 (a 0)‖^2
  let G (p : Space3 × Space3) := firstLeg (a 0) (resetWeightedSymbol L m K a) f p
  let T (p : Space3 × Space3) := (-p.1-p.2, p.1)
  let H (w : Space3) := (1 + ‖w‖^2)^(m+1) * ‖f w (a 0)‖^2
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hFK : Measurable (resetWeightedSymbol L m K a) := resetWeightedSymbol_measurable hm
  have hPlane : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
    · exact measurable_fst.neg.sub measurable_snd
  have hFm : AEStronglyMeasurable F (volume : Measure (Space3 × Space3)) :=
    (((hFK.comp hPlane).aestronglyMeasurable).mul
      ((hf.1 (a 0)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).norm.pow 2
  have hpos (p : Space3 × Space3) : 0 ≤ F p := sq_nonneg _
  have hrow : ∀ᵐ w ∂volume, Integrable (fun q => F (w,q)) ∧
      (∫ q, F (w,q)) ≤ D * H w := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) 0] with w hw
    let g (q : Space3) := ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2 *
      (1 + ‖q‖ + ‖-w-q‖) ^ (2*m)
    have hEq (q : Space3) : F (w,q) = ‖f w (a 0)‖^2 * g q := by
      change ‖resetWeightedSymbol L m K a (planeTriple (w,q)) * f w (a 0)‖^2 = _
      rw [resetWeightedSymbol, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      change (((1 + ‖q‖ + ‖-w-q‖)^m * ‖resetComovingSymbol L K (planeTriple (w,q)) a‖) *
        ‖f w (a 0)‖)^2 = _
      dsimp only [g]
      simp only [mul_pow]
      rw [← pow_mul, Nat.mul_comm m 2]
      ring
    obtain ⟨hg,hb⟩ := resetComovingSymbol_outgoingPolynomial cut hL hm hK hw m
    change Integrable g at hg
    simp_rw [hEq]
    refine ⟨hg.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc
      _ ≤ ‖f w (a 0)‖^2 * (D * (1 + ‖w‖^2)^(m+1)) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = _ := by dsimp only [H]; ring
  have hslice : Integrable (fun w : Space3 => ∫ q, F (w,q)) := by
    apply (hF.const_mul D).mono'
    · have h := hFm
      rw [Measure.volume_eq_prod] at h
      exact h.integral_prod_right'
    · filter_upwards [hrow] with w hw
      rw [Real.norm_of_nonneg (integral_nonneg fun q => hpos (w,q))]
      exact hw.2
  have hFI : Integrable F (volume : Measure (Space3 × Space3)) := by
    rw [Measure.volume_eq_prod] at hFm ⊢
    rw [integrable_prod_iff hFm]
    refine ⟨hrow.mono fun w hw => hw.1, ?_⟩
    simpa only [fun p => Real.norm_of_nonneg (hpos p)] using hslice
  have hGm := firstLeg_meas (a 0) hFK hf
  have hG : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq_norm hGm).mpr (hT.integrable_comp_of_integrable hFI)
  obtain ⟨hSum, hMass⟩ := spinTriple_hs_of_firstLeg (a 0) (a 1) (a 2) he hG
  refine ⟨hSum, hMass.trans ?_⟩
  change (∫ p, F (T p)) ≤ D * ∫ w, H w
  rw [plane_integral_comp hT hFm]
  have hFProd := hFI
  rw [Measure.volume_eq_prod] at hFProd ⊢
  rw [integral_prod F hFProd, ← integral_const_mul]
  exact integral_mono_ae hslice (hF.const_mul D) (hrow.mono fun w h => h.2)

end QG.Scalar.Laboratory

import QG.Scalar.Laboratory.Resets.ResetKernelMass
import QG.Scalar.Laboratory.Resets.SpinPlaneRow
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteInverseWeight
import QG.Scalar.Laboratory.Resets.ResetComovingTrilinear
import Mathlib.Algebra.Order.Chebyshev

/-! Single-head rows for the actual dilation of the physical cubic. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition

def resetComovingLeg (L : ℝ) (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (k : Shell 3) : ℂ :=
  (resetRowWeight (k 1) : ℂ) * resetComovingSymbol L K k a

def resetMoment (f : Amp) (a : Component) : ℝ :=
  ∫ p : Space3, (1 + ‖p‖ ^ 2) ^ 2 * ‖f p a‖ ^ 2

def resetRowCost (C L : ℝ) : ℝ :=
  (18432 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal * C ^ 2 * 25 / L ^ 2) *
    (1 + Real.log (2 + 2 * L)) ^ 4

private theorem resetComovingLeg_mass (cut : ShearCut) {C L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ} (a : Spins 3)
    (hm : Measurable fun k => K k a) (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {f : Amp} (hf : Amplitude f)
    (hF : Integrable (fun p : Space3 => (1 + ‖p‖ ^ 2) ^ 2 * ‖f p (a 0)‖ ^ 2)) :
    MemLp (firstLeg (a 0) (resetComovingLeg L K a) f) 2 volume ∧
      (∫ p, ‖firstLeg (a 0) (resetComovingLeg L K a) f p‖ ^ 2) ≤
        resetRowCost C L * resetMoment f (a 0) := by
  obtain ⟨hW, hmass⟩ := resetWeightedContraction_kernel cut hL hm hK hf 1 hF
  have hm' : Measurable (resetComovingLeg L K a) := by
    unfold resetComovingLeg resetRowWeight resetComovingSymbol
    have hscale : Measurable (fun k : Shell 3 => fun i : Fin 3 => L⁻¹ • k i) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_smul L⁻¹
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.add ((measurable_pi_apply 1).norm))).mul
      (measurable_const.mul (hm.comp hscale))
  have hdom (p : Space3 × Space3) :
      ‖firstLeg (a 0) (resetComovingLeg L K a) f p‖ ≤
        ‖firstLeg (a 0) (resetWeightedSymbol L 1 K a) f p‖ := by
    simp only [firstLeg, resetComovingLeg, resetWeightedSymbol, norm_mul, pow_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (show 0 ≤ resetRowWeight _ by unfold resetRowWeight; positivity),
      Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold resetRowWeight
    linarith only [norm_nonneg (planeTriple (-p.1-p.2,p.1) 2)]
  have ha := hW.norm.mono' (firstLeg_meas (a 0) hm' hf) (ae_of_all _ hdom)
  refine ⟨ha, (integral_mono (sqInt ha) (sqInt hW) (fun p =>
    pow_le_pow_left₀ (norm_nonneg _) (hdom p) _)).trans ?_⟩
  simpa only [resetRowCost, resetMoment, pow_one] using hmass

private theorem resetComovingLeg_unweight {L : ℝ}
    {K : Shell 3 → Spins 3 → ℂ} (a : Spins 3) (f : Amp) (v w : realFrameSpace) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (resetComovingLeg L K a)
      f (frameRep (resetInverseWeight v)) (frameRep w) p) =
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => resetComovingSymbol L K k a)
      f (frameRep v) (frameRep w) p := by
  rw [integral_congr_ae (spinTriple_congr _ _ _ _ EventuallyEq.rfl
    ((resetInverseWeight_ae v).mono fun k hk => congrFun hk (a 1)) EventuallyEq.rfl)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hw : (resetRowWeight p.2 : ℂ) ≠ 0 := by
    exact_mod_cast (show resetRowWeight p.2 ≠ 0 by unfold resetRowWeight; positivity)
  simp only [spinTriple, resetComovingLeg, weightAmp, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_inv]
  change (resetRowWeight p.2 : ℂ) * _ * _ *
    ((resetRowWeight p.2 : ℂ)⁻¹ * _) * _ = _
  field_simp

private theorem resetSpinRow_squareSum (b : WhiteBasis) {K : Shell 3 → ℂ}
    (a j k : Component) {f : Amp} (hf : MemLp (firstLeg a K f) 2 volume) :
    ∃ v : ℕ → realFrameSpace,
      (∀ d : ℕ, ∀ x : realFrameSpace, ⟪x, v d⟫_ℝ =
        (∫ p, spinTriple a j k K f (frameRep x) (Boson.frame b d) p).re) ∧
      ∀ n : ℕ, ∑ d ∈ Finset.range n, ‖v d‖ ^ 2 ≤ ∫ p, ‖firstLeg a K f p‖ ^ 2 := by
  classical
  choose v hv using fun d : ℕ => spinPlaneRow_exists a j k hf (frame_real b |>.1 d).1
  refine ⟨v, hv, fun n => ?_⟩
  obtain ⟨hS, hB⟩ := spinTriple_hs_of_firstLeg a j k (frame_real b) hf
  let F (di : ℕ × ℕ) := ‖∫ p, spinTriple a j k K f (Boson.frame b di.2) (Boson.frame b di.1) p‖ ^ 2
  have hFS : Summable F := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hS
  have hFB : (∑' di, F di) ≤ ∫ p, ‖firstLeg a K f p‖ ^ 2 :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq _).trans_le hB
  have hrow (d : ℕ) : (∑' i, ‖⟪b i, v d⟫_ℝ‖ ^ 2) = ‖v d‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    simpa only [real_inner_comm (b _) (v d), pow_two,
      real_inner_self_eq_norm_sq] using b.tsum_inner_mul_inner (v d) (v d)
  have h₁ (d : ℕ) : ‖v d‖ ^ 2 ≤ ∑' i, F (d,i) := by
    rw [← hrow]
    apply (b.orthonormal.inner_products_summable (v d)).tsum_le_tsum _
      (hFS.prod_factor d)
    intro i
    rw [hv d (b i)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _
  calc
    _ ≤ ∑ d ∈ Finset.range n, ∑' i, F (d,i) := Finset.sum_le_sum fun d _ => h₁ d
    _ ≤ ∑' d, ∑' i, F (d,i) :=
      hFS.prod.sum_le_tsum _ (fun d _ => tsum_nonneg fun i => sq_nonneg _)
    _ ≤ _ := (hFS.tsum_prod' hFS.prod_factor).symm.trans_le hFB

/-- The actual comoving coefficient slice has weighted real Riesz rows.
The scalar and graph estimates share the same squared kernel cost. -/
theorem resetComovingSlice {c : Constants} (A : Shear c) (b : WhiteBasis) {C L : ℝ}
    (hL : 0 < L) {K : Shell 3 → Spins 3 → ℂ}
    (hm : ∀ a, Measurable fun k => K k a)
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k)
    (hCoeff : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (head : ℕ)
    (hF : ∀ a : Component, Integrable (fun p : Space3 =>
      (1 + ‖p‖ ^ 2) ^ 2 * ‖Boson.frame b head p a‖ ^ 2)) :
    let M := (Fintype.card (Spins 3) : ℝ) *
      (resetRowCost C L * ∑ a : Spins 3, resetMoment (Boson.frame b head) (a 0))
    ∃ u : ℕ → whiteWeightedDomain (whiteGraphWeight c.hbar),
      (∀ i d : ℕ, ⟪b i, (u d).val⟫_ℝ =
        A.A (resetDilateReal hL (b head)) (resetDilateReal hL (b i))
          (resetDilateReal hL (b d))) ∧
      (∀ n, ∑ d ∈ Finset.range n, whiteGraphSize (whiteGraphWeight c.hbar) (u d) ^ 2 ≤
        (2 + c.hbar) ^ 2 * M) ∧
      (∀ n, ∑ d ∈ Finset.range n, ‖(u d).val‖ ^ 2 ≤ M) := by
  classical
  dsimp only
  let N : ℝ := Fintype.card (Spins 3)
  let f := Boson.frame b head
  let M := N * (resetRowCost C L * ∑ a : Spins 3, resetMoment f (a 0))
  have hh := c.quantum.le
  have hplane (a : Spins 3) := resetComovingLeg_mass A.cut hL a (hm a)
    (fun k => hK k a) (f := f) (frame_real b |>.1 head).1 (hF (a 0))
  choose v hv hnorm using fun a : Spins 3 => resetSpinRow_squareSum b (a 0) (a 1) (a 2) (hplane a).1
  let V (d : ℕ) := ∑ a : Spins 3, v a d
  have hV (n : ℕ) : ∑ d ∈ Finset.range n, ‖V d‖ ^ 2 ≤ M := by
    calc
      _ ≤ ∑ d ∈ Finset.range n, N * ∑ a : Spins 3, ‖v a d‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro d _
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          (by simpa only [N, Finset.card_univ] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖v a d‖))
      _ = N * ∑ a : Spins 3, ∑ d ∈ Finset.range n, ‖v a d‖ ^ 2 := by
        calc
          _ = N * ∑ d ∈ Finset.range n, ∑ a : Spins 3, ‖v a d‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
          _ = _ := congrArg (N * ·) Finset.sum_comm
      _ ≤ M := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => (hnorm a n).trans (hplane a).2
  choose hdom hbase hgraph using fun d => resetInverseWeight_graph hh (V d)
  let u (d : ℕ) : whiteWeightedDomain (whiteGraphWeight c.hbar) :=
    ⟨resetInverseWeight (V d), hdom d⟩
  have hEq (i d : ℕ) : ⟪b i, (u d).val⟫_ℝ =
      A.A (resetDilateReal hL (b head)) (resetDilateReal hL (b i))
        (resetDilateReal hL (b d)) := by
    change ⟪b i, resetInverseWeight (V d)⟫_ℝ = _
    rw [resetInverseWeight_inner, resetComovingTrilinear_eq A hL hCoeff]
    simp only [V, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show ⟪resetInverseWeight (b i), v a d⟫_ℝ = _ from (hv a d (resetInverseWeight (b i)))]
    exact congrArg Complex.re (resetComovingLeg_unweight a f (b i) (b d))
  exact ⟨u, hEq, fun n => (Finset.sum_le_sum (fun d _ =>
    (pow_le_pow_left₀ (by unfold whiteGraphSize; positivity) (hgraph d) 2).trans_eq (mul_pow ..))).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hV n) (sq_nonneg _)),
    fun n => (Finset.sum_le_sum (fun d _ => pow_le_pow_left₀ (norm_nonneg _) (hbase d) 2)).trans (hV n)⟩

end QG.Scalar.Laboratory

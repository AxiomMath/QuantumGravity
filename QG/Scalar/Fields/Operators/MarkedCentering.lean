import QG.Scalar.Fields.Operators.MarkedGaussian
import QG.Spectral.Forms

/-! The measured centering in the ordered field tests is the vacuum
expectation of the fitted, dilated quadrature. The identities here
transport its maximal graph, including all domains of the ordered product. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

theorem marked_dilated_graph (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (v y : x.H.E) :
    Graph (w.Φ (dilate L f)).operator v (L • y) ↔
      Graph (w.Φ (responseProbe L f)).operator v y := by
  have h₀ := w.physical _ (dilate_valid hL hf)
  have h₁ := w.physical (responseProbe L f) (line_valid (dilate_valid hL hf) L⁻¹)
  have hline (t : ℝ) : t • dilate L f = (L * t) • responseProbe L f := by
    rw [responseProbe, smul_smul, mul_comm L, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  rw [← h₀.2, ← h₁.2]
  constructor
  · intro h
    have h' := (show HasDerivAt (fun t => w.W (t • dilate L f) v)
        (Complex.I • L • y) (L⁻¹ * 0) from by simpa only [mul_zero] using h).scomp
      0 (hasDerivAt_const_mul L⁻¹)
    have heq (t : ℝ) : (L⁻¹ * t) • dilate L f = t • responseProbe L f := by
      rw [responseProbe, smul_smul, mul_comm]
    convert h' using 1
    · ext t
      change w.W (t • responseProbe L f) v = w.W ((L⁻¹ * t) • dilate L f) v
      rw [heq]
    · rw [smul_comm L⁻¹ Complex.I (L • y), smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  · intro h
    have h' := (show HasDerivAt (fun t => w.W (t • responseProbe L f) v)
        (Complex.I • y) (L * 0) from by simpa only [mul_zero] using h).scomp
      0 (hasDerivAt_const_mul L)
    convert h' using 1
    · ext t
      change w.W (t • dilate L f) v = w.W ((L * t) • responseProbe L f) v
      rw [hline]
    · exact smul_comm _ _ _

private theorem affineFieldGraph {H : Hilbert} (A : Spectrum H) {L : ℝ} (hL : L ≠ 0)
    (m : ℝ) (v y : H.E) :
    Graph (A.mult fun z => (L * (z - m) : ℝ)) v (L • (y - m • v)) ↔
      Graph A.operator v y := by
  let g : ℝ → ℂ := fun z => ((z - m : ℝ) : ℂ)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have he : (fun z : ℝ => ((L * (z - m) : ℝ) : ℂ)) = (L : ℂ) • g := by
    ext z
    simp [g]
  rw [he]
  have hshift : Graph (A.mult g) v (y - m • v) ↔ Graph A.operator v y := by
    simpa only [g, sub_eq_add_neg, neg_smul] using shiftGraph A (-m) v y
  rw [← hshift]
  constructor
  · intro h
    have h' := graphSmul (hg.const_smul (L : ℂ)) h ((L⁻¹ : ℝ) : ℂ)
    have heq : ((L⁻¹ : ℝ) : ℂ) • (L : ℂ) • g = g := by
      rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL),
        one_smul]
    have hey : ((L⁻¹ : ℝ) : ℂ) • (L • (y - m • v)) = y - m • v := by
      rw [Complex.coe_smul, smul_smul, inv_mul_cancel₀ hL, one_smul]
    rwa [heq,hey] at h'
  · intro h
    simpa only [Complex.coe_smul] using graphSmul hg h (L : ℂ)

/-- Multiplying the macroscopic quadrature by the length and subtracting
the fitted scalar gives the same maximal graph as moving the amplitude
to the dilated microscopic line and subtracting that scalar. -/
theorem marked_affine_graph (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (m : ℝ) (v y : x.H.E) :
    Graph ((w.Φ (responseProbe L f)).mult fun z => (L * (z-m) : ℝ)) v y ↔
      Graph (shifted (w.Φ (dilate L f)) (L*m)) v y := by
  let z := L⁻¹ • y + m • v
  have hy : L • (z - m • v) = y := by
    dsimp [z]
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hy' : L • z + -(L*m) • v = y := by
    rw [← hy, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  nth_rw 1 [← hy]
  rw [affineFieldGraph _ hL.ne']
  nth_rw 1 [← hy']
  exact ((by simpa only [shifted, sub_eq_add_neg] using
    shiftGraph (w.Φ (dilate L f)) (-(L*m)) v (L • z)) :
    Graph (shifted (w.Φ (dilate L f)) (L*m)) v (L • z + -(L*m) • v) ↔
      Graph (w.Φ (dilate L f)).operator v (L • z)).trans
        (marked_dilated_graph w hL hf v z) |>.symm

/-- One true-mean centered letter in the original ordered list is
equivalent to one pulled-back graph on comoving inputs. The measured
scalar is taken on the original physical vacuum column. -/
theorem marked_centered_evaluates (w : Field x) {L : ℝ} (hL : 0 < L)
    (a : History × Amp) (ha : Amplitude a.2) (v y : x.H.E) :
    QG.Targets.Evaluates (centered w L a) (x.F.scaling L v) (x.F.scaling L y) ↔
      let P := (x.F.scaling L).trans (run w L a.1)
      Graph (shifted (w.Φ (dilate L a.2)) (L * Zmean w L a.1 a.2)) (P v) (P y) := by
  let P := run w L a.1
  let U := x.F.scaling L
  let A := (w.Φ (responseProbe L a.2)).mult fun z => (L * (z - Zmean w L a.1 a.2) : ℝ)
  have hf : QG.Targets.Evaluates (centered w L a) (U v) (U y) ↔ Graph A (P (U v)) (P (U y)) := by
    change QG.Targets.Evaluates [everywhere (unitaryOp P.symm), A, everywhere (unitaryOp P)]
      (U v) (U y) ↔ _
    constructor
    · rintro ⟨d, ⟨b, ⟨p, hp, hp'⟩, hb⟩, hd⟩
      change U v = p.val at hp
      have hp'' : P (U v) = b.val := by
        rw [hp]
        exact hp'
      have hd' : d.val = P (U y) := by
        change P.symm d.val = U y at hd
        rw [← hd, P.apply_symm_apply]
      exact ⟨hp'' ▸ b.property, by simpa only [hp'',← hd'] using hb⟩
    · rintro ⟨hb, hb'⟩
      refine ⟨⟨P (U y), trivial⟩, ⟨⟨P (U v),hb⟩, ⟨⟨U v,trivial⟩,rfl,rfl⟩, ?_⟩,?_⟩
      · exact hb'
      · exact P.symm_apply_apply (U y)
  exact hf.trans (marked_affine_graph w hL ha _ _ _)

/-- If the fitted microscopic subtraction has small vacuum graph error,
that same error controls the difference from subtraction by the actual
finite-length quantum mean. -/
theorem marked_mean_error (w : Field x) {L : ℝ} (hL : 0 < L)
    (a : History × Amp) (ha : Amplitude a.2) (m : ℝ) {y : x.H.E}
    (hy : Graph (shifted (w.Φ (dilate L a.2)) m) (run w L a.1 x.o) y) :
    |L * Zmean w L a.1 a.2 - m| ≤ ‖y‖ := by
  let v := run w L a.1 x.o
  let z := L⁻¹ • (y + m • v)
  have hv : ‖v‖ = 1 := ((run w L a.1).norm_map _).trans (vacuum_norm x)
  have hz : L • z + -m • v = y := by
    dsimp [z]
    rw [smul_smul,mul_inv_cancel₀ hL.ne',one_smul,neg_smul,← sub_eq_add_neg,
      add_sub_cancel_right]
  have hD : Graph (w.Φ (dilate L a.2)).operator v (L • z) :=
    (shiftGraph _ (-m) _ _).mp (by simpa only [hz,shifted,sub_eq_add_neg] using hy)
  have hR := (marked_dilated_graph w hL ha v z).mp hD
  have hInner : (⟪v,y⟫_ℂ).re = L * Zmean w L a.1 a.2 - m := by
    rw [← hz, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [operatorPair hR]
    simp [Zmean, rawMean, ScalarModel.firstMoment, v, sub_eq_add_neg]
  rw [← hInner]
  exact (Complex.abs_re_le_norm _).trans (by simpa only [hv,one_mul] using norm_inner_le_norm v y)

end QG.Scalar.Fields

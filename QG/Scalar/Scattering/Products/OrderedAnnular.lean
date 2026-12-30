import QG.Scalar.Scattering.Products.OrderedCrossingNorm
import QG.Scalar.Scattering.Products.OrderedRemovalLinear
import QG.Scalar.Scattering.Products.MarkCutBound

/-! A single small incident leg controls the operator on the other inputs.
Only the original vacuum estimate is needed, since the cut is symmetric. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private single_coherent_pair from QG.Scalar.Scattering.Products.PoleVacuumSingle
open private orderedInsert_add orderedInsert_smul from QG.Scalar.Scattering.Products.OrderedRemovalLinear

variable {c : Constants} {x : Realized c} (p : Packets x)
  {S : Sectors x.H} {T : Op x.H} {A : Shear c}
  (hT : OrderedVertex S A T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)

set_option maxHeartbeats 500000 in
include hT hF in
theorem OrderedVertex.opening_cut {g : Amp} (hg : Amplitude g) :
    orderedOpening S T (orderedShift S g) =
      (-Complex.I) • orderedSplit S 1 1 (cutLine A S B g - p.single g) := by
  have hi : orderedCount S 2 (T (orderedShift S g)) =
      (-Complex.I) • (cutLine A S B g - p.single g) := by
    apply eqByTotal (config_total S)
    intro u
    rw [← orderedCount_adjoint S 2, ContinuousLinearMap.adjoint_inner_right,
      inner_smul_right, inner_sub_right, (cutLine_spec A S B hg).2,
      single_coherent_pair p S hF hg (config_valid u), add_sub_cancel_left]
    change ⟪orderedPower S 2 u, T (orderedPower S 1 (shift g))⟫_ℂ = _
    have alg (a b : ℂ) : a * b = -Complex.I * (Complex.I * a * b) := by
      rw [← mul_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hT.diagonal]
    exact alg _ _
  rw [orderedOpening, ContinuousLinearMap.comp_apply, ← orderedSplit_count S 1 1, hi, map_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem orderedInsert_mark (S : Sectors x.H)
    (D : OrderedTensor x.H.E x.H.E →L[ℂ] E) (j : MarkKind) (g : Amp) :
    markComplex j (fun f => D ∘L orderedInsert (orderedShift S f)) g =
      D ∘L orderedInsert (markComplex j (orderedShift S) g) := by
  cases j <;> simp only [markComplex, markComponent, RCLike.real_smul_eq_coe_smul (K := ℂ),
    orderedInsert_add, orderedInsert_smul, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul]

include p B hT hF in
theorem OrderedVertex.mark_annular
    (D : OrderedTensor x.H.E x.H.E →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ r : realFrameSpace, ‖D ∘L orderedInsert (orderedPower S 1 r)‖ ≤
      C * ‖orderedOpening S T (orderedPower S 1 r)‖)
    (j : MarkKind) (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    ∃ K : ℝ, ∀ᶠ L in atTop, ∀ g : Amp, Amplitude g → inBand (a/L) (b/L) g →
      ‖D ∘L orderedInsert (markComplex j (orderedShift S) g)‖ ≤
        K * L ^ (-(1/2) : ℝ) * normAmp g := by
  let U := orderedSplit S 1 1
  refine ⟨2 * (C * ‖U‖), ?_⟩
  filter_upwards [cut_derivative_annular p A S B hF a b ha hb (1/2) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with L hL hpos g hg hband
  let d (u : Amp) := D ∘L orderedInsert (orderedShift S u)
  have h (u : Amp) (hu : Amplitude u) (hbu : inBand (a/L) (b/L) u) :
      ‖d u - 0‖ ≤ C * ‖U‖ * L ^ (-(1/2) : ℝ) * normAmp u := by
    have hd := hL u hu hbu _ (cutLine_spec A S B hu).1
    rw [show (-1 + 1/2 : ℝ) = -(1/2) by norm_num] at hd
    rw [sub_zero]
    refine (hD (shift u)).trans ?_
    change C * ‖orderedOpening S T (orderedShift S u)‖ ≤ _
    rw [OrderedVertex.opening_cut p hT B hF hu, norm_smul, norm_neg, Complex.norm_I, one_mul,
      mul_assoc (C * ‖U‖), mul_assoc C]
    exact mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg U))) hC
  have h0 : markComplex j (fun _ => (0 : x.H.E →L[ℂ] E)) g = 0 := by
    cases j <;> simp [markComplex, markComponent]
  have he := markComplex_sub_le_inBand d (fun _ => 0) h (by positivity) j hg hband
  rw [h0, sub_zero] at he
  rw [← orderedInsert_mark S D j g, mul_assoc 2 (C * ‖U‖)]
  exact he

end QG.Scalar.Scattering

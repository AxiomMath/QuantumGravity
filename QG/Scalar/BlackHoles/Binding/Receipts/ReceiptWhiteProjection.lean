import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
import QG.Scalar.Geometry.Normalization.RecenterShear

/-! The ordinary real white projection used in the physical receipt phase. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Binding.ReceiptWhiteProjection

open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear

variable {F : Barrier} {s : Span F} {R T a b : ℝ}

def axis (L : Catch s R T a b) (c : Constants) (H : Harmonics)
    (j : Fin L.count × Bool) : Amp :=
  whiteAxis (if j.2 then Complex.I • L.packet c H j.1 else L.packet c H j.1)

theorem axis_real (L : Catch s R T a b) (c : Constants) (H : Harmonics) (hR : 0 < R)
    (j : Fin L.count × Bool) : RealSection (axis L c H j) := by
  let f := if j.2 then Complex.I • L.packet c H j.1 else L.packet c H j.1
  have hf : Amplitude f := by
    dsimp only [f]
    split
    · exact amplitude_smul _ (ReceiptFrame.packet_valid L c H hR j.1)
    · exact ReceiptFrame.packet_valid L c H hR j.1
  have hr := shift_real hf
  have he : whiteAxis f = -(shiftAmp f) := by
    simpa only [neg_neg] using congrArg Neg.neg (negative_whiteAxis f)
  change RealSection (whiteAxis f)
  rw [he]
  exact ⟨amplitude_neg hr.1, by
    rw [← neg_one_smul ℂ (shiftAmp _), mate_smul_apply, map_neg, map_one]
    exact hr.2.const_smul (-1 : ℂ)⟩

variable (L : Catch s R T a b) (c : Constants) (H : Harmonics) (hR : 0 < R)

private def whiteVector (j : Fin L.count × Bool) : realFrameSpace :=
  realFrameOfAmp (axis L c H j) (axis_real L c H hR j)

/-- The real span of the literal white axes, including any dependencies. -/
def whiteSpan : Submodule ℝ realFrameSpace :=
  Submodule.span ℝ (Set.range (whiteVector L c H hR))

private instance : FiniteDimensional ℝ (whiteSpan L c H hR) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private instance : (whiteSpan L c H hR).HasOrthogonalProjection := by
  have hc := (whiteSpan L c H hR).closed_of_finiteDimensional
  let := hc.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Defined everywhere on amplitudes and orthogonal on real sections. -/
def project (v : Amp) : Amp :=
  if hv : RealSection v then
    frameRep ((whiteSpan L c H hR).orthogonalProjectionOnto (realFrameOfAmp v hv)
      : realFrameSpace)
  else 0

theorem project_rep (v : Amp) (hv : RealSection v) (u : realFrameSpace)
    (hu : frameRep u =ᵐ[volume] v) :
    project L c H hR v = frameRep ((whiteSpan L c H hR).starProjection u : realFrameSpace) := by
  have he : realFrameOfAmp v hv = u := Subtype.ext
    (frameRep_ext ((realFrameOfAmp_rep v hv).trans hu.symm))
  rw [project, dite_eq_left hv, he]
  rfl

private theorem frameRep_sum {ι : Type} (E : Finset ι) (d : ι → ℝ) (u : ι → realFrameSpace) :
    frameRep (∑ j ∈ E, d j • u j : realFrameSpace) =ᵐ[volume]
      ∑ j ∈ E, d j • frameRep (u j) := by
  induction E using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Submodule.coe_zero] using realFrame_rep_zero
  | @insert j E hj ih =>
    simp only [Finset.sum_insert hj]
    exact (frameRep_add _ _).trans ((frameRep_real_smul _ _).add ih)

theorem affected_project : affected L c H (project L c H hR) := by
  intro v hv
  let u := realFrameOfAmp v hv
  let E := whiteSpan L c H hR
  let : E.HasOrthogonalProjection := inferInstanceAs (whiteSpan L c H hR).HasOrthogonalProjection
  let p := E.orthogonalProjectionOnto u
  have hp : project L c H hR v = frameRep (p : realFrameSpace) := by
    rw [project, dite_eq_left hv]
  rw [hp]
  refine ⟨frameRep_real _, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp p.property
    refine ⟨d, ?_⟩
    rw [← hd]
    refine (frameRep_sum Finset.univ d _).trans ?_
    have he : ∀ᵐ k ∂volume, ∀ j, frameRep (whiteVector L c H hR j) k = axis L c H j k :=
      eventually_all.mpr fun j => realFrameOfAmp_rep _ (axis_real L c H hR j)
    filter_upwards [he] with k hk
    simp only [Finset.sum_apply, Pi.smul_apply, hk, axis]
  · intro j
    let z := whiteVector L c H hR j
    have hz : z ∈ E := Submodule.subset_span (Set.mem_range_self j)
    have hr := (frameRep_sub u (p : realFrameSpace)).trans
      ((realFrameOfAmp_rep v hv).sub EventuallyEq.rfl)
    change pairAmp (axis L c H j) (v - frameRep (p : realFrameSpace)) = 0
    calc
      _ = pairAmp (frameRep z) (frameRep (u - (p : realFrameSpace) : realFrameSpace)) :=
        (realFrame_pair_congr (realFrameOfAmp_rep _ (axis_real L c H hR j)) hr).symm
      _ = 0 := by
        have hOrth : ⟪z, (p : realFrameSpace)⟫_ℝ = ⟪z, u⟫_ℝ :=
          E.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨z, hz⟩ u
        rw [realFrame_pair_rep, inner_sub_right, hOrth, sub_self, Complex.ofReal_zero]

end QG.Scalar.Binding.ReceiptWhiteProjection

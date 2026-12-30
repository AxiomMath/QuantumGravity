import QG.Scalar.Laboratory.Resets.FiniteResetPhase
import QG.Scalar.Laboratory.Paths.PathCCR
import QG.Scalar.Fields.Operators.Extension

/-! One cut gauge on the entire four-pair physical reset plane. -/

noncomputable section

open Submodule Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson
open private pathLabel scaledAmplitude scaledAmplitude_valid scaledAmplitude_add
  from QG.Scalar.Laboratory.Paths.PathCCR

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

private theorem scaledAmplitude_smul (t : ℝ) (z : Label) :
    scaledAmplitude (c := c) L (t • z) = (t : ℂ) • scaledAmplitude (c := c) L z := by
  funext k i
  simp only [scaledAmplitude, amplitude_smul_label, dilate, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

private def resetWhiteDirection (R : Reset l r c) (L : ℝ) : Sum Paths.Slot Paths.Slot → realFrameSpace :=
  Sum.elim (fun i => shift (scaledAmplitude (c := c) L (R.q i)))
    (fun i => shift (scaledAmplitude (c := c) L (legLoad l r i)))

private theorem pathShift_mem (R : Reset l r c) (hL : 0 < L) (a b : Paths.Slot → ℝ) :
    shift (scaledAmplitude (c := c) L (pathLabel R a b)) ∈
      span ℝ (range (resetWhiteDirection R L)) := by
  let E := span ℝ (range (resetWhiteDirection R L))
  have hadd (z t : Label) :
      shift (scaledAmplitude (c := c) L (z+t)) =
        shift (scaledAmplitude (c := c) L z) + shift (scaledAmplitude (c := c) L t) := by
    rw [scaledAmplitude_add, shift_add (scaledAmplitude_valid hL z) (scaledAmplitude_valid hL t)]
  have hsmul (t : ℝ) (z : Label) :
      shift (scaledAmplitude (c := c) L (t • z)) = t • shift (scaledAmplitude (c := c) L z) := by
    rw [scaledAmplitude_smul, shift_smul t (scaledAmplitude_valid hL z)]
  have hi (i : Paths.Slot) :
      shift (scaledAmplitude (c := c) L (a i • R.q i + b i • legLoad l r i)) ∈ E := by
    rw [hadd, hsmul, hsmul]
    exact E.add_mem (E.smul_mem _ (subset_span ⟨Sum.inl i, rfl⟩))
      (E.smul_mem _ (subset_span ⟨Sum.inr i, rfl⟩))
  unfold pathLabel
  suffices ∀ s : Finset Paths.Slot,
      shift (scaledAmplitude (c := c) L (∑ i ∈ s, (a i • R.q i + b i • legLoad l r i))) ∈ E from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hd : dilate L (0 : Amp) = 0 := by
      funext k i
      simp [dilate]
    simp only [Finset.sum_empty, scaledAmplitude, amplitude_zero_label, hd, shift_zero, E,
      zero_mem]
  | insert i s h hmem =>
    rw [Finset.sum_insert h, hadd]
    exact E.add_mem (hi i) hmem

/-- The physical displacements along both quadratures of all four stored
paths use the same unitary gauge at each positive scale. The actual field
identification acts on the full carrier. -/
theorem physicalPath_cutGauge (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (A : Shear c) (S : Sectors x.H) (e : WhiteBasis)
    (hcut : x.θ.boundary = A.boundary S e) :
    ∃ V : Unitary x.H x.H, ∀ a b : Paths.Slot → ℝ, ∀ v : x.H.E,
      let f := dilate L (amplitude c.hbar (∑ i, (a i • R.q i + b i • legLoad l r i)))
      displacement w R L a b (x.J v) = x.J (V (S.displacement f (V.symm v))) := by
  obtain ⟨V, hV⟩ := resetGauge_on_finite_directions A e S (resetWhiteDirection R L)
  refine ⟨V, fun a b v => ?_⟩
  let f := scaledAmplitude (c := c) L (pathLabel R a b)
  change w.W f (x.J v) = x.J (V (S.displacement f (V.symm v)))
  rw [Fields.field_action x A S e hcut w (scaledAmplitude_valid hL (pathLabel R a b))]
  exact congrArg x.J (hV f (scaledAmplitude_valid hL (pathLabel R a b)) (pathShift_mem R hL a b) v).symm

end QG.Scalar.Laboratory

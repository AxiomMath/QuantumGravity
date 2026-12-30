import QG.Scalar.Laboratory.Resets.PathResetGauge
import QG.Scalar.Laboratory.Paths.PathFactor
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Boson.WhiteActions

/-! Ordinary and physical descriptions of the same reset plane. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition

open private unitary_displacement from QG.Boson.WhiteActions
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor

private theorem scaling_displacement {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.scaling L (S.displacement f v) = S.displacement (dilate L f) (S.scaling L v) := by
  apply unitary_displacement S (S.scaling L) (dilate L) (dilate_valid hL) _
    (dilate_pair hL) (fun hf => S.scalingLaw L hL _ hf) hf
  intro a b
  funext k i
  simp only [dilate, Pi.add_apply, mul_add]

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

/-- The comoving ordinary split and the reached physical split share the
same memory and spectator. The carrier identification includes the scaled
cut gauge and sends every ordinary Weyl of the reset plane to the physical
operator, on each input vector. -/
theorem physicalPath_commonSplits (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (A : Shear c) (S : Sectors x.H) (e : WhiteBasis)
    (hcut : x.θ.boundary = A.boundary S e) :
    ∃ (K : Hilbert) (F : Split pathMemory K x.H) (V : Unitary x.H x.H),
      let T := (S.scaling L).trans (V.trans x.J)
      let E := Records.transportSplit F T
      ∀ a b : Paths.Slot → ℝ,
        let f := amplitude c.hbar (∑ i, (a i • R.q i + b i • legLoad l r i))
        F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b) ∧
        E.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (S.displacement f) ∧
        ∀ v : x.H.E, displacement w R L a b (T v) = T (S.displacement f v) := by
  obtain ⟨K, F, hF⟩ := physicalPath_split w R hL
  obtain ⟨V, hV⟩ := physicalPath_cutGauge w R hL A S e hcut
  refine ⟨K, F, V, fun a b => ?_⟩
  let f := amplitude c.hbar (∑ i, (a i • R.q i + b i • legLoad l r i))
  let T := (S.scaling L).trans (V.trans x.J)
  have ht (v : x.H.E) : displacement w R L a b (T v) = T (S.displacement f v) := by
    change displacement w R L a b (x.J (V (S.scaling L v))) =
      x.J (V (S.scaling L (S.displacement f v)))
    rw [hV a b, V.symm_apply_apply, scaling_displacement S hL (amplitude_valid c.quantum _)]
  refine ⟨hF a b, ?_, ht⟩
  ext v
  change (Records.transportSplit F T).left.pull (unitaryOp (pathMemoryWeyl a b)) v =
    S.displacement f v
  simp only [Records.transportSplit, transported_apply, hF a b]
  change T.symm (displacement w R L a b (T v)) = S.displacement f v
  rw [ht, T.symm_apply_apply]

end QG.Scalar.Laboratory

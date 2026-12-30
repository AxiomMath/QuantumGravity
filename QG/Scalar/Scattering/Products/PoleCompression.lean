import QG.Scalar.Scattering.Products.SingleOperator
import QG.Scalar.Scattering.Products.PoleMultiplier
import QG.Scalar.Scattering.Products.MarkComplexMotion

/-! The count-one compression of the equivariant pole column. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private countOne_idempotent from QG.Scalar.Scattering.Products.SingleOperator

variable {c : Constants} {x : Realized c}

/-- The induced residue on physical amplitudes and the identities used by the pole argument. -/
structure PoleCompression (p : Packets x) (D : Amp → x.H.E) (z : Amp → Amp) : Prop where
  valid : ∀ g, Amplitude g → Amplitude (z g)
  projection : ∀ g, Amplitude g → x.F.number.P {1} (D g) = p.single (z g)
  linear : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
    z (a • g + h) =ᵐ[volume] a • z g + z h
  multiplier : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
    z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k
  congr : ∀ g h, Amplitude g → Amplitude h → g =ᵐ[volume] h → z g =ᵐ[volume] z h
  bound : ∀ g, Amplitude g → normAmp (z g) ≤ (17/16 : ℝ) * normAmp g
  motion : ∀ (M : RadialMotion) g, Amplitude g → z (M.label g) =ᵐ[volume] M.label (z g)

theorem exists_poleCompression (p : Packets x) (D : Amp → x.H.E)
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ, D (a • g + h) = a • D g + D h)
    (hc : ∀ g h, Amplitude g → Amplitude h → g =ᵐ[volume] h → D g = D h)
    (hb : ∀ g, Amplitude g → ‖D g‖ ≤ (17/16 : ℝ) * normAmp g)
    (hm : ∀ (M : RadialMotion) g, Amplitude g → M.act x (D g) = D (M.label g)) :
    ∃ z, PoleCompression p D z := by
  let P := x.F.number.P {1}
  have hP : IsStarProjection P :=
    ⟨countOne_idempotent x, x.F.number.symm _ (measurableSet_singleton _)⟩
  have hRange (g : Amp) : ∃ f, Amplitude f ∧ P (D g) = p.single f :=
    (single_range p (P (D g))).1 (DFunLike.congr_fun (countOne_idempotent x) (D g))
  choose z hz hProjection using hRange
  have hLinear (g h : Amp) (hg : Amplitude g) (hh : Amplitude h) (a : ℂ) :
      P (D (a • g + h)) = a • P (D g) + P (D h) := by
    rw [hl g h hg hh a, map_add, map_smul]
  have hBound (g : Amp) (hg : Amplitude g) : ‖P (D g)‖ ≤ (17/16 : ℝ) * normAmp g := by
    have hContract : ‖P (D g)‖ ≤ ‖D g‖ := by
      simpa only [one_mul] using P.le_of_opNorm_le (hP.norm_le P) (D g)
    exact hContract.trans (hb g hg)
  have hMotion (M : RadialMotion) (g : Amp) (hg : Amplitude g) :
      M.act x (P (D g)) = P (D (M.label g)) :=
    (M.number_commute (measurableSet_singleton 1) (D g)).symm.trans (congrArg P (hm M g hg))
  obtain ⟨T, _, hT, hTP⟩ :=
    exists_singleOperator p (fun g => P (D g)) hLinear (by norm_num) hBound
  have hTSpatial : ∀ y v, T (freeTranslation x (0, y) v) =
      freeTranslation x (0, y) (T v) := by
    apply singleOperator_spatial p T hTP
    intro y g hg
    let M := RadialMotion.spatial y
    change T (M.act x (p.single g)) = M.act x (T (p.single g))
    rw [M.single p hg, hT _ (M.label_valid hg), hT g hg]
    exact (hMotion M g hg).symm
  refine ⟨z, {
    valid := fun g _ => hz g
    projection := fun g _ => hProjection g
    linear := ?_
    multiplier := residue_multiplier p T hTSpatial z (fun g _ => hz g)
      (fun g hg => (hT g hg).trans (hProjection g))
    congr := ?_
    bound := ?_
    motion := ?_ }⟩
  · intro g h hg hh a
    apply (single_eq_iff p (hz _) (amplitude_add (amplitude_smul a (hz g)) (hz h))).1
    rw [← hProjection _, single_linear p (hz g) (hz h), hLinear g h hg hh a,
      hProjection g, hProjection h]
  · intro g h hg hh he
    apply (single_eq_iff p (hz g) (hz h)).1
    rw [← hProjection g, ← hProjection h, hc g h hg hh he]
  · intro g hg
    rw [← single_norm p (hz g), ← hProjection g]
    exact hBound g hg
  · intro M g hg
    apply (single_eq_iff p (hz (M.label g)) (M.label_valid (hz g))).1
    rw [← hProjection _, ← M.single p (hz g), ← hProjection g]
    exact (hMotion M g hg).symm

end QG.Scalar.Scattering

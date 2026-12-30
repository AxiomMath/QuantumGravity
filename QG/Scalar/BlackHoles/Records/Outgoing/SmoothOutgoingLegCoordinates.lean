import QG.Canonical.BlackHoles.ReferenceShell

/-! Splitting one measured coordinate from the seven spectator momenta. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH

def splice (i : Fin 8) : (Space3 × Shell 7) ≃ᵐ Shell 8 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Space3) i).symm

@[simp] theorem splice_same (i : Fin 8) (p : Space3 × Shell 7) : splice i p i = p.1 := by
  simp [splice]

@[simp] theorem splice_succAbove (i : Fin 8) (p : Space3 × Shell 7) (j : Fin 7) :
    splice i p (i.succAbove j) = p.2 j := by
  simp [splice]

theorem splice_preserving (i : Fin 8) :
    MeasurePreserving (splice i) ((volume : Measure Space3).prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ => Space3) i).symm

@[fun_prop] theorem splice_continuous (i : Fin 8) : Continuous (splice i) := by
  apply continuous_pi
  refine (Fin.forall_iff_succAbove (P := fun j => Continuous (fun p : Space3 × Shell 7 =>
    splice i p j)) i).mpr ⟨?_, fun l => ?_⟩
  · simpa only [splice_same] using (continuous_fst : Continuous (Prod.fst : Space3 × Shell 7 → Space3))
  · simpa only [splice_succAbove, Function.comp_def] using (continuous_apply l).comp
      (continuous_snd : Continuous (Prod.snd : Space3 × Shell 7 → Shell 7))

/-- Measured-leg inverse Fourier integral, with spectator momenta
unchanged. Its three-dimensional normalization is used outside the
integral in the squared-norm statement. -/
def partialWave (c : Constants) (i : Fin 8) (f : Shell 8 → ℂ) (x : Space3) (q : Shell 7) : ℂ :=
  ∫ k : Space3, cis (c.length * ⟪k, x⟫_ℝ) * f (splice i (k,q))

end QG.Scalar.Records.SmoothOutgoingHard

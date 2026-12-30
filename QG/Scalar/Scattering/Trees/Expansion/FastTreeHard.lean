import QG.Scalar.Scattering.Trees.Expansion.FastTreeTight
import QG.Scalar.Scattering.Trees.Expansion.FastTreePresent
import QG.Scalar.Scattering.Trees.Expansion.FastTreeFlatPair
import QG.Scalar.Scattering.Trees.Expansion.FastTreeSpinSum
import QG.Scalar.Scattering.Trees.Expansion.FastTreeThird

/-! The four degree-three pairings of the physical columns, including
the two extreme cuts, at independently diverging scaled dates. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting DatedFlightColumns

/-- Both choices of which end carries the scalar pair. The vertex
labels include all the finite colour prefixes chosen along a sequence. -/
theorem FastTreeDecay.onHard (c : Constants) (D : RareGapCut) :
    FastTreeDecay.OnHard c D := by
  intro P Q hard F G hF hG hsc htt a t ht ha out u v hu hv
  refine FastTreeDecay.of_branches
    (fun j => (ordered_rescale c _ (ha j) _ (hF.1 _ (hu j)).2.1).1)
    (fun j => (ordered_rescale c _ (ha j) _ (hG.1 _ (hv j)).2.1).1) ?_ ?_ ?_
  · intro j k i hi
    simp only [cartesian,rescalePacket,hsc _ (hu j) _ _ hi,mul_zero,zero_div]
  · intro j k i hi
    simp only [cartesian,rescalePacket,htt _ (hv j) _ _ hi,mul_zero,zero_div]
  · intro i w hi hb
    exact FastTreeFlat.pair c D FastTreeTrace.present ht ha out hard hF hG hu hv
      i w hi (hb.flat hi)

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

theorem DatedThirdLimit.physical
    (A : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ i : Fin 3 → MarkKind, DatedFlightColumns z S T i)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i)) :
    DatedThirdLimit z (cubicEnd A Γ) (cubicEnd B Γ) :=
  .of_walks A B hT white hF hs hd hΓ hU hl (FastTreeDecay.onHard c _)

end QG.Scalar.Scattering

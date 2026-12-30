import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBranch
import QG.Scalar.Scattering.Trees.Expansion.FastTreeSpinSum
import QG.Scalar.Scattering.Trees.Expansion.FastTreeReadout

/-! At a fast pair of dates all three cuts through the two operations
give vanishing normalized inner products. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {P Q : Set (Shell 2)}
    {F : Set (Sector 2)} {a : ℕ → ℝ} {t : ℕ → Dates} {u v : ℕ → Sector 2}

theorem softMark_second (D : RareGapCut) (hF : x.F = S.fock c.hbar) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    (hu : ∀ j, u j ∈ F) (hv : ∀ j, supported Q (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1) (X Y : ℕ → ℕ → x.H.E) :
    let U := fun j => cartesian c (rescalePacket (a j) (u j))
    let V := fun j => cartesian c (rescalePacket (a j) (v j))
    let r := fun j => (t j).incoming
    let s := fun j => (t j).outgoing
    (∀ k m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (r j) (U j)) k
      (fun j _ => S.wave m (x.F.free (r j) (X j k)))) →
    (∀ k m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (s j) (V j)) k
      (fun j _ => S.wave m (x.F.free (s j) (Y j k)))) →
    Tendsto (fun j => datedSecond (X j) (Y j) / (a j : ℂ)^2) atTop (𝓝 0) := by
  intro U V r s hx hy
  have ho (j) := hard_cartesian c hard (hf.1 _ (hu j)).1 (hv j)
  have hu' (j) : FastTreeL2 (U j) := (ordered_rescale c _ (ha j) _ (ho j).1).1
  have hv' (j) : FastTreeL2 (V j) := (ordered_rescale c _ (ha j) _ (ho j).2).1
  have hbranch := softMark_branch D hard hf ht ha hu hv hn
  have hpair (d e : ℕ) (hde : d + e = 2) :
      Tendsto (fun j => ⟪Y j e,X j d⟫_ℂ / (a j : ℂ)^2) atTop (𝓝 0) := by
    refine FastTreeWalk.pair_readout (D := D) (r := r) (s := s) (d := d) (e := e) ?_
      hF hu' hv' _ _ (hx d) (hy e)
    intro m v w h₁ h₂
    exact h₁.spin_pair h₂ hde hu' hv' (initial := fun _ => True)
      (fun _ _ _ he => (he trivial).elim) hbranch
  simpa only [add_zero,← add_div,datedSecond] using
    ((hpair 2 0 rfl).add (hpair 1 1 rfl)).add (hpair 0 2 rfl)

end QG.Scalar.Scattering

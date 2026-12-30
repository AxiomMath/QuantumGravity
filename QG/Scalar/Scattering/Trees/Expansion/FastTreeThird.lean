import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearWalk
import QG.Scalar.Scattering.Trees.Expansion.FastTreeReadout
import QG.Scalar.Scattering.Trees.Expansion.DatedCubicLimit

/-! Reduction of the four physical terms to Cartesian words with
one intermediate clock. The expansion may choose any sufficiently
long colour prefix separately at each packet scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting DatedFlightColumns

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

/-- Uniformity over hard families in the sequential form needed by
the two marked amplitudes. -/
def FastTreeDecay.OnHard (c : Constants) (D : RareGapCut) : Prop :=
  ∀ P Q, Hard P Q → ∀ F G, SmoothPackets c F P → SmoothPackets c G Q →
  (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
  ∀ a t, fastDates a t → (∀ l, 0 < a l) → ∀ out : Bool,
  ∀ (u : ℕ → Sector 2) (v : ℕ → Sector 3), (∀ l, u l ∈ F) → (∀ l, v l ∈ G) →
    FastTreeDecay c D a (fun l => if out then (t l).outgoing else (t l).incoming)
      (fun l => if out then (t l).incoming else (t l).outgoing)
      (fun l => cartesian c (rescalePacket (a l) (u l)))
      (fun l => cartesian c (rescalePacket (a l) (v l)))

private theorem choose_prefix {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ j in atTop, ∀ᶠ M in atTop, P j M) : ∃ M : ℕ → ℕ, ∀ᶠ j in atTop, P j (M j) := by
  classical
  refine ⟨fun j => if g : ∃ n, P j n then g.choose else 0,?_⟩
  filter_upwards [h] with j hj
  rw [dite_eq_left hj.exists]
  exact hj.exists.choose_spec

theorem DatedThirdLimit.of_walks
    (A : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ i : Fin 3 → MarkKind, DatedFlightColumns z S T i)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    (h : FastTreeDecay.OnHard c (datedGapCut c W j₀ windows.d)) :
    DatedThirdLimit z (cubicEnd A Γ) (cubicEnd B Γ) := by
  intro P Q hard F G hf hg hsc htt δ ρ hδ hρ hp hq a t ht ha out u v hu hv
    i l price Y Y' r s X Z'
  have h₂ := cubicEnd_finite (d := 3) (K := 6) (by decide) A i hT white hF hs hΓ hU hl
    hard.1 hf hδ hρ hp false (fun u hu q s hn a => by
      exact of_not_not fun he => hn (hsc _ hu q s fun h => he (h a)))
  have h₃ := cubicEnd_finite (d := 3) (K := 6) (by decide) B l hT white hF hs hΓ hU hl
    hard.2.1 hg hδ hρ hq true (fun v hv q s hn a => by
      exact fun he => hn (htt _ hv q s ⟨a,he⟩))
  obtain ⟨M,hM⟩ := choose_prefix (ht.1.eventually
    ((h₂.and h₃).mono fun _ h' => h'.1.and h'.2))
  let U := fun j => rescalePacket (a j) (u j)
  let V := fun j => rescalePacket (a j) (v j)
  have hu' (j) := ordered_rescale c _ (ha j) _ (hf.1 _ (hu j)).2.1
  have hv' (j) := ordered_rescale c _ (ha j) _ (hg.1 _ (hv j)).2.1
  let R j := fastTreePrefix windows S clock (M j)
  let E j := finiteEnd A 6 (R j) (Y j) i (r j) (U j)
  let E' j := finiteEnd B 6 (R j) (Y' j) l (s j) (V j)
  refine (FastTreeDecay.third (h P Q hard F G hf hg hsc htt a t ht ha out u v hu hv)
    hF (fun j => (hu' j).1) (fun j => (hv' j).1) E E'
    (prefix_walk A hF hT hs hd hU 6 M Y r U hu' i)
    (prefix_walk B hF hT hs hd hU 6 M Y' s V hv' l)).congr' ?_
  filter_upwards [hM] with j hj
  have he (k) (hk : k ≤ 3) : X j k = E j k := hj.1 (Y j) (r j) _ (hu j) k hk
  have he' (k) (hk : k ≤ 3) : Z' j k = E' j k := hj.2 (Y' j) (s j) _ (hv j) k hk
  dsimp only [datedThird]
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 le_rfl,
    he' 0 (by decide),he' 1 (by decide),he' 2 (by decide),he' 3 le_rfl]

end QG.Scalar.Scattering

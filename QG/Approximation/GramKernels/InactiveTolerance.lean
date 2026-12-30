import QG.Approximation.GramKernels.InactiveScores

/-! Choose the inactive tolerance using only the word length and a bound for the active columns, before selecting a coherent expansion. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar}
    {C : Continuum c.hbar} {k j : ℕ} {V : ActivePlane} {L : LabelLists} {B δ ε : ℝ}

namespace Expansion

variable (E : Expansion (c := c) V C.D k)

def columnAt (i) (w : List Pulse) := (V.restrict (current C.D)).act w (E.sum i)

theorem fold_blend (hr : ∀ i a, (current C.D).ReadyAt (E.mode i a))
    (i t) (u v : List Pulse) :
    Script.blend (asScript (foldPair u v)) (E.weights i t)
        (E.dataAt i t (inputs (foldPair u v))) 0 = ⟪E.columnAt i u,E.columnAt t v⟫_ℂ := by
  have h (i) : (V.restrict (current C.D)).ReadyAt (E.sum i) :=
    V.ready (Snapshot.ReadyAt.sum (hr i) (E.coeff i)).1
  rw [E.active_blend hr,script_play,columnAt,columnAt,
    (V.law (D := C.D) C.skew).fold (h i) (h t)]

theorem active_within (hr : ∀ i a, (current C.D).ReadyAt (E.mode i a))
    (hb : ∀ i w, L.tested j w → ‖E.columnAt i w‖ ≤ B)
    (i t) {u v : List Pulse} (hu : L.tested j u) (hv : L.tested j v) :
    Script.Within (asScript (foldPair u v)) (E.weights i t)
      (E.dataAt i t (inputs (foldPair u v))) (B*B) := by
  intro s hs
  have h (i) : (V.restrict (current C.D)).ReadyAt (E.sum i) :=
    V.ready (Snapshot.ReadyAt.sum (hr i) (E.coeff i)).1
  obtain ⟨a,b,ha,hb',he⟩ := fold_sub (script_sub hs)
  rw [E.active_blend hr,he,← (V.law (D := C.D) C.skew).fold (h i) (h t)]
  have hm := hb i a (LabelLists.sub hu ha)
  exact (norm_inner_le_norm ..).trans (mul_le_mul hm (hb t b (LabelLists.sub hv hb'))
    (norm_nonneg _) ((norm_nonneg _).trans hm))

end Expansion

theorem inactive_tolerance (C : Continuum c.hbar) (j : ℕ) (B : ℝ) (he : 0 < ε) :
    ∃ η > 0, ∀ {V : ActivePlane} (E : Expansion (c := c) V C.D k),
      (∀ i a, (current C.D).ReadyAt (E.mode i a)) →
      (∀ i w, L.tested j w → ‖E.columnAt i w‖ ≤ B) →
      (∀ z ∈ L.pool j, FitsPlane V η z) →
      ∀ i t u v, L.tested j u → L.tested j v →
        dist (E.answer i t (foldPair u v)) ⟪E.columnAt i u,E.columnAt t v⟫_ℂ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Script.stable_all (j+j) (B*B) he
  have hs : Continuous (fun r : ℝ => temp c.hbar * (4 * (r * r))) := by fun_prop
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨η,hη,ht⟩ := (hp.and (((hs.tendsto 0).eventually_le_const (show temp c.hbar * (4 * ((0:ℝ) * 0)) < δ by simpa using hδ)).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨η,hη,fun E hr hb hc i t u v hu hv => ?_⟩
  have hw : (foldPair u v).length ≤ j+j := by
    rw [fold_length]
    exact Nat.add_le_add (LabelLists.pack hu).1 (LabelLists.pack hv).1
  rw [E.answer_blend,← E.fold_blend hr]
  exact h _ hw _ ((asScript_length _).le.trans hw) _ _ _ _ _ (E.active_within hr hb i t hu hv)
    ((outside_le c.quantum hη.le (FitsPlane.fold hu hv hc)).trans ht)

end QG.Approximation

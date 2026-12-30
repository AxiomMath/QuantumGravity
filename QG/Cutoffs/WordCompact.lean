import QG.Cutoffs.MovingStep
import QG.Cutoffs.Moving
import QG.Cutoffs.NumberCompact

/-! Identification of compact limits of all mixed words. First take
one common refinement for existence, then use the maximal graphs and
uniqueness on every refining ultrafilter with moving test parameters. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {c : Constants} {r : Regulator c} {a : Site}

def ProductBounds (r : Regulator c) (a : Site) (X : ℕ × Wall → Values (r.H a)) : Prop :=
  ∀ n (u : Mixed n) (K : Set (Sample n)), IsCompact K →
    BoundedPowers (degreeTail a r.series) (fun _ => number c.quantum (r.coordinates a))
      (fun m (z : K) => X m n u z)

namespace RawConvergence

variable (h : RawConvergence r a) {X : ℕ × Wall → Values (r.H a)} {Y : Values (r.H a)}
    {x : ℕ × Wall → (r.H a).E} {v : (r.H a).E}
    (hr : ∀ᶠ m in degreeTail a r.series, Runs (r.law a (some m)).dyn (X m) (x m))
    (hx : Tendsto x (degreeTail a r.series) (𝓝 v)) (hb : ProductBounds r a X)

include h hr hx hb in
private theorem moving
    (h₀ : ∀ n z, Y n [] z = v)
    (h₁ : ∀ n (b : Mark n) u z,
      Graph (action (r.law a none).dyn z b) (Y n u z) (Y n (b::u) z))
    (n : ℕ) (u : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    MovingLimit (degreeTail a r.series) (fun m (z : K) => X m n u z)
      (fun z => Y n u z) := by
  intro z
  dsimp only
  rw [tendsto_iff_ultrafilter]
  intro f hf
  have hm : Tendsto Prod.fst (degreeTail a r.series ×ˢ 𝓝 z) (degreeTail a r.series) := tendsto_fst
  have hz : Tendsto Prod.snd (degreeTail a r.series ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  replace hm := hm.mono_left hf
  replace hz := hz.mono_left hf
  induction u with
  | nil =>
    rw [h₀]
    exact (hx.comp hm).congr' ((hm.eventually hr).mono fun t ht => (ht.start n t.2.val).symm)
  | cons b u ih =>
    obtain ⟨w,hw⟩ := (hb n (b::u) K hK).extract f hm Prod.snd
    obtain ⟨C,_,hc⟩ := hb n u K hK 1
    simp only [Nat.cast_one] at hc
    have hg := h.step b hm hK hz ih hw ((hm.eventually hc).mono fun t ht => ht t.2)
      ((hm.eventually hr).mono fun t ht => ht.step n b u t.2)
    rwa [graphUnique hg (h₁ _ b u z)] at hw

include h hr hx hb in
theorem products :
    ∃ Y : Values (r.H a), Runs (r.law a none).dyn Y v ∧
      RawLimit (F := fun _ => r.H a) (degreeTail a r.series)
        (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) X Y := by
  let _ := degreeNonempty a r.series
  let f := Ultrafilter.of (degreeTail a r.series)
  have hm : Tendsto id f (degreeTail a r.series) := tendsto_id.mono_right (Ultrafilter.of_le _)
  have existsLimit (n : ℕ) (u : Mixed n) (z : Sample n) :
      ∃ y, Tendsto (fun m => X m n u z) f (𝓝 y) :=
    (hb n u {z} isCompact_singleton).extract f hm (fun _ => ⟨z,rfl⟩)
  choose Y hy using existsLimit
  have h₀ (n) (z : Sample n) : Y n [] z = v :=
    tendsto_nhds_unique (hy n [] z)
      ((hx.comp hm).congr' ((hm.eventually hr).mono fun _ h => (h.start _ z).symm))
  have h₁ (n) (b : Mark n) u z :
      Graph (action (r.law a none).dyn z b) (Y n u z) (Y n (b::u) z) := by
    obtain ⟨C,_,hc⟩ := hb n u {z} isCompact_singleton 1
    simp only [Nat.cast_one] at hc
    let t : ({z} : Set (Sample n)) := ⟨z,rfl⟩
    exact h.step b hm isCompact_singleton (tendsto_const_nhds (x := t)) (hy n u z) (hy n (b::u) z)
      ((hm.eventually hc).mono fun _ ht => ht t)
      ((hm.eventually hr).mono fun _ ht => ht.step n b u z)
  have hlim := h.moving hr hx hb h₀ h₁
  refine ⟨Y,⟨h₀,h₁,fun n u K hK => ?_⟩,fun n u K hK => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr (hlim n u K hK).continuous
  · let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (hlim n u K hK).uniform

end RawConvergence
end QG.Cutoffs

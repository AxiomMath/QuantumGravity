import QG.Witness.GraphPass
import QG.Witness.MovingActions

/-! Recover compact-uniform strong convergence of all successive
words from the bounded wait family and eventual upper bounds. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)} {Z : Values C.H}
    (hx : ∀ i, Runs (A.osc i).dyn (X i)) (hz : Runs C.D Z)

set_option synthInstance.maxSize 1024 in
theorem WordBounds.alongSample (hb : WordBounds A.grid.tail X)
    {a : ℕ → A.grid.Index} (ha : Tendsto a atTop A.grid.tail)
    {n : ℕ} {p : ℕ → Sample n} {z : Sample n} (hp : Tendsto p atTop (𝓝 z)) (w : Mixed n) :
    ∃ M : ℝ, ∀ᶠ i in atTop, ‖X (a i) n w (p i)‖ ≤ M := by
  obtain ⟨M,hM⟩ := hb n w _ hp.isCompact_insert_range
  exact ⟨M,(ha.eventually hM).mono fun i hi => hi _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

include hx hz

set_option synthInstance.maxSize 1024 in
theorem movingWords (h : WaitLimits A C J) (hb : WordBounds A.grid.tail X)
    {a : ℕ → A.grid.Index} (ha : Tendsto a atTop A.grid.tail)
    {n : ℕ} (w : Mixed n) {p : ℕ → Sample n} {z : Sample n} (hp : Tendsto p atTop (𝓝 z)) :
    Tendsto (fun i => J (a i) (X (a i) n w (p i))) atTop (𝓝 (Z n w z)) := by
  have hl (j : Fin n) : Tendsto (fun i => labelAt (p i) j) atTop (𝓝 (labelAt z j)) :=
    ((show Continuous fun v : Sample n => labelAt v j by unfold labelAt; fun_prop).tendsto _).comp hp
  induction w with
  | nil =>
    simp only [fun i => (hx i).start,hz.start]
    exact h.vacuum.comp ha
  | cons b w ih =>
    have hg (i) := (hx (a i)).step n b w (p i)
    have hg' (i) := (hx (a i)).step n b (b::w) (p i)
    have hk := hz.step n b w z
    have hk' := hz.step n b (b::w) z
    have hm := hb.alongSample ha hp (b::b::w)
    cases b with
    | energy =>
      have he : CharLimits (fun i => (A.osc (a i)).dyn.energy) C.D.energy
          (fun i => J (a i)) atTop := fun x t => (h.energy x t).comp ha
      exact graphPass he hg hg' hk hk' ih hm
    | gen j =>
      exact graphPass (movingField h ha hx hb (hl j)) hg hg' hk hk' ih hm
    | dir j =>
      have hd : Continuous fun v : Sample n => (v.1 j).2.1 := by fun_prop
      exact graphPass (movingField h ha hx hb ((hd.tendsto z).comp hp)) hg hg' hk hk' ih hm
    | heat j =>
      have hd : Continuous fun v : Sample n => ((v.1 j).2.2,v.2 j) := by fun_prop
      simp only [fun i => (hx i).heat j w,hz.heat]
      exact movingFlight h ha ((hd.tendsto z).comp hp) ih
    | disp j =>
      simp only [fun i => (hx i).disp j w,hz.disp]
      exact movingKick h ha hx hb (hl j) ih

theorem rawOfWaits (h : WaitLimits A C J) (hb : WordBounds A.grid.tail X) :
    RawLimit A.grid.tail J X Z := by
  intro n w B hB
  apply compactUniform hB (hz.regular n w B hB)
  intro z _
  let _ := gridCountable A.grid
  let _ := firstCountableSample n
  refine tendsto_iff_seq_tendsto.mpr fun p hp => ?_
  exact movingWords hx hz h hb (tendsto_fst.comp hp) w
    ((tendsto_snd.comp hp).mono_right nhdsWithin_le_nhds)

theorem rawIffWaits :
    RawLimit A.grid.tail J X Z ↔ WaitLimits A C J ∧ WordBounds A.grid.tail X :=
  ⟨fun h => ⟨h.waits hx hz.calibrated,boundsOfRaw hz h⟩,fun h => rawOfWaits hx hz h.1 h.2⟩

end QG.Witness

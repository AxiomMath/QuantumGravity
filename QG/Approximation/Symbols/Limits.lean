import QG.Approximation.Symbols.Tuning

/-! Pass to all the ordered products at once on one compact part of the conservation plane. -/

noncomputable section
open Set Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

abbrev Signals (g s a b : ℕ) :=
  SourceTensor → Slot g s → Box a b × Space3 → Entries

variable {d g s a b A K : ℕ} {L : ℝ} {D : Direction} {p : ℝ → Columns g s}
  {f : Signals g s a b}

structure SignalLimit (D : Direction) (A K : ℕ) (p : ℝ → Columns g s)
    (f : Signals g s a b) (L : ℝ) : Prop where
  continuous : ∀ j i, Continuous (f j i)
  limit : ∀ j i x, Tendsto (fun u : ℝ × (Box a b × Space3) =>
    tuned D A K u.1 (p u.1) j i u.2) (atTop ×ˢ 𝓝 x) (𝓝 (f j i x))
  supported : ∀ᶠ R in atTop, ∀ j i, ∀ θ : Box a b, ∀ k : Space3, L < ‖k‖ →
    tuned D A K R (p R) j i (θ,k) = 0

def coordinate (i : Fin (d+1)) (x : Box a b × Window d L) := polygon x.2.val i

theorem coordinate_continuous (i : Fin (d+1)) :
    Continuous (coordinate (a := a) (b := b) (L := L) i) :=
  (continuous_apply i).comp (polygon_continuous.comp (continuous_subtype_val.comp continuous_snd))

variable (c : Constants) (G : Pattern (d+1)) (t : Fin (d+1) → Fin (d+1))

theorem continuous_amplitude (j : SourceTensor) {X : Type} [TopologicalSpace X]
    {v w : X → Space3} {u : X → Entries} (hv : Continuous v) (hw : Continuous w)
    (hu : Continuous u) : Continuous fun x => amplitude c j (v x) (w x) (u x) := by
  have h := (amplitude_continuous c j).comp (hv.prodMk (hw.prodMk hu))
  simpa only [Function.comp_def] using h

theorem tendsto_amplitude (j : SourceTensor) {X : Type} {l : Filter X}
    {v w : X → Space3} {u : X → Entries} {r s : Space3} {e : Entries}
    (hv : Tendsto v l (𝓝 r)) (hw : Tendsto w l (𝓝 s)) (hu : Tendsto u l (𝓝 e)) :
    Tendsto (fun x => amplitude c j (v x) (w x) (u x)) l (𝓝 (amplitude c j r s e)) := by
  have h := ((amplitude_continuous c j).tendsto (r,s,e)).comp (hv.prodMk_nhds (hw.prodMk_nhds hu))
  simpa only [Function.comp_def] using h

def responses (L : ℝ) (f : Signals g s a b) (h : ∀ j i, Continuous (f j i)) :
    Responses d g s a b L :=
  fun z => ⟨fun x => ∏ i, amplitude c (G.field i) (coordinate i x) (coordinate (t i) x)
    (f (G.field i) (z i) (x.1,coordinate i x)),continuous_finsetProd _ fun i _ =>
      continuous_amplitude c (G.field i) (coordinate_continuous i)
        (coordinate_continuous (t i)) (by
          have hc := (h (G.field i) (z i)).comp
            (continuous_fst.prodMk (coordinate_continuous (a := a) (b := b) (L := L) i))
          simpa only [Function.comp_def] using hc)⟩

theorem SignalLimit.factor (h : SignalLimit D A K p f L)
    (x : Box a b × Window d L) (i : Fin (d+1)) (y : Slot g s) :
    Tendsto (fun u : ℝ × (Box a b × Window d L) =>
      tuned D A K u.1 (p u.1) (G.field i) y (u.2.1,coordinate i u.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (f (G.field i) y (x.1,coordinate i x))) := by
  have ht := ((coordinate_continuous i).tendsto x).comp (tendsto_snd (f := atTop (α := ℝ)))
  have hp := (h.limit (G.field i) y (x.1,coordinate i x)).comp
    (tendsto_fst.prodMk (((continuous_fst.tendsto x).comp tendsto_snd).prodMk_nhds ht))
  simpa only [Function.comp_def] using hp

theorem SignalLimit.response_zero (h : SignalLimit D A K p f L) (hL : 0 ≤ L) :
    ∀ᶠ R in atTop, ∀ z, ∀ θ : Box a b, ∀ k : Momenta d, L < ‖k‖ →
      observation D c G t A K R (p R) z θ k = 0 := by
  filter_upwards [h.supported] with R hs
  intro z θ k hk
  obtain ⟨i,hi⟩ : ∃ i, L < ‖k i‖ := by
    by_contra! ha
    exact hk.not_ge ((pi_norm_le_iff_of_nonneg hL).mpr ha)
  apply prod_eq_zero (mem_univ i.succ)
  have he : G.scaled A K R (positions D (p R) θ z) i.succ (polygon k i.succ) = 0 := by
    rw [polygon_succ]
    exact hs _ _ _ _ hi
  rw [he]
  cases G.field i.succ <;> simp [amplitude,probeTensor]

theorem responses_tuned (D : Direction) (A K : ℕ) (R : ℝ) (p : Columns g s)
    (z : Grid (d+1) g s) (θ : Box a b) (k : Window d L) :
    responses c G t L (tuned D A K R p) (tuned_continuous D A K R p) z (θ,k) =
      observation D c G t A K R p z θ k.val := by
  simp only [responses,ContinuousMap.coe_mk,tuned,coordinate,observation,
    Pattern.response,Pattern.scaled,positions]

theorem amplitude_product_limit {X : Type} [TopologicalSpace X] (x : X)
    (v : Fin (d+1) → X → Space3) (hv : ∀ i, Continuous (v i))
    (w : Fin (d+1) → ℝ → X → Entries) (u : Fin (d+1) → Entries)
    (hw : ∀ i, Tendsto (fun y : ℝ × X => w i y.1 y.2) (atTop ×ˢ 𝓝 x) (𝓝 (u i))) :
    Tendsto (fun y : ℝ × X => ∏ i, amplitude c (G.field i) (v i y.2) (v (t i) y.2) (w i y.1 y.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (∏ i, amplitude c (G.field i) (v i x) (v (t i) x) (u i))) := by
  have ht (i) : Tendsto (fun y : ℝ × X => v i y.2) (atTop ×ˢ 𝓝 x) (𝓝 (v i x)) :=
    ((hv i).tendsto x).comp tendsto_snd
  exact tendsto_finsetProd univ (fun i _ => tendsto_amplitude c (G.field i)
    (ht i) (ht (t i)) (hw i))

theorem SignalLimit.uniform (h : SignalLimit D A K p f L) (z : Grid (d+1) g s) :
    Tendsto (fun R => responses c G t L (tuned D A K R (p R)) (tuned_continuous D A K R (p R)) z)
      atTop (𝓝 (responses c G t L f h.continuous z)) := by
  refine compact_limit (fun x => ?_)
  simp only [responses,ContinuousMap.coe_mk]
  exact amplitude_product_limit c G t x coordinate coordinate_continuous
    (fun i R y => tuned D A K R (p R) (G.field i) (z i) (y.1,coordinate i y))
    (fun i => f (G.field i) (z i) (x.1,coordinate i x)) (fun i => h.factor G x i (z i))

theorem SignalLimit.observe (h : SignalLimit D A K p f L) (hL : 0 ≤ L) :
    ObservationLimit D c G t A K p (responses c G t L f h.continuous) :=
  ⟨h.response_zero c G t hL,fun R => responses c G t L
    (tuned D A K R (p R)) (tuned_continuous D A K R (p R)),
    .of_forall (fun R z θ k => responses_tuned c G t D A K R (p R) z θ k),h.uniform c G t⟩

end QG.Approximation

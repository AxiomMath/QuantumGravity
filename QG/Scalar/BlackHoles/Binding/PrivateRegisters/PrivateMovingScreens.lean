import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphScreens

/-! Tensor screens for the travel and filling slots of the actual Bose
moving-cell read. The hard slots retain their prescribed scalar spins. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.PrivateMovingScreens

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical shellMeasure)
open MovingBlockSymmetrization (orderedCoefficient)
open PrivateSchedule (Schedule digits)
open private screen_closed from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private index appendBlocks appendBlocks_at appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private Momenta momentumMeasure branchValue branch_eventually appendBlocks_update
  update_tensor_nonscalar from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphScreens

variable {n h l : ℕ}

private def ProductScreens (g : Momenta n h l → Spins n → Spins l → ℂ) : Prop :=
  ∀ᵐ q ∂momentumMeasure n h l,
    (∀ t f j, Screen (q.1 j) (fun s => g q (Function.update t j s) f)) ∧
    (∀ t f j, Screen (q.2.2 j) (fun s => g q t (Function.update f j s)))

private theorem screens_congr {g r : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f, g q t f = r q t f)
    (hs : ProductScreens r) : ProductScreens g := by
  filter_upwards [he, hs] with q hq hr
  exact ⟨fun t f j => by simpa only [hq] using hr.1 t f j,
    fun t f j => by simpa only [hq] using hr.2 t f j⟩

variable {a : Cell}

private def screenSubmodule (a : Cell) (n l : ℕ) : Submodule ℂ (Lp ℂ 2 (shellMeasure a)) where
  carrier := {g | ProductScreens (branchValue (n := n) (l := l) g)}
  zero_mem' := by
    apply screens_congr (branch_eventually (Lp.coeFn_zero ℂ 2 (shellMeasure a)))
    exact ae_of_all _ fun q => ⟨fun _ _ j => screen_zero (q.1 j), fun _ _ j => screen_zero (q.2.2 j)⟩
  add_mem' := by
    intro g r hg hr
    apply screens_congr (branch_eventually (Lp.coeFn_add g r))
    change ProductScreens (branchValue (n := n) (l := l) g) at hg
    change ProductScreens (branchValue (n := n) (l := l) r) at hr
    filter_upwards [hg, hr] with q hq hk
    exact ⟨fun t f j => screen_add (hq.1 t f j) (hk.1 t f j),
      fun t f j => screen_add (hq.2 t f j) (hk.2 t f j)⟩
  smul_mem' := by
    intro w g hg
    apply screens_congr (branch_eventually (Lp.coeFn_smul w g))
    change ProductScreens (branchValue (n := n) (l := l) g) at hg
    filter_upwards [hg] with q hq
    exact ⟨fun t f j => screen_smul w (hq.1 t f j),
      fun t f j => screen_smul w (hq.2 t f j)⟩

private theorem screenSubmodule_closed (a : Cell) (n l : ℕ) :
    IsClosed (screenSubmodule a n l : Set (Lp ℂ 2 (shellMeasure a))) := by
  apply IsSeqClosed.isClosed
  intro g r hg hr
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae
  have he (m : ℕ) : ProductScreens (branchValue (n := n) (l := l) (g (u m))) := hg (u m)
  change ProductScreens (branchValue (n := n) (l := l) r)
  filter_upwards [branch_eventually (n := n) (l := l) hu, ae_all_iff.mpr he] with q hq hs
  refine ⟨fun t f j => ?_, fun t f j => ?_⟩
  · change (fun s => branchValue r q (Function.update t j s) f) ∈ {v : Fibre | Screen (q.1 j) v}
    exact (screen_closed (q.1 j)).mem_of_tendsto
      (f := fun m s => branchValue (g (u m)) q (Function.update t j s) f)
      (tendsto_pi_nhds.mpr fun s => hq (Function.update t j s) f)
      (Eventually.of_forall fun m => (hs m).1 t f j)
  · change (fun s => branchValue r q t (Function.update f j s)) ∈ {v : Fibre | Screen (q.2.2 j) v}
    exact (screen_closed (q.2.2 j)).mem_of_tendsto
      (f := fun m s => branchValue (g (u m)) q t (Function.update f j s))
      (tendsto_pi_nhds.mpr fun s => hq t (Function.update f j s))
      (Eventually.of_forall fun m => (hs m).2 t f j)

private theorem screens_of_indicator_generators {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : Lp E 2 (volume : Measure Base) →L[ℂ] Lp ℂ 2 (shellMeasure a))
    (generators : Set E) (hd : Dense (Submodule.span ℂ generators : Set E))
    (hL : ∀ v ∈ generators, ∀ {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞),
      L (indicatorConstLp 2 hs hν v) ∈ screenSubmodule a n l)
    (u : Lp E 2 (volume : Measure Base)) : L u ∈ screenSubmodule a n l := by
  let G := (screenSubmodule a n l).comap L.toLinearMap
  have hG : IsClosed (G : Set (Lp E 2 (volume : Measure Base))) :=
    (screenSubmodule_closed a n l).preimage L.continuous
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let T := indicatorMap (E := E) hs hν.ne
    let V := G.comap T.toLinearMap
    have hV : IsClosed (V : Set E) := hG.preimage T.continuous
    have hspan : Submodule.span ℂ generators ≤ V :=
      Submodule.span_le.mpr fun w hw => hL w hw hs hν.ne
    have hv : v ∈ V := closure_minimal hspan hV (hd v)
    exact hv
  · intro f g _ _ _ hf hg
    exact G.add_mem hf hg

private theorem ordered_of_productScreens (g : Momenta n h l → Spins n → Spins l → ℂ)
    (hLp : ∀ t f, MemLp (fun q => g q t f) 2 (momentumMeasure n h l))
    (hs : ProductScreens g) : ScalarModel.Ordered (orderedCoefficient g) := by
  let ev := appendMeasurableEquiv n h l
  have hμ : MeasurePreserving ev (momentumMeasure n h l) volume := appendBlocks_preserving n h l
  refine ⟨fun σ => ?_, ?_⟩
  · obtain ⟨s,rfl⟩ := (appendBlocks n h l).surjective σ
    by_cases hsc : s.2.1 = fun _ => sc
    · have hm := (hLp s.1 s.2.2).comp_measurePreserving (MeasurePreserving.symm ev hμ)
      simp only [orderedCoefficient, Equiv.symm_apply_apply, ite_eq_left hsc]
      exact hm
    · simp only [orderedCoefficient, Equiv.symm_apply_apply, ite_eq_right hsc]
      exact MemLp.zero'
  · rw [← hμ.map_eq, ev.measurableEmbedding.ae_map_iff]
    filter_upwards [hs] with q hq σ j
    obtain ⟨s,rfl⟩ := (appendBlocks n h l).surjective σ
    obtain ⟨i,rfl⟩ := (index n h l).surjective j
    change Screen (appendBlocks n h l q (index n h l i)) (fun w =>
      orderedCoefficient g (appendBlocks n h l q)
        (Function.update (appendBlocks n h l s) (index n h l i) w))
    simp only [appendBlocks_update, appendBlocks_at, orderedCoefficient, Equiv.symm_apply_apply]
    rcases i with j | (j | j)
    · by_cases hsc : s.2.1 = fun _ => sc
      · simpa only [Sum.elim_inl, ite_eq_left hsc] using hq.1 s.1 s.2.2 j
      · simp only [Sum.elim_inl, ite_eq_right hsc]
        exact screen_zero _
    · simp only [Sum.elim_inr, Sum.elim_inl]
      have hz (e f : Axis) :
          (if Function.update s.2.1 j (tt e f) = fun _ => sc then g q s.1 s.2.2 else 0) = 0 :=
        ite_eq_right (update_tensor_nonscalar s.2.1 j e f)
      simp only [Screen, hz, mul_zero, Finset.sum_const_zero, and_self, implies_true]
    · by_cases hsc : s.2.1 = fun _ => sc
      · simpa only [Sum.elim_inr, ite_eq_left hsc] using hq.2 s.1 s.2.2 j
      · simp only [Sum.elim_inr, ite_eq_right hsc]
        exact screen_zero _

section Physical

open QG.Canonical.BindingRanges (shape)

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private theorem generator_indicator_screens (t : x.H.E) (i : MovingComplement.Index (digits S m))
    (s : Set Base) :
    ProductScreens (branchValue (n := n) (l := l) fun e : Ordered a.val =>
      if (physical c a.val e).1 ∈ s then PrivateMovingCell.generatorRead S hm a t i (physical c a.val e)
      else 0) := by
  have ht (σ : Spins n) : ∀ᵐ k : Shell n ∂volume,
      OccupationRead.read x t ⟨n,k,σ⟩ = x.F.wave n t k σ :=
    ae_occupation_iff.mp (OccupationRead.read_ae x t) ⟨n,σ⟩
  have hf : ∀ᵐ q : Momenta n a.val.hardCount l ∂momentumMeasure n a.val.hardCount l,
      ∀ (σ : Spins l) j, Screen (q.2.2 j) (fun w =>
        PrivateMovingCell.fill S hm a l i.1.1 q.2.2 (Function.update σ j w)) :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
      (ν := (volume : Measure (Shell a.val.hardCount)).prod (volume : Measure (Shell l)))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell a.val.hardCount)))
        (ν := (volume : Measure (Shell l)))).ae (PrivateMovingCell.valid S hm a l i.1.1).2.2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr ht),
    Measure.quasiMeasurePreserving_fst.ae (x.F.valid n t).2.2, hf] with q hq htravel hfill
  let z : Base := (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2)
  let jac : ℂ := (MovingHardGeometry.hardMeasure c a.val).halfDensity q.2.1
  let hard : ℂ :=
    PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.2.1)
  let weight : ℂ := if z ∈ s ∧ a.val.fibreDomain S.first z.1 z.2 then
    a.val.phase b.b z.1 * jac * hard else 0
  have hval (σ : Spins n) (f : Spins l) :
      branchValue (fun e : Ordered a.val =>
        if (physical c a.val e).1 ∈ s then PrivateMovingCell.generatorRead S hm a t i (physical c a.val e)
        else 0) q σ f =
      weight * x.F.wave n t q.1 σ * PrivateMovingCell.fill S hm a l i.1.1 q.2.2 f := by
    change (if z ∈ s then
      (if a.val.fibreDomain S.first z.1 z.2 then
        a.val.phase b.b z.1 * (OccupationRead.read x t ⟨n,q.1,σ⟩ *
          (jac * PrivateMovingCell.fill S hm a l i.1.1 q.2.2 f * hard))
      else 0) else 0) = _
    rw [hq σ]
    by_cases hs : z ∈ s
    · by_cases ha : a.val.fibreDomain S.first z.1 z.2
      · simp only [weight, hs, ha, and_self, ite_true]
        ac_rfl
      · simp [weight, hs, ha]
    · simp [weight, hs]
  refine ⟨fun σ f j => ?_, fun σ f j => ?_⟩
  · simpa only [hval, Pi.smul_def, smul_eq_mul, mul_right_comm] using
      screen_smul (weight * PrivateMovingCell.fill S hm a l i.1.1 q.2.2 f) (htravel σ j)
  · simpa only [hval, Pi.smul_def, smul_eq_mul] using
      screen_smul (weight * x.F.wave n t q.1 σ) (hfill f j)

private theorem physical_read_screens (u : Lp (PrivateMovingCell.product S a).internal.E 2
    (volume : Measure Base)) :
    ProductScreens (branchValue (n := n) (l := l) fun e : Ordered a.val =>
      (PrivateMovingBridge.bridge S hm a).read u (physical c a.val e)) := by
  refine screens_congr (branch_eventually (PrivateMovingBridge.orderedRead_ae S hm a u).symm) ?_
  change PrivateMovingBridge.orderedRead S hm a u ∈ screenSubmodule a.val n l
  refine screens_of_indicator_generators (PrivateMovingBridge.orderedRead S hm a)
    (PrivateMovingCell.pairGenerators S a) (PrivateMovingCell.dense_pairGenerators S a) ?_ u
  intro v hv s hs hν
  let w : PrivateMovingCell.pairGenerators S a := ⟨v, hv⟩
  exact screens_congr (branch_eventually (PrivateMovingBridge.indicator_read S hm a w hs hν))
    (generator_indicator_screens S hm a w.property.choose.1 w.property.choose.2 s)

/-- The extracted ordered coefficient has the whole-shell tensor screens
and square integrability for every travel and filling occupation. -/
theorem raw_ordered (v : MovingCellCoefficients.State a.val c S.first (digits S m)) (n l : ℕ) :
    ScalarModel.Ordered (orderedCoefficient (PrivateMovingBridge.raw S hm a v n l)) := by
  apply ordered_of_productScreens _ (fun t f => PrivateMovingBridge.raw_memLp S hm a v t f)
  refine screens_congr (ae_all_iff.mpr fun t => ae_all_iff.mpr fun f =>
    PrivateMovingBridge.raw_ae S hm a v t f) ?_
  exact physical_read_screens S hm a (MovingCellSections.curry x v)

end Physical

end QG.Scalar.Binding.PrivateMovingScreens

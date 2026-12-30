import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

/-! The exact spin-screen constraint of the ordered physical attachment. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.MovingGraphScreens

open MovingFieldGenerators MovingFillingFamilies MovingFieldBridge
open MovingBlockSymmetrization (orderedCoefficient)
open private screen_closed from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private index Indices appendBlocks appendBlocks_at appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

variable {n h l : ℕ}

private abbrev Momenta (n h l : ℕ) := Shell n × Shell h × Shell l

private abbrev momentumMeasure (n h l : ℕ) : Measure (Momenta n h l) :=
  (volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)

private def ProductScreens (g : Momenta n h l → Spins n → Spins l → ℂ) : Prop :=
  ∀ᵐ q ∂momentumMeasure n h l,
    (∀ t f j, Screen (q.1 j) (fun s => g q (Function.update t j s) f)) ∧
    (∀ t f, f ≠ vacancyScalarSpin l → g q t f = 0)

private theorem screens_congr {g r : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f, g q t f = r q t f)
    (hs : ProductScreens r) : ProductScreens g := by
  filter_upwards [he, hs] with q hq hr
  exact ⟨fun t f j => by simpa only [hq] using hr.1 t f j,
    fun t f hf => (hq t f).trans (hr.2 t f hf)⟩

variable {a : Cell}

private def branchValue (g : Ordered a → ℂ) (q : Momenta n a.hardCount l)
    (t : Spins n) (f : Spins l) : ℂ :=
  g (⟨n,q.1,t⟩, q.2.1, ⟨l,q.2.2,f⟩)

private theorem branch_eventually {P : Ordered a → Prop}
    (hp : ∀ᵐ e ∂shellMeasure a, P e) :
    ∀ᵐ q : Momenta n a.hardCount l ∂momentumMeasure n a.hardCount l,
      ∀ t : Spins n, ∀ f : Spins l, P (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩) :=
  ae_all_iff.mpr fun t => ae_all_iff.mpr fun f => ae_shell_iff.mp hp n l t f

private def screenSubmodule (a : Cell) (n l : ℕ) : Submodule ℂ (Lp ℂ 2 (shellMeasure a)) where
  carrier := {g | ProductScreens (branchValue (n := n) (l := l) g)}
  zero_mem' := by
    apply screens_congr (branch_eventually (Lp.coeFn_zero ℂ 2 (shellMeasure a)))
    exact ae_of_all _ fun q => ⟨fun _ _ j => screen_zero (q.1 j), fun _ _ _ => rfl⟩
  add_mem' := by
    intro g r hg hr
    apply screens_congr (branch_eventually (Lp.coeFn_add g r))
    change ProductScreens (branchValue (n := n) (l := l) g) at hg
    change ProductScreens (branchValue (n := n) (l := l) r) at hr
    filter_upwards [hg, hr] with q hq hk
    exact ⟨fun t f j => screen_add (hq.1 t f j) (hk.1 t f j),
      fun t f hf => by
        change branchValue g q t f + branchValue r q t f = 0
        rw [hq.2 t f hf, hk.2 t f hf, add_zero]⟩
  smul_mem' := by
    intro w g hg
    apply screens_congr (branch_eventually (Lp.coeFn_smul w g))
    change ProductScreens (branchValue (n := n) (l := l) g) at hg
    filter_upwards [hg] with q hq
    exact ⟨fun t f j => screen_smul w (hq.1 t f j),
      fun t f hf => by
        change w • branchValue g q t f = 0
        rw [hq.2 t f hf, smul_zero]⟩

private theorem screenSubmodule_closed (a : Cell) (n l : ℕ) :
    IsClosed (screenSubmodule a n l : Set (Lp ℂ 2 (shellMeasure a))) := by
  apply IsSeqClosed.isClosed
  intro g r hg hr
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae
  have he (m : ℕ) : ProductScreens (branchValue (n := n) (l := l) (g (u m))) := hg (u m)
  change ProductScreens (branchValue (n := n) (l := l) r)
  filter_upwards [branch_eventually (n := n) (l := l) hu, ae_all_iff.mpr he] with q hq hs
  refine ⟨fun t f j => ?_, fun t f hf => ?_⟩
  · change (fun s => branchValue r q (Function.update t j s) f) ∈ {v : Fibre | Screen (q.1 j) v}
    refine (screen_closed (q.1 j)).mem_of_tendsto
      (f := fun m s => branchValue (g (u m)) q (Function.update t j s) f)
      (tendsto_pi_nhds.mpr fun s => hq (Function.update t j s) f)
      (Eventually.of_forall fun m => (hs m).1 t f j)
  · have hlim := hq t f
    change Tendsto (fun m => branchValue (g (u m)) q t f) atTop (𝓝 (branchValue r q t f)) at hlim
    simp only [fun m => (hs m).2 t f hf] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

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

private theorem appendBlocks_update {V : Type*}
    (s : (Fin n → V) × (Fin h → V) × (Fin l → V)) (j : Indices n h l) (v : V) :
    Function.update (appendBlocks n h l s) (index n h l j) v =
      appendBlocks n h l (match j with
        | .inl i => (Function.update s.1 i v, s.2.1, s.2.2)
        | .inr (.inl i) => (s.1, Function.update s.2.1 i v, s.2.2)
        | .inr (.inr i) => (s.1, s.2.1, Function.update s.2.2 i v)) := by
  funext i
  obtain ⟨q,rfl⟩ := (index n h l).surjective i
  simp only [Function.update_apply, (index n h l).injective.eq_iff, appendBlocks_at]
  rcases j with j | (j | j) <;> rcases q with q | (q | q) <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Sum.elim_inl, Sum.elim_inr,
      Function.update_apply, ite_false]

private theorem update_tensor_nonscalar {k : ℕ} (s : Spins k) (j : Fin k) (e f : Axis) :
    Function.update s j (tt e f) ≠ vacancyScalarSpin k := by
  intro hs
  have he := congrFun hs j
  simp [vacancyScalarSpin, tt, sc] at he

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
    · simp only [Sum.elim_inr]
      have hz (e f : Axis) :
          (if s.2.1 = fun _ => sc then g q s.1 (Function.update s.2.2 j (tt e f)) else 0) = 0 := by
        simp only [hq.2 s.1 _ (update_tensor_nonscalar s.2.2 j e f), ite_self]
      simp only [Screen, hz, mul_zero, Finset.sum_const_zero, and_self, implies_true]

section Physical

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private theorem fill_nonscalar (l i : ℕ) (q : Shell l) (f : Spins l) (hf : f ≠ vacancyScalarSpin l) :
    MovingMarkerFilling.fill F c a l i q f = 0 := by
  by_cases hl : l = MovingFilling.size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · change MovingMarkerFilling.fill F c a (MovingFilling.size a.val) (⟨i,hi⟩ : Fin _) q f = 0
      rw [MovingMarkerFilling.fill_at_size F c]
      simp [MovingMarkerFilling.wave, vacancyScalarSector, hf]
    · simp [MovingMarkerFilling.fill, hi]
  · simp [MovingMarkerFilling.fill, hl]

private theorem generator_indicator_screens (t : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    (s : Set Base) :
    ProductScreens (branchValue (n := n) (l := l) fun e : Ordered a.val =>
      if (physical c a.val e).1 ∈ s then generatorRead (first := first) x F a t i (physical c a.val e)
      else 0) := by
  have ht (σ : Spins n) : ∀ᵐ k : Shell n ∂volume,
      OccupationRead.read x t ⟨n,k,σ⟩ = x.F.wave n t k σ :=
    ae_occupation_iff.mp (OccupationRead.read_ae x t) ⟨n,σ⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr ht),
    Measure.quasiMeasurePreserving_fst.ae (x.F.valid n t).2.2] with q hq hv
  change (∀ σ : Spins n, OccupationRead.read x t ⟨n,q.1,σ⟩ = x.F.wave n t q.1 σ) at hq
  change (∀ (σ : Spins n) j, Screen (q.1 j) (fun w => x.F.wave n t q.1 (Function.update σ j w))) at hv
  let z : Base := (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2)
  let profile (f : Spins l) : ℂ :=
    (((MovingHardGeometry.hardMeasure c a.val).halfDensity q.2.1 : ℂ) *
      MovingMarkerFilling.fill F c a l i.1.1 q.2.2 f *
      MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2
        (QG.Canonical.BindingRanges.shape q.2.1))
  have hval (σ : Spins n) (f : Spins l) :
      branchValue (fun e : Ordered a.val =>
        if (physical c a.val e).1 ∈ s then generatorRead (first := first) x F a t i (physical c a.val e)
        else 0) q σ f =
        if z ∈ s then
          if a.val.fibreDomain first z.1 z.2 then
            a.val.phase b.b z.1 * (x.F.wave n t q.1 σ * profile f)
          else 0
        else 0 := by
    change (if z ∈ s then
      (if a.val.fibreDomain first z.1 z.2 then
        a.val.phase b.b z.1 * (OccupationRead.read x t ⟨n,q.1,σ⟩ * profile f)
      else 0) else 0) = _
    rw [hq]
  refine ⟨fun σ f j => ?_, fun σ f hf => ?_⟩
  · simp only [hval]
    by_cases hz : z ∈ s
    · by_cases ha : a.val.fibreDomain first z.1 z.2
      · simp only [ite_eq_left hz, ite_eq_left ha]
        have he : (fun w => a.val.phase b.b z.1 * (x.F.wave n t q.1 (Function.update σ j w) * profile f)) =
            (a.val.phase b.b z.1 * profile f) • fun w => x.F.wave n t q.1 (Function.update σ j w) := by
          funext w
          simp only [Pi.smul_apply, smul_eq_mul, mul_comm (profile f), mul_assoc]
        rw [he]
        exact screen_smul _ (hv σ j)
      · simp only [ite_eq_left hz, ite_eq_right ha]
        exact screen_zero (q.1 j)
    · simp only [ite_eq_right hz]
      exact screen_zero (q.1 j)
  · have hprofile : profile f = 0 := by simp [profile, fill_nonscalar F a l i.1.1 q.2.2 f hf]
    simp [hval, hprofile]

/-- The physical graph read obeys the travelling screen and has scalar filling
on every fixed pair of occupations, for every Bochner input. -/
theorem physical_read_screens (u : Lp ((product (first := first) x a hN).internal.E) 2
    (volume : Measure Base)) :
    ProductScreens (branchValue (n := n) (l := l) fun e : Ordered a.val =>
      (bridge (first := first) x F a hN hmargin).read u (physical c a.val e)) := by
  let B := bridge (first := first) x F a hN hmargin
  let pull : Lp ℂ 2 B.graphMeasure →L[ℂ] Lp ℂ 2 (shellMeasure a.val) :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw).toContinuousLinearMap
  let L := pull.comp B.read
  have hPull (u : Lp ((product (first := first) x a hN).internal.E) 2 (volume : Measure Base)) :
      (L u : Ordered a.val → ℂ) =ᵐ[shellMeasure a.val] fun e => B.read u (physical c a.val e) :=
    Lp.coeFn_compMeasurePreserving _ _
  refine screens_congr (branch_eventually (hPull u).symm) ?_
  change L u ∈ screenSubmodule a.val n l
  apply screens_of_indicator_generators L (pairGenerators (first := first) x a hN)
    (dense_pairGenerators (first := first) x a hN) ?_ u
  intro v hv s hs hν
  let I : Lp ((product (first := first) x a hN).internal.E) 2 (volume : Measure Base) :=
    indicatorConstLp 2 hs hν v
  let G (ze : Base × Ordered a.val) : ℂ :=
    if ze.1 ∈ s then pairRead (first := first) x F a hN ⟨v,hv⟩ ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst)
    (measurable_pairRead (first := first) x F a hN ⟨v,hv⟩) measurable_const
  have hEq : (B.read I : Base × Ordered a.val → ℂ) =ᵐ[B.graphMeasure] G := by
    apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read I)).measurable hG)
    have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) := indicatorConstLp_coeFn
    filter_upwards [B.slices I, hI] with z hz hi
    by_cases hz' : z ∈ s
    · rw [hi, Set.indicator_of_mem hz'] at hz
      exact hz.trans ((pairRead_ae (first := first) x F a hN hmargin ⟨v,hv⟩ z).symm.mono
        (fun e he => by simpa only [G, ite_eq_left hz'] using he))
    · rw [hi, Set.indicator_of_notMem hz', map_zero] at hz
      exact hz.trans ((Lp.coeFn_zero ℂ 2 _).mono
        (fun e he => by simpa only [G, ite_eq_right hz', Pi.zero_apply] using he))
  have hLI : (L I : Ordered a.val → ℂ) =ᵐ[shellMeasure a.val] fun e => G (physical c a.val e) :=
    (hPull I).trans (B.physicalLaw.quasiMeasurePreserving.ae hEq)
  exact screens_congr (branch_eventually hLI)
    (generator_indicator_screens (first := first) x F a (Subtype.property (⟨v,hv⟩ :
      pairGenerators (first := first) x a hN)).choose.1
      (Subtype.property (⟨v,hv⟩ : pairGenerators (first := first) x a hN)).choose.2 s)

/-- Every whole-shell coefficient extracted from the physical graph read has the exact
integrability and spin-screen clauses of `Ordered`. -/
theorem raw_ordered (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    ScalarModel.Ordered (orderedCoefficient (raw x F a hN hmargin v n l)) := by
  apply ordered_of_productScreens _ (fun t f => raw_memLp x F a hN hmargin v t f)
  refine screens_congr (ae_all_iff.mpr fun t => ae_all_iff.mpr fun f => raw_ae x F a hN hmargin v t f) ?_
  exact physical_read_screens x F a hN hmargin (MovingCellSections.curry x v)

end Physical

end QG.Scalar.Binding.MovingGraphScreens

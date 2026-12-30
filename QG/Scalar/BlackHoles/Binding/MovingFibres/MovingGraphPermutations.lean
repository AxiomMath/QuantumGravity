import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedPermutations
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldGenerators
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

/-! Propagation of physical block symmetry through the measurable graph read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingGraphPermutations

open HardFibreProduct MovingOrderedPermutations MovingMeasurableField MovingFieldGenerators
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
open private ae_occupation_iff branch from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

variable {c : Constants} {n : ℕ}

abbrev OrderedShell (h : ℕ) := Occupation × (Shell h × Occupation)

/-- Permute a physical ordered shell with arbitrary hard count. -/
def orderedPermuteShell {h : ℕ} (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin h)) (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    OrderedShell h → OrderedShell h :=
  Prod.map (occupationPermute travel) (Prod.map (fun k => k ∘ hard) (occupationPermute filling))

abbrev shellMeasure (h : ℕ) : Measure (OrderedShell h) :=
  occupationMeasure.prod ((volume : Measure (Shell h)).prod occupationMeasure)

theorem orderedPermuteShell_preserving {h : ℕ} (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin h)) (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    MeasurePreserving (orderedPermuteShell travel hard filling) (shellMeasure h) (shellMeasure h) :=
  (occupationPermute_preserving travel).prod
    ((shell_perm_preserving hard).prod (occupationPermute_preserving filling))

/-- The ordered permutation acts on the fibres while fixing the graph base. -/
def graphPermute {h : ℕ} (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin h))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    Base × OrderedShell h → Base × OrderedShell h :=
  Prod.map id (orderedPermuteShell travel hard filling)

theorem graphPermute_preserving_of_law {h : ℕ} {μ : Measure (Base × OrderedShell h)}
    {z : OrderedShell h → Base}
    (hLaw : MeasurePreserving (fun e => (z e,e)) (shellMeasure h) μ)
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin h))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (hz : ∀ e, z (orderedPermuteShell travel hard filling e) = z e) :
    MeasurePreserving (graphPermute travel hard filling) μ μ := by
  have hp := orderedPermuteShell_preserving travel hard filling
  have hm : Measurable (graphPermute travel hard filling) := measurable_id.prodMap hp.measurable
  refine ⟨hm, ?_⟩
  calc
    _ = Measure.map (graphPermute travel hard filling) (Measure.map (fun e => (z e,e)) (shellMeasure h)) :=
      congrArg (Measure.map (graphPermute travel hard filling)) hLaw.map_eq.symm
    _ = Measure.map ((fun e => (z e,e)) ∘ orderedPermuteShell travel hard filling) (shellMeasure h) := by
      rw [Measure.map_map hm hLaw.measurable]
      congr 1
      funext e
      exact Prod.ext (hz e).symm rfl
    _ = _ := (hLaw.comp hp).map_eq

theorem graphPermute_preserving [NeZero n] (H : HardFibreDensity.Patch c n)
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin (n + 1)))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    MeasurePreserving (graphPermute travel hard filling) (fieldMeasure H) (fieldMeasure H) :=
  graphPermute_preserving_of_law (physicalGraph_measurePreserving H) travel hard filling
    (centreTotals_orderedPermute c travel hard filling)

/-- The hard energy and centre momentum determined by the ordered shell. -/
def physicalBase (c : Constants) {h : ℕ} (e : OrderedShell h) : Base :=
  (Body.energy c e.2.1, Body.momentum c e.2.1 + remainderMomentum c e.2.2)

theorem physicalBase_permute (c : Constants) {h : ℕ}
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin h))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (e : OrderedShell h) :
    physicalBase c (orderedPermuteShell travel hard filling e) = physicalBase c e := by
  rcases e with ⟨t,k,⟨l,p,σ⟩⟩
  have he : Body.energy c (k ∘ hard) = Body.energy c k :=
    Equiv.sum_comp hard (fun i => frequency c (k i))
  have hm : Body.momentum c (k ∘ hard) = Body.momentum c k :=
    congrArg (c.length • ·) (Equiv.sum_comp hard k)
  have hf : Body.momentum c (p ∘ filling l) = Body.momentum c p :=
    congrArg (c.length • ·) (Equiv.sum_comp (filling l) p)
  change (Body.energy c (k ∘ hard), Body.momentum c (k ∘ hard) + Body.momentum c (p ∘ filling l)) =
    (Body.energy c k, Body.momentum c k + Body.momentum c p)
  rw [he, hm, hf]

/-- Invariance of the graph class transfers to the physical coefficient class. -/
theorem ordered_invariant_of_graph {h : ℕ} {μ : Measure (Base × OrderedShell h)}
    {z : OrderedShell h → Base}
    (hLaw : MeasurePreserving (fun e => (z e,e)) (shellMeasure h) μ)
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin h))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (hz : ∀ e, z (orderedPermuteShell travel hard filling e) = z e)
    {g : Lp ℂ 2 μ} {f : Lp ℂ 2 (shellMeasure h)}
    (hf : f =ᵐ[shellMeasure h] fun e => g (z e,e))
    (hinv : Lp.compMeasurePreserving (graphPermute travel hard filling)
      (graphPermute_preserving_of_law hLaw travel hard filling hz) g = g) :
    Lp.compMeasurePreserving (orderedPermuteShell travel hard filling)
      (orderedPermuteShell_preserving travel hard filling) f = f := by
  let p := orderedPermuteShell travel hard filling
  have hp := orderedPermuteShell_preserving travel hard filling
  have hg := Lp.coeFn_compMeasurePreserving g (graphPermute_preserving_of_law hLaw travel hard filling hz)
  rw [hinv] at hg
  have hG := hLaw.quasiMeasurePreserving.ae hg
  have hF := hp.quasiMeasurePreserving.ae hf
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f hp, hF, hf, hG] with e he hpe hfe hge
  change f (p e) = g (z (p e), p e) at hpe
  change g (z e,e) = g (z e,p e) at hge
  exact he.trans (hpe.trans ((by rw [hz e] : g (z (p e), p e) = g (z e, p e)).trans
    (hge.symm.trans hfe.symm)))

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℕ}
  {μ : Measure (Base × OrderedShell h)} {μz : Base → Measure (OrderedShell h)}
  (K : ∀ z : Base, E →L[ℂ] Lp ℂ 2 (μz z))

private theorem zero_of_indicator_generators (T : Lp E 2 (volume : Measure Base) →L[ℂ] Lp ℂ 2 μ)
    (generators : Set E) (hgen : Dense (Submodule.span ℂ generators : Set E))
    (hT : ∀ v ∈ generators, ∀ {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞),
      T (indicatorConstLp 2 hs hν v) = 0) (u : Lp E 2 (volume : Measure Base)) : T u = 0 := by
  let G := LinearMap.ker T.toLinearMap
  have hG : IsClosed (G : Set (Lp E 2 (volume : Measure Base))) :=
    isClosed_singleton.preimage T.continuous
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let I := indicatorMap (E := E) hs hν.ne
    let V := G.comap I.toLinearMap
    have hV : IsClosed (V : Set E) := hG.preimage I.continuous
    have hspan : Submodule.span ℂ generators ≤ V :=
      Submodule.span_le.mpr fun w hw => hT w hw hs hν.ne
    have hv : v ∈ V := closure_minimal hspan hV (hgen v)
    exact hv
  · intro f g hf hg _ hF hG'
    exact G.add_mem hF hG'

/-- A base-preserving graph permutation that fixes the physical generators
fixes the continuous graph read on every Bochner section. -/
theorem invariant_of_generators
    (L : Lp E 2 (volume : Measure Base) →L[ℂ] Lp ℂ 2 μ)
    (hL : ∀ u : Lp E 2 (volume : Measure Base), ∀ᵐ z ∂volume,
      (fun e => L u (z,e)) =ᵐ[μz z] K z (u z))
    (hAEGraph : ∀ {P : Base × OrderedShell h → Prop}, MeasurableSet {ze | P ze} →
      (∀ᵐ z ∂volume, ∀ᵐ e ∂μz z, P (z,e)) → ∀ᵐ ze ∂μ, P ze)
    (generators : Set E)
    (hgen : Dense (Submodule.span ℂ generators : Set E))
    (R : generators → Base × OrderedShell h → ℂ)
    (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : generators, ∀ᵐ z ∂volume, (fun e => R v (z,e)) =ᵐ[μz z] K z v)
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin h))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (hP : MeasurePreserving (graphPermute travel hard filling) μ μ)
    (hinv : ∀ v : generators, (fun ze => R v (graphPermute travel hard filling ze)) =ᵐ[μ] R v)
    (u : Lp E 2 (volume : Measure Base)) :
    Lp.compMeasurePreserving (graphPermute travel hard filling) hP (L u) = L u := by
  let P : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ (graphPermute travel hard filling) hP
  apply sub_eq_zero.mp
  change (P.toContinuousLinearMap.comp L - L) u = 0
  apply zero_of_indicator_generators _ generators hgen
  intro v hv s hs hν
  apply sub_eq_zero.mpr
  change P (L (indicatorConstLp 2 hs hν v)) = L (indicatorConstLp 2 hs hν v)
  let I : Lp E 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
  let G (ze : Base × OrderedShell h) : ℂ := if ze.1 ∈ s then R ⟨v,hv⟩ ze else 0
  have hG : Measurable G :=
    Measurable.ite (hs.preimage measurable_fst) (hR ⟨v,hv⟩) measurable_const
  have hGI : ∀ᵐ z ∂volume, (fun e => G (z,e)) =ᵐ[μz z] K z (I z) := by
    have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) := indicatorConstLp_coeFn
    filter_upwards [hI, hRK ⟨v,hv⟩] with z hz hRz
    by_cases hz' : z ∈ s
    · rw [hz, Set.indicator_of_mem hz']
      simpa only [G, ite_eq_left hz'] using hRz
    · rw [hz, Set.indicator_of_notMem hz', map_zero]
      have hzero : ((0 : Lp ℂ 2 (μz z)) : OrderedShell h → ℂ)
          =ᵐ[μz z] 0 := Lp.coeFn_zero ℂ 2 _
      simp only [G, ite_eq_right hz']
      change (0 : OrderedShell h → ℂ) =ᵐ[μz z] _
      exact hzero.symm
  have hEq : (L I : Base × OrderedShell h → ℂ) =ᵐ[μ] G := by
    apply hAEGraph (measurableSet_eq_fun (Lp.stronglyMeasurable (L I)).measurable hG)
    filter_upwards [hL I, hGI] with z hz hGz
    exact Filter.EventuallyEq.trans hz hGz.symm
  have hComp := hP.quasiMeasurePreserving.ae hEq
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (L I) hP,
    hComp, hEq, hinv ⟨v,hv⟩] with ze hp hc he hi
  change Lp.compMeasurePreserving (graphPermute travel hard filling) hP (L I) ze = L I ze
  change L I (graphPermute travel hard filling ze) = G (graphPermute travel hard filling ze) at hc
  rw [hp, Function.comp_apply, hc, he]
  change (if ze.1 ∈ s then R ⟨v,hv⟩ (graphPermute travel hard filling ze) else 0) =
    (if ze.1 ∈ s then R ⟨v,hv⟩ ze else 0)
  rw [hi]

end Extension

section PhysicalGenerators

variable (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : MovingFillingFamilies.RowCell m → ℕ}
  (F : MovingFillingFamilies.Family p C τ m N) (a : MovingFillingFamilies.ActiveCell m)

private theorem travelling_permute (v : x.H.E) (π : ∀ k : ℕ, Equiv.Perm (Fin k)) :
    ∀ᵐ e ∂occupationMeasure, OccupationRead.read x v (occupationPermute π e) = OccupationRead.read x v e := by
  have hraw : ∀ᵐ e ∂occupationMeasure,
      x.F.wave (occupationPermute π e).1 v (occupationPermute π e).2.1 (occupationPermute π e).2.2 =
        x.F.wave e.1 v e.2.1 e.2.2 := by
    apply ae_occupation_iff.mpr
    intro i
    exact ((x.F.valid i.1 v).2.1 (π i.1)).mono fun _ h => h i.2
  have hread := OccupationRead.read_ae x v
  filter_upwards [(occupationPermute_preserving π).quasiMeasurePreserving.ae hread, hread, hraw]
    with e hp he hr
  exact hp.trans (hr.trans he.symm)

private theorem filling_permute (i : ℕ) (π : ∀ k : ℕ, Equiv.Perm (Fin k)) :
    ∀ᵐ q ∂occupationMeasure,
      MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i (occupationPermute π q) =
        MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i q := by
  apply ae_occupation_iff.mpr
  rintro ⟨l,σ⟩
  change ∀ᵐ k : Shell l ∂volume,
    MovingMarkerFilling.fill F c a l i (k ∘ π l) (σ ∘ π l) =
      MovingMarkerFilling.fill F c a l i k σ
  by_cases hl : l = MovingFilling.size a.val
  · subst l
    by_cases hi : i < N (MovingFillingFamilies.rowCell a)
    · exact ((MovingMarkerFilling.family_valid F c a ⟨i,hi⟩).2.1 (π _)).mono fun _ h => h σ
    · simp [MovingMarkerFilling.fill, hi]
  · simp [MovingMarkerFilling.fill, hl]

/-- Every physical generator is symmetric in the three blocks on the ordered
law, for any common choice of the base on either side. -/
theorem generatorRead_ordered_invariant {first : ℕ}
    (t : x.H.E) (i : MovingComplement.Index (N (MovingFillingFamilies.rowCell a)))
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (z : Ordered a.val → Base) :
    ∀ᵐ e ∂occupationMeasure.prod ((volume : Measure (Shell a.val.hardCount)).prod occupationMeasure),
      generatorRead (first := first) x F a t i
          (z e, occupationPermute travel e.1, e.2.1 ∘ hard, occupationPermute filling e.2.2) =
        generatorRead (first := first) x F a t i (z e, e) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (travelling_permute x t travel),
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (filling_permute F a i.1.1 filling))] with e ht hf
  change OccupationRead.read x t (occupationPermute travel e.1) = OccupationRead.read x t e.1 at ht
  change MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i.1.1
      (occupationPermute filling e.2.2) =
    MovingComplement.fillingWave (MovingMarkerFilling.fill F c a) i.1.1 e.2.2 at hf
  simp only [generatorRead, ht, hf, (MovingHardGeometry.hardMeasure c a.val).permute,
    vacancyShape_perm, MovingComplement.hard_perm]

/-- The generator symmetry holds on the graph law obtained by physical substitution. -/
theorem pairRead_graph_invariant {first : ℕ}
    (hN : 0 < N (MovingFillingFamilies.rowCell a))
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    {z : Ordered a.val → Base} {μ : Measure (Base × Ordered a.val)}
    (hLaw : MeasurePreserving (fun e => (z e,e)) (shellMeasure a.val.hardCount) μ)
    (v : pairGenerators (first := first) x a hN) :
    (fun ze => pairRead (first := first) x F a hN v (graphPermute travel hard filling ze))
      =ᵐ[μ] pairRead (first := first) x F a hN v := by
  have hR := measurable_pairRead (first := first) x F a hN v
  have hP : Measurable (graphPermute travel hard filling) :=
    measurable_id.prodMap (orderedPermuteShell_preserving travel hard filling).measurable
  change ∀ᵐ ze ∂μ,
    pairRead (first := first) x F a hN v (graphPermute travel hard filling ze) =
      pairRead (first := first) x F a hN v ze
  rw [← hLaw.map_eq]
  apply (ae_map_iff (μ := shellMeasure a.val.hardCount) hLaw.measurable.aemeasurable
    (measurableSet_eq_fun (hR.comp hP) hR)).mpr
  exact generatorRead_ordered_invariant (first := first) x F a v.property.choose.1 v.property.choose.2
    travel hard filling z

/-- The read assembled from the physical travelling, hard and filling
coefficients is invariant on every Bochner section. -/
theorem physical_read_invariant {first : ℕ}
    (hN : 0 < N (MovingFillingFamilies.rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    {μ : Measure (Base × Ordered a.val)}
    (hLaw : MeasurePreserving (fun e => (physicalBase c e,e)) (shellMeasure a.val.hardCount) μ)
    (L : Lp ((product (first := first) x a hN).internal.E) 2 (volume : Measure Base)
      →L[ℂ] Lp ℂ 2 μ)
    (hL : ∀ u : Lp ((product (first := first) x a hN).internal.E) 2 (volume : Measure Base),
      ∀ᵐ z ∂volume, (fun e => L u (z,e)) =ᵐ[occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
        localRead (first := first) x F a hN hmargin z (u z))
    (hAEGraph : ∀ {P : Base × Ordered a.val → Prop}, MeasurableSet {ze | P ze} →
      (∀ᵐ z : Base ∂volume, ∀ᵐ e ∂occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2), P (z,e)) → ∀ᵐ ze ∂μ, P ze)
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (u : Lp ((product (first := first) x a hN).internal.E) 2 (volume : Measure Base)) :
    Lp.compMeasurePreserving (graphPermute travel hard filling)
      (graphPermute_preserving_of_law hLaw travel hard filling (physicalBase_permute c travel hard filling))
      (L u) = L u :=
  invariant_of_generators (localRead (first := first) x F a hN hmargin) L hL hAEGraph
    (pairGenerators (first := first) x a hN) (dense_pairGenerators (first := first) x a hN)
    (pairRead (first := first) x F a hN) (measurable_pairRead (first := first) x F a hN)
    (fun v => ae_of_all _ fun z => pairRead_ae (first := first) x F a hN hmargin v z)
    travel hard filling _
    (pairRead_graph_invariant (first := first) x F a hN travel hard filling hLaw) u

end PhysicalGenerators

end QG.Scalar.Binding.MovingGraphPermutations

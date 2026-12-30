import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Conjugate reflection of the actual moving graph read. -/

noncomputable section

set_option maxHeartbeats 1800000

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Binding.MovingGraphMate

open MovingFieldGenerators MovingFillingFamilies MovingFieldBridge
open QG.Canonical.BindingRanges (shape)
open private measurable_sigmaBranch ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

/-- Keep hard energy and reverse the momentum dual to the centre. -/
def baseNeg (z : Base) : Base := (z.1,-z.2)

theorem baseNeg_preserving : MeasurePreserving baseNeg (volume : Measure Base) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure Space3))

private theorem shellNeg_preserving (n : ℕ) : MeasurePreserving (fun k : Shell n => -k) volume volume :=
  volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

/-- Reverse momenta in every occupation and retain its spin string. -/
def occupationNeg (e : Occupation) : Occupation := ⟨e.1, -e.2.1, e.2.2⟩

private theorem occupationNeg_preserving : MeasurePreserving occupationNeg occupationMeasure occupationMeasure := by
  have hs (n : ℕ) : MeasurePreserving (Prod.map (Neg.neg : Shell n → Shell n) id)
      ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n)))
      ((volume : Measure (Shell n)).prod (Measure.count : Measure (Spins n))) :=
    (shellNeg_preserving n).prod (MeasurePreserving.id _)
  have hm : Measurable occupationNeg := by
    intro A hA
    change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance] (occupationNeg ⁻¹' A)
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    exact ((measurable_sigmaBranch n).comp (hs n).measurable) hA
  refine ⟨hm, ?_⟩
  rw [occupationMeasure, Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_map hm (measurable_sigmaBranch n)]
  exact (Measure.map_map (measurable_sigmaBranch n) (hs n).measurable).symm.trans
    (congrArg (Measure.map (Sigma.mk (β := fun l => Shell l × Spins l) n)) (hs n).map_eq)

theorem occupation_read_mate {c : Constants} (x : Realized c) (t : x.H.E) :
    ∀ᵐ e ∂occupationMeasure,
      OccupationRead.read x (x.θ.boundary.symmetry.mate t) (occupationNeg e) =
        conj (OccupationRead.read x t e) := by
  have hm : ∀ᵐ e ∂occupationMeasure,
      x.F.wave (occupationNeg e).1 (x.θ.boundary.symmetry.mate t) (occupationNeg e).2.1 (occupationNeg e).2.2 =
        conj (x.F.wave e.1 t e.2.1 e.2.2) := by
    apply ae_occupation_iff.mpr
    intro i
    have h := (shellNeg_preserving i.1).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F x.θ.boundary.symmetry t i.1)
    exact h.mono fun k hk => by
      change x.F.wave i.1 (x.θ.boundary.symmetry.mate t) (-k) = QG.Boson.mateSector (x.F.wave i.1 t) (-k) at hk
      change x.F.wave i.1 (x.θ.boundary.symmetry.mate t) (-k) i.2 =
        conj (x.F.wave i.1 t k i.2)
      simpa only [QG.Boson.mateSector, neg_neg] using congrFun hk i.2
  filter_upwards [occupationNeg_preserving.quasiMeasurePreserving.ae (OccupationRead.read_ae x _),
    OccupationRead.read_ae x t, hm] with e he ht hg
  exact he.trans (hg.trans (congrArg (conj : ℂ → ℂ) ht.symm))

/-- All ordered blocks reflect together. Their counts and spin labels are preserved. -/
def orderedNeg (a : Cell) : Ordered a → Ordered a.mate :=
  Prod.map occupationNeg (Prod.map Neg.neg occupationNeg)

theorem orderedNeg_preserving (a : Cell) :
    MeasurePreserving (orderedNeg a) (shellMeasure a) (shellMeasure a.mate) :=
  occupationNeg_preserving.prod ((shellNeg_preserving a.hardCount).prod occupationNeg_preserving)

theorem orderedNeg_neg (a : Cell) (e : Ordered a) :
    orderedNeg a.mate (orderedNeg a e) = e := by
  rcases e with ⟨⟨n,t,σ⟩,k,⟨l,f,ρ⟩⟩
  change ((⟨n, -(-t), σ⟩, -(-k), ⟨l, -(-f), ρ⟩) : Ordered a) =
    (⟨n, t, σ⟩, k, ⟨l, f, ρ⟩)
  simp only [neg_neg]

/-- Reflection on the physical graph bases and ordered occupation tuples. -/
def graphNeg (a : Cell) : Base × Ordered a → Base × Ordered a.mate :=
  Prod.map baseNeg (orderedNeg a)

theorem physical_neg (c : Constants) (a : Cell) (e : Ordered a) :
    physical c a.mate (orderedNeg a e) = graphNeg a (physical c a e) := by
  rcases e with ⟨t,k,⟨l,f,ρ⟩⟩
  change ((Body.energy c (-k), Body.momentum c (-k) + Body.momentum c (-f)),
      (occupationNeg t, -k, (⟨l, -f, ρ⟩ : Occupation))) =
    ((Body.energy c k, -(Body.momentum c k + Body.momentum c f)),
      (occupationNeg t, -k, (⟨l, -f, ρ⟩ : Occupation)))
  simp only [Body.energy, Body.momentum, frequency, Pi.neg_apply, norm_neg,
    Finset.sum_neg_distrib, smul_neg, neg_add_rev, add_comm]

private theorem domain_neg (a : Cell) (first : ℕ) (z : Base) :
    a.mate.fibreDomain first (baseNeg z).1 (baseNeg z).2 ↔ a.fibreDomain first z.1 z.2 := by
  simp [Cell.fibreDomain, Cell.mate, Cell.scaleIndex, Cell.mid, Cell.band, edge, baseNeg]

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

local notation "B" => bridge (first := first) x F a hN hmargin
local notation "B'" => bridge (first := first) x F (mate a) hN hmargin

/-- Restrict graph reflection to an active cell. -/
def activeGraphNeg {m : ℕ} (a : ActiveCell m) : Base × Ordered a.val → Base × Ordered (mate a).val :=
  graphNeg a.val

theorem graphNeg_preserving : MeasurePreserving (activeGraphNeg a) (B).graphMeasure (B').graphMeasure := by
  have hm : Measurable (activeGraphNeg a) :=
    baseNeg_preserving.measurable.prodMap (orderedNeg_preserving a.val).measurable
  refine ⟨hm, ?_⟩
  rw [← (B).physicalLaw.map_eq, Measure.map_map hm (B).physicalLaw.measurable]
  have h : activeGraphNeg a ∘ physical c a.val = physical c (mate a).val ∘ orderedNeg a.val :=
    funext fun e => (physical_neg c a.val e).symm
  rw [h]
  exact ((B').physicalLaw.comp (orderedNeg_preserving a.val)).map_eq

private theorem fill_neg (l i : ℕ) (q : Shell l) (σ : Spins l) :
    MovingMarkerFilling.fill F c (mate a) l i (-q) σ = conj (MovingMarkerFilling.fill F c a l i q σ) := by
  rw [MovingMarkerFilling.fill_mate]
  by_cases hl : l = MovingFilling.size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · let j : Fin (N (rowCell a)) := ⟨i,hi⟩
      change MovingMarkerFilling.fill F c a (MovingFilling.size a.val) j (-q) σ =
        conj (MovingMarkerFilling.fill F c a (MovingFilling.size a.val) j q σ)
      simp only [MovingMarkerFilling.fill_at_size]
      exact (MovingMarkerFilling.orthogonal (c := c) (V := F.bin a j)
        (LinearIsometryEquiv.neg ℝ) q σ).trans
          (MovingMarkerFilling.conjugate (c := c) (V := F.bin a j) q σ).symm
    · simp [MovingMarkerFilling.fill, hi]
  · simp [MovingMarkerFilling.fill, hl]

private theorem density_neg (k : Shell a.val.hardCount) :
    (MovingHardGeometry.hardMeasure c (mate a).val).halfDensity (-k) =
      (MovingHardGeometry.hardMeasure c a.val).halfDensity k :=
  (MovingHardGeometry.hardMeasure c a.val).rotate (LinearIsometryEquiv.neg ℝ) k

private theorem generators_ordered_mate (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    ∀ᵐ e ∂shellMeasure a.val,
      generatorRead (first := first) x F (mate a) (x.θ.boundary.symmetry.mate t) i
        (activeGraphNeg a (physical c a.val e)) =
        conj (generatorRead (first := first) x F a t i (physical c a.val e)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (occupation_read_mate x t)] with e he
  let z := (physical c a.val e).1
  change OccupationRead.read x (x.θ.boundary.symmetry.mate t) (occupationNeg e.1) =
    conj (OccupationRead.read x t e.1) at he
  have hdomain := domain_neg a.val first z
  have hfill := fill_neg (c := c) F a e.2.2.1 i.1.1 e.2.2.2.1 e.2.2.2.2
  change generatorRead (first := first) x F (mate a) (x.θ.boundary.symmetry.mate t) i
       (baseNeg z, occupationNeg e.1, -e.2.1, occupationNeg e.2.2) =
    conj (generatorRead (first := first) x F a t i (z,e))
  unfold generatorRead
  rw [show (mate a).val.fibreDomain first (baseNeg z).1 (baseNeg z).2 ↔ _ from hdomain]
  by_cases hz : a.val.fibreDomain first z.1 z.2
  · rw [ite_eq_left hz, ite_eq_left hz, he, density_neg]
    have hp : (mate a).val.phase b.b (baseNeg z).1 = conj (a.val.phase b.b z.1) :=
      Cell.phase_mate a.val b.b z.1
    have hh := (congrArg
      (MovingComplement.hard c a.val.mate i.1.2.1 i.1.2.2.1 i.1.2.2.2)
      (vacancyShape_neg e.2.1)).trans
        (MovingComplement.hard_mate c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape e.2.1))
    change MovingComplement.hard c (mate a).val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape (-e.2.1)) = _ at hh
    simp only [hp, hh, MovingComplement.fillingWave, occupationNeg, hfill, map_mul, Complex.conj_ofReal]
  · simp only [ite_eq_right hz, map_zero]

theorem generator_mate (t : x.H.E) (i : MovingComplement.Index (N (rowCell a))) :
    ∀ᵐ ze ∂(B).graphMeasure,
      generatorRead (first := first) x F (mate a) (x.θ.boundary.symmetry.mate t) i (activeGraphNeg a ze) =
        conj (generatorRead (first := first) x F a t i ze) := by
  rw [← (B).physicalLaw.map_eq]
  exact (physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr
    (generators_ordered_mate (first := first) x F a t i)

private theorem mate_norm (t : x.H.E) : ‖x.θ.boundary.symmetry.mate t‖ = ‖t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re (x.θ.boundary.symmetry.anti t t)
  simpa only [Complex.conj_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

private abbrev InternalSpace (N : ℕ) := (MovingCellInternal.internal x.H N).E

/-- The conjugate-linear mate on the travelling vector at every internal index. -/
def internalMate (N : ℕ) : InternalSpace x N →SL[starRingEnd ℂ] InternalSpace x N := by
  let M := RowMate.mateOp x.θ.boundary.symmetry
  let L : InternalSpace x N →ₛₗ[starRingEnd ℂ] InternalSpace x N :=
    { toFun := fun u => ⟨fun i => M (u i), (lp.memℓp u).mono' (fun i => (mate_norm x (u i)).le)⟩
      map_add' := fun v w => lp.ext (funext fun i => M.map_add (v i) (w i))
      map_smul' := fun z v => lp.ext (funext fun i => M.map_smulₛₗ z (v i)) }
  exact L.mkContinuous 1 fun u => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun i => (mate_norm x (u i)).le)

@[simp] theorem internalMate_apply (N : ℕ) (u : InternalSpace x N) (i : MovingCellInternal.Allowed N) :
    internalMate x N u i = x.θ.boundary.symmetry.mate (u i) := rfl

/-- Reflect the Bochner section and take the coordinatewise travelling mate. -/
def sectionMate (N : ℕ) :
    Lp (InternalSpace x N) 2 (volume : Measure Base) →SL[starRingEnd ℂ]
      Lp (InternalSpace x N) 2 (volume : Measure Base) :=
  ((internalMate x N).compLpL 2 (volume : Measure Base)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ baseNeg baseNeg_preserving (p := 2)).toContinuousLinearMap

theorem sectionMate_ae (N : ℕ) (u : Lp (InternalSpace x N) 2 (volume : Measure Base)) :
    ∀ᵐ z ∂(volume : Measure Base), sectionMate x N u z = internalMate x N (u (baseNeg z)) := by
  let P : Lp (InternalSpace x N) 2 (volume : Measure Base) :=
    Lp.compMeasurePreserving baseNeg baseNeg_preserving u
  filter_upwards [(internalMate x N).coeFn_compLpL P, Lp.coeFn_compMeasurePreserving u baseNeg_preserving]
    with z h₁ h₂
  rw [show sectionMate x N u z = internalMate x N (P z) from h₁]
  exact congrArg (internalMate x N) h₂

private def conjOp : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := conj
  map_add' := map_add (starRingEnd ℂ)
  map_smul' := map_mul (starRingEnd ℂ)
  cont := Complex.continuous_conj

private theorem zero_of_indicators {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace A] {μ : Measure A}
    (T : Lp E 2 (volume : Measure Base) →SL[starRingEnd ℂ] Lp ℂ 2 μ)
    (generators : Set E) (hd : Dense (Submodule.span ℂ generators : Set E))
    (hT : ∀ v ∈ generators, ∀ {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞),
      T (indicatorConstLp 2 hs hν v) = 0)
    (u : Lp E 2 (volume : Measure Base)) : T u = 0 := by
  let G := LinearMap.ker T.toLinearMap
  have hG : IsClosed (G : Set (Lp E 2 (volume : Measure Base))) :=
    isClosed_singleton.preimage T.continuous
  change u ∈ G
  refine Lp.induction (by simp) (fun w => w ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let I := indicatorMap (E := E) hs hν.ne
    let V := G.comap I.toLinearMap
    have hV : IsClosed (V : Set E) := hG.preimage I.continuous
    have hspan : Submodule.span ℂ generators ≤ V := Submodule.span_le.mpr fun w hw => hT w hw hs hν.ne
    have hv : v ∈ V := closure_minimal hspan hV (hd v)
    exact hv
  · intro f g _ _ _ hf hg
    exact G.add_mem hf hg

private theorem read_mask
    (v : (product (first := first) x a hN).internal.E)
    (u : Lp (product (first := first) x a hN).internal.E 2 (volume : Measure Base))
    (R : Base × Ordered a.val → ℂ) (hR : Measurable R)
    (hRK : ∀ z : Base, (fun e => R (z,e)) =ᵐ[occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2)]
      localRead (first := first) x F a hN hmargin z v)
    (s : Set Base) (hs : MeasurableSet s)
    (hu : ∀ᵐ z ∂(volume : Measure Base), u z = if z ∈ s then v else 0) :
    ((B).read u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure]
      fun ze => if ze.1 ∈ s then R ze else 0 := by
  let G (ze : Base × Ordered a.val) : ℂ := if ze.1 ∈ s then R ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst) hR measurable_const
  apply (B).ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable ((B).read u)).measurable hG)
  filter_upwards [(B).slices u, hu] with z hz hw
  by_cases hz' : z ∈ s
  · rw [hw, ite_eq_left hz'] at hz
    exact hz.trans <| (hRK z).symm.mono (fun e he => by simpa only [G, ite_eq_left hz'] using he)
  · rw [hw, ite_eq_right hz', map_zero] at hz
    exact hz.trans ((Lp.coeFn_zero ℂ 2 _).mono
      (fun e he => by simpa only [G, ite_eq_right hz', Pi.zero_apply] using he))

private theorem internalMate_pair (N : ℕ) (t : x.H.E) (i : MovingCellInternal.Allowed N) :
    internalMate x N ((MovingCellInternal.split x.H N).pair t (MovingCellInternal.basis N i)) =
      (MovingCellInternal.split x.H N).pair (x.θ.boundary.symmetry.mate t) (MovingCellInternal.basis N i) := by
  apply lp.ext
  funext j
  rw [internalMate_apply, MovingCellInternal.split_pair_apply, MovingCellInternal.split_pair_apply,
    orthonormal_iff_ite.mp (MovingCellInternal.basis N).orthonormal]
  change RowMate.mateOp x.θ.boundary.symmetry ((if j = i then (1 : ℂ) else 0) • t) = _
  simp only [map_smulₛₗ, RowMate.mateOp_apply]
  by_cases hji : j = i <;> simp [hji]

/-- The actual graph read intertwines coordinatewise travelling mate and
conjugate reflection of the whole ordered physical tuple. -/
theorem graph_read_mate (u : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base)) :
    ∀ᵐ ze ∂(B).graphMeasure,
      (B').read (sectionMate x (N (rowCell a)) u) (activeGraphNeg a ze) = conj ((B).read u ze) := by
  let P : Lp ℂ 2 (B').graphMeasure →L[ℂ] Lp ℂ 2 (B).graphMeasure :=
    (Lp.compMeasurePreservingₗᵢ ℂ (activeGraphNeg a) (graphNeg_preserving x F a hN hmargin)
      (p := 2)).toContinuousLinearMap
  let L : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base) →SL[starRingEnd ℂ]
      Lp ℂ 2 (B).graphMeasure := P.comp ((B').read.comp (sectionMate x (N (rowCell a))))
  let J : Lp ℂ 2 (B).graphMeasure →SL[starRingEnd ℂ] Lp ℂ 2 (B).graphMeasure := conjOp.compLpL 2 (B).graphMeasure
  let V : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base) →SL[starRingEnd ℂ]
      Lp ℂ 2 (B).graphMeasure := J.comp (B).read
  have hL (u : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base)) :
      (L u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure]
        (fun ze => (B').read (sectionMate x (N (rowCell a)) u) (activeGraphNeg a ze)) :=
    Lp.coeFn_compMeasurePreserving ((B').read (sectionMate x (N (rowCell a)) u))
      (graphNeg_preserving x F a hN hmargin)
  have hV (u : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base)) :
      (V u : Base × Ordered a.val → ℂ) =ᵐ[(B).graphMeasure] fun ze => conj ((B).read u ze) :=
    conjOp.coeFn_compLpL ((B).read u)
  have hEq : L u = V u := by
    apply sub_eq_zero.mp
    change (L - V) u = 0
    apply zero_of_indicators _ (pairGenerators (first := first) x a hN)
      (dense_pairGenerators (first := first) x a hN) ?_ u
    intro v hv s hs hν
    let I : Lp (InternalSpace x (N (rowCell a))) 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
    rcases hv with ⟨⟨t,i⟩,rfl⟩
    have hI : ∀ᵐ z ∂(volume : Measure Base), I z = if z ∈ s then
        (product (first := first) x a hN).split.pair t ((product (first := first) x a hN).basis i)
        else 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hν)
        (c := (product (first := first) x a hN).split.pair t ((product (first := first) x a hN).basis i))]
        with z hz
      exact hz.trans (Set.indicator_apply _ _ _)
    let R := generatorRead (first := first) x F a t i
    let R' := generatorRead (first := first) x F (mate a) (x.θ.boundary.symmetry.mate t) i
    have hRead := read_mask x F a hN hmargin _ I R (measurable_generatorRead x F a t i)
      (generatorRead_ae (first := first) x F a hN hmargin t i) s hs hI
    have hI' : ∀ᵐ z ∂(volume : Measure Base), sectionMate x (N (rowCell a)) I z =
        if z ∈ baseNeg ⁻¹' s then
          (product (first := first) x (mate a) hN).split.pair (x.θ.boundary.symmetry.mate t)
            ((product (first := first) x (mate a) hN).basis i)
        else 0 := by
      filter_upwards [sectionMate_ae x (N (rowCell a)) I, baseNeg_preserving.quasiMeasurePreserving.ae hI]
        with z hz hi
      rw [hz, hi]
      change _ = if baseNeg z ∈ s then _ else 0
      by_cases hm : baseNeg z ∈ s
      · exact (congrArg (internalMate x (N (rowCell a))) (ite_eq_left hm)).trans
          ((internalMate_pair x (N (rowCell a)) t i).trans (ite_eq_left hm).symm)
      · exact (congrArg (internalMate x (N (rowCell a))) (ite_eq_right hm)).trans
          ((map_zero (internalMate x (N (rowCell a)))).trans (ite_eq_right hm).symm)
    have hRead' := read_mask x F (mate a) hN hmargin _ (sectionMate x (N (rowCell a)) I)
      R' (measurable_generatorRead (first := first) x F (mate a) _ i)
      (generatorRead_ae (first := first) x F (mate a) hN hmargin _ i)
      (baseNeg ⁻¹' s) (hs.preimage baseNeg_preserving.measurable) hI'
    have hr := (graphNeg_preserving x F a hN hmargin).quasiMeasurePreserving.ae hRead'
    apply sub_eq_zero.mpr
    change L I = V I
    apply Lp.ext
    filter_upwards [hL I, hV I, hRead, hr, generator_mate x F a hN hmargin t i]
      with ze hl hv hr hr' hm
    change (B').read (sectionMate x (N (rowCell a)) I) (activeGraphNeg a ze) =
      (if baseNeg (baseNeg ze.1) ∈ s then R' (activeGraphNeg a ze) else 0) at hr'
    change R' (activeGraphNeg a ze) = conj (R ze) at hm
    rw [hl, hv, hr, hr', hm]
    have hbase : baseNeg (baseNeg ze.1) = ze.1 := by simp [baseNeg]
    rw [hbase]
    split_ifs <;> simp
  have hLu := hL u
  rw [hEq] at hLu
  exact hLu.symm.trans (hV u)

/-- The ordered coefficient of the actual moving state intertwines the two
mate sections on the original shell measure. -/
theorem coefficient_mate
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (v' : MovingCellCoefficients.State (mate a).val c first (N (rowCell a)))
    (h : ∀ᵐ z ∂(volume : Measure Base),
      MovingCellSections.curry x v' z =
        internalMate x (N (rowCell a)) (MovingCellSections.curry x v (baseNeg z))) :
    ∀ᵐ e ∂shellMeasure a.val,
      coefficient x F (mate a) hN hmargin v' (orderedNeg a.val e) =
        conj (coefficient x F a hN hmargin v e) := by
  have hu : MovingCellSections.curry x v' = sectionMate x (N (rowCell a)) (MovingCellSections.curry x v) :=
    Lp.ext <| (h.and (sectionMate_ae x (N (rowCell a)) (MovingCellSections.curry x v))).mono
      (fun _ hz => hz.1.trans hz.2.symm)
  have hg := (B).physicalLaw.quasiMeasurePreserving.ae
    (graph_read_mate x F a hN hmargin (MovingCellSections.curry x v))
  filter_upwards [hg, coefficient_ae x F a hN hmargin v,
    (orderedNeg_preserving a.val).quasiMeasurePreserving.ae (coefficient_ae x F (mate a) hN hmargin v')]
    with e he hl hr
  have hm : physical c (mate a).val (orderedNeg a.val e) = activeGraphNeg a (physical c a.val e) :=
    physical_neg c a.val e
  refine hr.trans ((congrArg (fun u =>
    (B').read u (physical c (mate a).val (orderedNeg a.val e))) hu).trans ?_)
  exact (congrArg (fun ze => (B').read (sectionMate x (N (rowCell a)) (MovingCellSections.curry x v)) ze)
    hm).trans (he.trans (congrArg (conj : ℂ → ℂ) hl.symm))

/-- The ordered relation in the coordinatewise orientation of the reflected input. -/
theorem coefficient_of_curry_reflect
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (v' : MovingCellCoefficients.State (mate a).val c first (N (rowCell a)))
    (h : ∀ᵐ z ∂(volume : Measure Base), ∀ i : MovingCellInternal.Allowed (N (rowCell a)),
      MovingCellSections.curry x v' (baseNeg z) i =
        x.θ.boundary.symmetry.mate (MovingCellSections.curry x v z i)) :
    ∀ᵐ e ∂shellMeasure a.val,
      coefficient x F (mate a) hN hmargin v' (orderedNeg a.val e) =
        conj (coefficient x F a hN hmargin v e) := by
  apply coefficient_mate x F a hN hmargin v v'
  filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae h] with z hz
  have hz' : baseNeg (baseNeg z) = z := by simp [baseNeg]
  apply lp.ext
  funext i
  exact (congrArg (fun z' => MovingCellSections.curry x v' z' i) hz').symm.trans (hz i)

open MovingBlockSymmetrization
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

def tripleNeg {n h l : ℕ} (q : Shell n × Shell h × Shell l) :
    Shell n × Shell h × Shell l := (-q.1, -q.2.1, -q.2.2)

private theorem tripleNeg_preserving (n h l : ℕ) :
    MeasurePreserving tripleNeg
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod (volume : Measure (Shell l))))
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod (volume : Measure (Shell l)))) :=
  (shellNeg_preserving n).prod ((shellNeg_preserving h).prod (shellNeg_preserving l))

theorem raw_mate
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (v' : MovingCellCoefficients.State (mate a).val c first (N (rowCell a)))
    (h : ∀ᵐ z ∂(volume : Measure Base), ∀ i : MovingCellInternal.Allowed (N (rowCell a)),
      MovingCellSections.curry x v' (baseNeg z) i =
        x.θ.boundary.symmetry.mate (MovingCellSections.curry x v z i))
    (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        raw x F (mate a) hN hmargin v' n l (tripleNeg q) t f =
          conj (raw x F a hN hmargin v n l q t f) := by
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  have hc := (ae_shell_iff (a := a.val)).mp
    (coefficient_of_curry_reflect x F a hN hmargin v v' h) n l t f
  have hl := (ae_shell_iff (a := a.val)).mp (coefficient_ae x F a hN hmargin v) n l t f
  have hr := (ae_shell_iff (a := (mate a).val)).mp (coefficient_ae x F (mate a) hN hmargin v') n l t f
  have hneg := (tripleNeg_preserving n (mate a).val.hardCount l).quasiMeasurePreserving
  filter_upwards [hc, hl, raw_ae x F a hN hmargin v t f, hneg.ae hr,
    hneg.ae (raw_ae x F (mate a) hN hmargin v' t f)] with q hq hL hraw hR hraw'
  exact hraw'.trans (hR.symm.trans (hq.trans (congrArg (conj : ℂ → ℂ) (hL.trans hraw.symm))))

private theorem orderedCoefficient_mate {n h l : ℕ} {g g' : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q : Shell n × Shell h × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      ∀ t f, g' (tripleNeg q) t f = conj (g q t f)) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient g' (-k) σ = conj (orderedCoefficient g k σ) := by
  let μ := (volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod (volume : Measure (Shell l)))
  let A := (appendMeasurableEquiv n h l)
  have hA : MeasurePreserving A μ volume := appendBlocks_preserving n h l
  have hS : Measure.QuasiMeasurePreserving A.symm volume μ :=
    hA.map_eq ▸ A.quasiMeasurePreserving_symm μ
  filter_upwards [hS.ae he] with k hk σ
  have hkn : (appendBlocks n h l).symm (-k) = tripleNeg ((appendBlocks n h l).symm k) := rfl
  unfold orderedCoefficient
  rw [hkn]
  dsimp only
  by_cases hs : ((appendBlocks n h l).symm σ).2.1 = fun _ => sc
  · simp only [ite_eq_left hs]
    exact hk _ _
  · simp only [ite_eq_right hs, map_zero]

private theorem assemble_mate {n h l : ℕ} {g g' : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q : Shell n × Shell h × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      ∀ t f, g' (tripleNeg q) t f = conj (g q t f)) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      assemble (orderedCoefficient g') (-k) σ = conj (assemble (orderedCoefficient g) k σ) := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (orderedCoefficient_mate he)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  change (symmetrization n h l : ℂ) *
    ((∑ π : Equiv.Perm (Fin (n + (h + l))), orderedCoefficient g' (-(k ∘ π)) (σ ∘ π)) / _) =
      conj ((symmetrization n h l : ℂ) *
        ((∑ π : Equiv.Perm (Fin (n + (h + l))), orderedCoefficient g (k ∘ π) (σ ∘ π)) / _))
  simp only [hk, map_mul, map_div₀, map_sum, Complex.conj_ofReal, map_natCast]

private theorem occupationSector_mate {h : ℕ} {g g' : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ q : Shell n × Shell h × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      ∀ t f, g' n l (tripleNeg q) t f = conj (g n l q t f))
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      occupationSector g' d (-k) σ = conj (occupationSector g d k σ) := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece g' q (-k) σ = conj (piece g q k σ) := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_mate (he n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  simp only [occupationSector, Finset.sum_apply, map_sum, hk]

/-- The actual Fock isometry takes mate inputs to mate vectors. -/
theorem attach_mate
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    (ho' : MovingPhysicalAttachment.OrderedData (first := first) x F (mate a) hN hmargin)
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    (v' : MovingCellCoefficients.State (mate a).val c first (N (rowCell a)))
    (h : ∀ᵐ z ∂(volume : Measure Base), ∀ i : MovingCellInternal.Allowed (N (rowCell a)),
      MovingCellSections.curry x v' (baseNeg z) i =
        x.θ.boundary.symmetry.mate (MovingCellSections.curry x v z i)) :
    MovingPhysicalAttachment.attach x F (mate a) hN hmargin ho' v' =
      x.θ.boundary.symmetry.mate (MovingPhysicalAttachment.attach x F a hN hmargin ho v) := by
  let w := MovingPhysicalAttachment.attach x F a hN hmargin ho v
  let w' := MovingPhysicalAttachment.attach x F (mate a) hN hmargin ho' v'
  let S := x.θ.boundary.symmetry
  change w' = S.mate w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (S.mate w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (raw x F a hN hmargin v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v) d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (raw x F (mate a) hN hmargin v') d :=
    attachOccupations_wave x.F (movingBands_disjoint c (mate a).val.scale)
      (MovingPhysicalAttachment.admissible x F (mate a) hN hmargin ho' v') d
  have ho := occupationSector_mate (raw_mate x F a hN hmargin v v' h) d
  have hh : ∀ᵐ k : Shell d ∂volume, x.F.wave d w' (-k) = x.F.wave d (S.mate w) (-k) := by
    filter_upwards [hL, (shellNeg_preserving d).quasiMeasurePreserving.ae hR, ho,
      (shellNeg_preserving d).quasiMeasurePreserving.ae (vacancyFock_wave_mate x.F S w d)]
      with k h₁ h₂ h₃ h₄
    funext σ
    have hM : x.F.wave d (S.mate w) (-k) σ = conj (x.F.wave d w k σ) := by
      simpa only [QG.Boson.mateSector, neg_neg] using congrFun h₄ σ
    exact (congrFun h₂ σ).trans ((h₃ σ).trans ((congrArg (conj : ℂ → ℂ) (congrFun h₁ σ).symm).trans hM.symm))
  filter_upwards [(shellNeg_preserving d).quasiMeasurePreserving.ae hh] with k hk
  simpa only [neg_neg] using hk

end QG.Scalar.Binding.MovingGraphMate

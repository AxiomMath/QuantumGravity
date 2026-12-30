import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalMarkerFactor
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

/-! The positioned primary-marker factor for arbitrary moving coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingAttachedMarker

open MovingFieldGenerators (Base Ordered localRead product)
open MovingPhysicalMarkerFactor
open MovingFillingFamilies
open MovingFilling (size)

set_option maxHeartbeats 1200000

/-- The Lebesgue product law on a fixed travelling and filling spin branch. -/
abbrev chartMeasure (a : Cell) (t : ℕ) : Measure (OrderedShell a t) :=
  (volume : Measure (Shell t)).prod ((volume : Measure (Shell a.hardCount)).prod volume)

section Pullback

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  {ν : Measure A} {μ : Measure X} {φ : A → X}

private theorem pullback_memLp (hφ : Measurable φ) (hμ : Measure.map φ ν ≤ μ)
    (g : Lp ℂ 2 μ) : MemLp (g ∘ φ) 2 ν :=
  ((Lp.memLp g).mono_measure hμ).comp_of_map hφ.aemeasurable

/-- A branch whose pushforward is bounded by the full law gives a contractive
pullback of square-integrable classes. -/
private def pullback (hφ : Measurable φ) (hμ : Measure.map φ ν ≤ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := by
  let g' := fun g : Lp ℂ 2 μ => (pullback_memLp hφ hμ g).toLp (g ∘ φ)
  have h' (g : Lp ℂ 2 μ) : g' g =ᵐ[ν] g ∘ φ := (pullback_memLp hφ hμ g).coeFn_toLp
  have hq : Measure.QuasiMeasurePreserving φ ν μ := ⟨hφ, Measure.absolutelyContinuous_of_le hμ⟩
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := g'
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [h' (g + h), h' g, h' h, hq.ae (Lp.coeFn_add g h),
          Lp.coeFn_add (g' g) (g' h)] with k hsum hg hh hadd ht
        simpa only [hsum, ht, Pi.add_apply, hg, hh, Function.comp_apply] using hadd
      map_smul' := by
        intro z g
        apply Lp.ext
        filter_upwards [h' (z • g), h' g, hq.ae (Lp.coeFn_smul z g),
          Lp.coeFn_smul z (g' g)] with k hmul hg hsmul ht
        simpa only [RingHom.id_apply, hmul, ht, Pi.smul_apply, hg, Function.comp_apply] using hsmul }
  refine T.mkContinuous 1 fun g => ?_
  change ‖g' g‖ ≤ 1 * ‖g‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def g]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
  rw [← eLpNorm_map_measure ((Lp.memLp g).mono_measure hμ).aestronglyMeasurable hφ.aemeasurable]
  exact eLpNorm_mono_measure g hμ

private theorem pullback_ae (hφ : Measurable φ) (hμ : Measure.map φ ν ≤ μ)
    (g : Lp ℂ 2 μ) : pullback hφ hμ g =ᵐ[ν] fun k => g (φ k) :=
  (pullback_memLp hφ hμ g).coeFn_toLp

end Pullback

open private branchMeasure_map_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedCoefficients

private theorem ordered_measurable (a : Cell) {t : ℕ} (σ : Spins t) (ρ : Spins (size a)) :
    Measurable (ordered a σ ρ) := by
  rcases a with ⟨j,s,o,k⟩
  cases o
  · exact (MovingOrderedCoefficients.orderedBranch_measurableEmbedding 8 ⟨t,σ⟩ ⟨_,ρ⟩).measurable
  · exact (MovingOrderedCoefficients.orderedBranch_measurableEmbedding 7 ⟨t,σ⟩ ⟨_,ρ⟩).measurable

private theorem ordered_map_le (a : Cell) {t : ℕ} (σ : Spins t) (ρ : Spins (size a)) :
    Measure.map (ordered a σ ρ) (chartMeasure a t) ≤ MovingFieldBridge.shellMeasure a := by
  rcases a with ⟨j,s,o,k⟩
  cases o
  · exact branchMeasure_map_le 8 ⟨t,σ⟩ ⟨_,ρ⟩
  · exact branchMeasure_map_le 7 ⟨t,σ⟩ ⟨_,ρ⟩

private theorem graphPoint_map_le {c : Constants} {a : Cell} {t : ℕ}
    {μ : Measure (Base × Ordered a)}
    (hLaw : MeasurePreserving (MovingFieldBridge.physical c a) (MovingFieldBridge.shellMeasure a) μ)
    (σ : Spins t) (ρ : Spins (size a)) :
    Measure.map (graphPoint c a σ ρ) (chartMeasure a t) ≤ μ := by
  have h := Measure.map_mono (ordered_map_le a σ ρ) hLaw.measurable
  rw [Measure.map_map hLaw.measurable (ordered_measurable a σ ρ), hLaw.map_eq] at h
  exact h

private theorem graphPoint_qmp {c : Constants} {a : Cell} {t : ℕ}
    {μ : Measure (Base × Ordered a)}
    (hLaw : MeasurePreserving (MovingFieldBridge.physical c a) (MovingFieldBridge.shellMeasure a) μ)
    (σ : Spins t) (ρ : Spins (size a)) :
    Measure.QuasiMeasurePreserving (graphPoint c a σ ρ) (chartMeasure a t) μ := by
  constructor
  · change Measurable (MovingFieldBridge.physical c a ∘ ordered a σ ρ)
    exact hLaw.measurable.comp (ordered_measurable a σ ρ)
  · exact Measure.absolutelyContinuous_of_le (graphPoint_map_le hLaw σ ρ)

open private Positioned positioned_open from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private chartMultiplicity from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow
open private indicatorCLM indicatorValue_ae from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

private theorem positioned_measurable (c : Constants) (a : Cell) (t : ℕ) :
    MeasurableSet {k : OrderedShell a t | Positioned c a k.2.2} :=
  (positioned_open c a).measurableSet.preimage measurable_snd.snd

private def positionedPullback {c : Constants} {a : Cell} {t : ℕ}
    {μ : Measure (Base × Ordered a)}
    (hLaw : MeasurePreserving (MovingFieldBridge.physical c a) (MovingFieldBridge.shellMeasure a) μ)
    (σ : Spins t) (ρ : Spins (size a)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (chartMeasure a t) :=
  (chartMultiplicity a : ℂ)⁻¹ •
    (indicatorCLM (positioned_measurable c a t)).comp
      (pullback (hLaw.measurable.comp (ordered_measurable a σ ρ)) (graphPoint_map_le hLaw σ ρ))

private theorem positionedPullback_ae {c : Constants} {a : Cell} {t : ℕ}
    {μ : Measure (Base × Ordered a)}
    (hLaw : MeasurePreserving (MovingFieldBridge.physical c a) (MovingFieldBridge.shellMeasure a) μ)
    (σ : Spins t) (ρ : Spins (size a)) (g : Lp ℂ 2 μ) :
    positionedPullback hLaw σ ρ g =ᵐ[chartMeasure a t]
      positionedValue c a (fun k => g (graphPoint c a σ ρ k)) := by
  let P := pullback (hLaw.measurable.comp (ordered_measurable a σ ρ)) (graphPoint_map_le hLaw σ ρ)
  let d : ℂ := (chartMultiplicity a : ℂ)⁻¹
  let hS := positioned_measurable c a t
  change (d • indicatorCLM hS (P g) : Lp ℂ 2 (chartMeasure a t)) =ᵐ[chartMeasure a t] _
  filter_upwards [Lp.coeFn_smul d (indicatorCLM hS (P g)), indicatorValue_ae hS (P g),
    pullback_ae (hLaw.measurable.comp (ordered_measurable a σ ρ)) (graphPoint_map_le hLaw σ ρ) g]
      with k hd hI hp
  rw [hd, Pi.smul_apply]
  change indicatorCLM hS (P g) k = _ at hI
  rw [hI]
  by_cases hk : Positioned c a k.2.2
  · rw [indicator_of_mem (show k ∈ {k : OrderedShell a t | Positioned c a k.2.2} from hk), hp,
      positionedValue, ite_eq_left hk, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rfl
  · rw [indicator_of_notMem (show k ∉ {k : OrderedShell a t | Positioned c a k.2.2} from hk),
      smul_zero, positionedValue, ite_eq_right hk]

private theorem positionedValue_congr_ae {c : Constants} {a : Cell} {t : ℕ}
    {f g : OrderedShell a t → ℂ} (h : f =ᵐ[chartMeasure a t] g) :
    positionedValue c a f =ᵐ[chartMeasure a t] positionedValue c a g := by
  filter_upwards [h] with k hk
  exact congrArg (fun w : ℂ => if Positioned c a k.2.2 then w / (chartMultiplicity a : ℂ) else 0) hk

private theorem positionedValue_cut {c : Constants} {a : Cell} {t : ℕ}
    (P : OrderedShell a t → Prop) [DecidablePred P] (f : OrderedShell a t → ℂ) (k : OrderedShell a t) :
    positionedValue c a (fun q => if P q then f q else 0) k =
      if P k then positionedValue c a f k else 0 := by
  by_cases hp : P k
  · simp only [positionedValue, ite_eq_left hp]
  · simp only [positionedValue, ite_eq_right hp, zero_div, ite_self]

open private factors_indicator from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

section Bridge

variable {c : Constants} {a : Cell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : ∀ z : Base, E →L[ℂ] Lp ℂ 2
      (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2))}
    (B : MovingFieldBridge.Bridge (c := c) a K)

private theorem indicator_on_graph {v : E} {R : Base × Ordered a → ℂ}
    (hR : Measurable R) (hRK : ∀ᵐ z ∂(volume : Measure Base),
      (fun e => R (z,e)) =ᵐ[occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2)] K z v)
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    (B.read (indicatorConstLp 2 hs hν v) : Base × Ordered a → ℂ) =ᵐ[B.graphMeasure]
      fun ze => if ze.1 ∈ s then R ze else 0 := by
  let I : Lp E 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
  let G (ze : Base × Ordered a) : ℂ := if ze.1 ∈ s then R ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst) hR measurable_const
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read I)).measurable hG)
  have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) := indicatorConstLp_coeFn
  filter_upwards [hI, B.slices I, hRK] with z hz hS hRz
  apply hS.trans
  by_cases hz' : z ∈ s
  · rw [hz, indicator_of_mem hz']
    simpa only [G, ite_eq_left hz'] using hRz.symm
  · rw [hz, indicator_of_notMem hz', map_zero]
    simpa only [G, ite_eq_right hz', Pi.zero_def] using
      (Lp.coeFn_zero ℂ 2
        (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2)))

private theorem positioned_indicator_ae {v : E} {R : Base × Ordered a → ℂ}
    (hR : Measurable R) (hRK : ∀ᵐ z ∂(volume : Measure Base),
      (fun e => R (z,e)) =ᵐ[occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2)] K z v)
    {t : ℕ} (σ : Spins t) (ρ : Spins (size a))
    {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    positionedPullback B.physicalLaw σ ρ (B.read (indicatorConstLp 2 hs hν v)) =ᵐ[chartMeasure a t]
      fun k => if (graphPoint c a σ ρ k).1 ∈ s then
        positionedValue c a (fun k => R (graphPoint c a σ ρ k)) k else 0 := by
  let I : Lp E 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
  let G (ze : Base × Ordered a) : ℂ := if ze.1 ∈ s then R ze else 0
  have hRead : (B.read I : Base × Ordered a → ℂ) =ᵐ[B.graphMeasure] G :=
    indicator_on_graph B hR hRK hs hν
  have hq := graphPoint_qmp (c := c) (a := a) B.physicalLaw σ ρ
  have hBranch : (fun k => B.read I (graphPoint c a σ ρ k)) =ᵐ[chartMeasure a t]
      (fun k => G (graphPoint c a σ ρ k)) := hq.ae hRead
  have hChart := positionedPullback_ae B.physicalLaw σ ρ (B.read I)
  refine hChart.trans ((positionedValue_congr_ae (c := c) hBranch).trans ?_)
  exact ae_of_all _ (positionedValue_cut (c := c) (fun k => (graphPoint c a σ ρ k).1 ∈ s)
    (fun k => R (graphPoint c a σ ρ k)))

private theorem positioned_factors_of_generators
    (S : Set E) (hS : Dense (Submodule.span ℂ S : Set E))
    (R : S → Base × Ordered a → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : S, ∀ᵐ z ∂(volume : Measure Base),
      (fun e => R v (z,e)) =ᵐ[occupationMeasure.prod
        ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2)] K z v)
    {t : ℕ} (σ : Spins t) (ρ : Spins (size a))
    (hF : ∀ v : S, MovingMarkerClosed.Factors (chartMeasure a t) (markerMultiplier c a)
      (observe c a) (positionedValue c a fun k => R v (graphPoint c a σ ρ k)))
    (u : Lp E 2 (volume : Measure Base)) :
    MovingMarkerClosed.Factors (chartMeasure a t) (markerMultiplier c a) (observe c a)
      (positionedValue c a fun k => B.read u (graphPoint c a σ ρ k)) := by
  let ν := chartMeasure a t
  let W := markerMultiplier c a (t := t)
  let obs := observe c a (t := t)
  let T := (positionedPullback B.physicalLaw σ ρ).comp B.read
  have hmain : MovingMarkerClosed.Factors ν W obs (T u) := by
    refine MovingMarkerClosed.factors_of_indicator_generators ν W obs T S hS ?_ u
    intro v hv s hs hν
    let v' : S := ⟨v,hv⟩
    have hI := positioned_indicator_ae B (hR v') (hRK v') σ ρ hs hν
    have hF' := factors_indicator ν W obs (hF v')
      (fun k => (graphPoint c a σ ρ k).1) (observedBase c)
      (ae_of_all _ fun k _ => graphPoint_base c a σ ρ k) s
    exact MovingMarkerClosed.factors_congr ν W obs hI hF'
  exact MovingMarkerClosed.factors_congr ν W obs
    (positionedPullback_ae B.physicalLaw σ ρ (B.read u)).symm hmain

end Bridge

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

/-- On the positioned branch every Bochner section has the fixed marker
factor, with the original residual slots and the primary total momentum. -/
theorem positioned_read_factors (u : Lp ((product (first := first) x a hN).internal.E) 2
    (volume : Measure Base)) {t : ℕ} (σ : Spins t) (ρ : Spins (size a.val)) :
    MovingMarkerClosed.Factors (chartMeasure a.val t) (markerMultiplier c a.val) (observe c a.val)
      (positionedValue c a.val (fun k =>
        (MovingFieldBridge.bridge (first := first) x F a hN hmargin).read u
          (graphPoint c a.val σ ρ k))) := by
  refine positioned_factors_of_generators (MovingFieldBridge.bridge (first := first) x F a hN hmargin)
    (MovingFieldGenerators.pairGenerators (first := first) x a hN)
    (MovingFieldGenerators.dense_pairGenerators (first := first) x a hN)
    (MovingFieldGenerators.pairRead (first := first) x F a hN)
    (MovingFieldGenerators.measurable_pairRead (first := first) x F a hN)
    (fun v => ae_of_all _ fun z => MovingFieldGenerators.pairRead_ae (first := first) x F a hN hmargin v z)
    σ ρ ?_ u
  intro v
  obtain ⟨g, hg⟩ := positioned_pairRead_factor x F a first hN v σ ρ
  exact ⟨g, ae_of_all _ hg⟩

/-- The raw ordered coefficient has the same literal factor after applying
the positioned chart. -/
theorem positioned_raw_factors (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    {t : ℕ} (σ : Spins t) (ρ : Spins (size a.val)) :
    MovingMarkerClosed.Factors (chartMeasure a.val t) (markerMultiplier c a.val) (observe c a.val)
      (positionedValue c a.val (fun k =>
        MovingFieldBridge.raw x F a hN hmargin v t (size a.val) k σ ρ)) := by
  refine MovingMarkerClosed.factors_congr _ _ _ ?_ (positioned_read_factors (first := first)
    x F a hN hmargin (MovingCellSections.curry x v) σ ρ)
  filter_upwards [MovingFieldBridge.raw_ae x F a hN hmargin v σ ρ] with k hk
  change MovingFieldBridge.raw x F a hN hmargin v t (size a.val) k σ ρ =
    (MovingFieldBridge.bridge (first := first) x F a hN hmargin).read (MovingCellSections.curry x v)
      (graphPoint c a.val σ ρ k) at hk
  simp only [positionedValue, hk]

/-- The factor on the literal whole-shell positioned chart, read at each
ordered shell and hard-scalar spin branch. -/
theorem positionedChart_raw_factors (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    {t : ℕ} (σ : Spins t) (ρ : Spins (size a.val)) :
    MovingMarkerClosed.Factors (chartMeasure a.val t) (markerMultiplier c a.val) (observe c a.val)
      (fun k => MovingShiftedRow.positionedChart c a.val
        (MovingBlockSymmetrization.orderedCoefficient
          (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
        (Fin.append k.1 (Fin.append k.2.1 k.2.2))
        (Fin.append σ (Fin.append (fun _ => sc) ρ))) := by
  refine MovingMarkerClosed.factors_congr _ _ _ ?_ (positioned_raw_factors x F a hN hmargin v σ ρ)
  exact ae_of_all _ fun k => positionedChart_append c a.val _ k σ ρ

open private fillWindow secondWindow primary primary_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

open private index from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling in
private abbrev fillingSlot (a : Cell) := index a

/-- The actual marker product of the three primary slots. -/
def markerProduct (c : Constants) (a : Cell) {t : ℕ} (k : OrderedShell a t) : ℂ :=
  Complex.ofReal (∏ j : Fin 3,
    Body.marker a.scale true (frequency c (k.2.2 (fillingSlot a (.inr (.inl j))))))

private def residualBands (c : Constants) {a : Cell} {t : ℕ} (e : Observation a t) : Prop :=
  (∀ j, frequency c (e.digits j) ∈ fillWindow a.scale) ∧
    ∀ j, frequency c (e.secondary j) ∈ secondWindow a.scale

private theorem markerMultiplier_eq (c : Constants) {a : Cell} (hA : 0 < a.scale)
    {t : ℕ} (k : OrderedShell a t) :
    markerMultiplier c a k =
      markerProduct c a k * (if residualBands c (observe c a k) then 1 else 0) := by
  by_cases hk : Positioned c a k.2.2
  · have hr : residualBands c (observe c a k) := ⟨hk.1, hk.2.2⟩
    simp [markerMultiplier, markerProduct, hk, hr]
  · rw [markerMultiplier, ite_eq_right hk]
    by_cases hr : residualBands c (observe c a k)
    · have hprod : markerProduct c a k = 0 := by
        by_contra hn
        apply hk
        refine ⟨hr.1, ?_, hr.2⟩
        intro j
        rw [← primary_eq hA]
        intro hj
        have hzero : (∏ j : Fin 3, Body.marker a.scale true
            (frequency c (k.2.2 (fillingSlot a (.inr (.inl j)))))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hj
        exact hn (by rw [markerProduct, hzero, Complex.ofReal_zero])
      simp [hprod]
    · simp [hr]

/-- The positioned chart has the literal marker product. The remaining
frequency windows are functions only of the observed residual slots. -/
theorem positionedChart_raw_literal_factor
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) {t : ℕ}
    (σ : Spins t) (ρ : Spins (size a.val)) :
    MovingMarkerClosed.Factors (chartMeasure a.val t) (markerProduct c a.val) (observe c a.val)
      (fun k => MovingShiftedRow.positionedChart c a.val
        (MovingBlockSymmetrization.orderedCoefficient
          (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
        (Fin.append k.1 (Fin.append k.2.1 k.2.2))
        (Fin.append σ (Fin.append (fun _ => sc) ρ))) := by
  obtain ⟨g, hg⟩ := positionedChart_raw_factors x F a hN hmargin v σ ρ
  refine ⟨fun e => (if residualBands c e then 1 else 0) * g e, ?_⟩
  filter_upwards [hg] with k hk
  have hA : 0 < a.val.scale := (F.bands (rowCell a)).scale
  rw [hk, markerMultiplier_eq c hA, mul_assoc]

open private index appendBlocks appendBlocks_at appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-- Number of slots after removing the three primary marker momenta. -/
abbrev residualCount (a : Cell) (t : ℕ) : ℕ :=
  t + (a.hardCount + (a.scaleIndex ^ 8 * 2 + 3))

theorem chartSize (a : Cell) (t : ℕ) :
    t + (a.hardCount + size a) = residualCount a t + 3 := by
  simp only [size, residualCount, Nat.add_assoc]

private def fillingPrimaryLast (a : Cell) : Fin (size a) ≃
    Fin (a.scaleIndex ^ 8 * 2 + 3) ⊕ Fin 3 :=
  (MovingCanonicalRow.fillingIndex a).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

/-- The old ordered chart indices, placed with the primary triple last. -/
def primaryLast (a : Cell) (t : ℕ) : Fin (t + (a.hardCount + size a)) ≃
    Fin (residualCount a t + 3) :=
  (index t a.hardCount (size a)).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (fillingPrimaryLast a))).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _).symm).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          ((Equiv.sumCongr (index t a.hardCount
            (a.scaleIndex ^ 8 * 2 + 3)) (Equiv.refl _)).trans finSumFinEquiv))))

private abbrev residualIndex (a : Cell) (t : ℕ) :=
  index t a.hardCount (a.scaleIndex ^ 8 * 2 + 3)

private abbrev digitIndex (a : Cell) {t : ℕ} (j : Fin (a.scaleIndex ^ 8) × Fin 2) :
    Fin (residualCount a t) :=
  residualIndex a t (.inr (.inr (Fin.castAdd 3 (finProdFinEquiv j))))

private abbrev secondaryIndex (a : Cell) {t : ℕ} (j : Fin 3) : Fin (residualCount a t) :=
  residualIndex a t (.inr (.inr (Fin.natAdd (a.scaleIndex ^ 8 * 2) j)))

private theorem primaryLast_travel (a : Cell) {t : ℕ} (j : Fin t) :
    primaryLast a t (index t a.hardCount (size a) (.inl j)) =
      Fin.castAdd 3 (residualIndex a t (.inl j)) := by
  simp [primaryLast]

private theorem primaryLast_hard (a : Cell) {t : ℕ} (j : Fin a.hardCount) :
    primaryLast a t (index t a.hardCount (size a) (.inr (.inl j))) =
      Fin.castAdd 3 (residualIndex a t (.inr (.inl j))) := by
  simp [primaryLast]

private theorem primaryLast_digit (a : Cell) {t : ℕ} (j : Fin (a.scaleIndex ^ 8) × Fin 2) :
    primaryLast a t (index t a.hardCount (size a)
      (.inr (.inr (fillingSlot a (.inl j))))) = Fin.castAdd 3 (digitIndex a (t := t) j) := by
  have hj : fillingSlot a (.inl j) = MovingCanonicalRow.fillingIndex a (.inl (finProdFinEquiv j)) := by
    change _ = fillingSlot a (.inl (finProdFinEquiv.symm (finProdFinEquiv j)))
    rw [Equiv.symm_apply_apply]
  simp [hj, primaryLast, fillingPrimaryLast]

private theorem primaryLast_primary (a : Cell) {t : ℕ} (j : Fin 3) :
    primaryLast a t (index t a.hardCount (size a)
      (.inr (.inr (fillingSlot a (.inr (.inl j)))))) = Fin.natAdd (residualCount a t) j := by
  change primaryLast a t (index t a.hardCount (size a)
    (.inr (.inr (MovingCanonicalRow.fillingIndex a (.inr (.inl j)))))) = _
  simp [primaryLast, fillingPrimaryLast]

private theorem primaryLast_secondary (a : Cell) {t : ℕ} (j : Fin 3) :
    primaryLast a t (index t a.hardCount (size a)
      (.inr (.inr (fillingSlot a (.inr (.inr j)))))) =
        Fin.castAdd 3 (secondaryIndex a (t := t) j) := by
  change primaryLast a t (index t a.hardCount (size a)
    (.inr (.inr (MovingCanonicalRow.fillingIndex a (.inr (.inr j)))))) = _
  simp [primaryLast, fillingPrimaryLast]

private theorem primaryLast_preserving (a : Cell) (t : ℕ) :
    MeasurePreserving (fun k : Shell (residualCount a t + 3) => k ∘ primaryLast a t)
      volume volume := by
  have h : (fun k : Shell (residualCount a t + 3) => k ∘ primaryLast a t) =
      MeasurableEquiv.piCongrLeft (fun _ => Space3) (primaryLast a t).symm := by
    funext k i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [h]
  exact volume_measurePreserving_piCongrLeft _ _

private def observationOfResidual (a : Cell) {t : ℕ} (Q : Space3)
    (k : Shell (residualCount a t)) : Observation a t where
  travelling := fun j => k (residualIndex a t (.inl j))
  hard := fun j => k (residualIndex a t (.inr (.inl j)))
  digits := fun j => k (digitIndex a j)
  secondary := fun j => k (secondaryIndex a j)
  primaryMomentum := Q

private def residualScalar (a : Cell) {t : ℕ} (σ : Spins (residualCount a t)) : Prop :=
  (∀ j : Fin a.hardCount, σ (residualIndex a t (.inr (.inl j))) = sc) ∧
    (∀ j : Fin (a.scaleIndex ^ 8) × Fin 2, σ (digitIndex a j) = sc) ∧
      ∀ j : Fin 3, σ (secondaryIndex a j) = sc

private theorem primaryLast_slots {V : Type*} (a : Cell) {t : ℕ}
    (k : Fin (residualCount a t + 3) → V)
    (q : (Fin t → V) × (Fin a.hardCount → V) × (Fin (size a) → V))
    (hq : appendBlocks t a.hardCount (size a) q = k ∘ primaryLast a t) :
    (∀ j, q.1 j = k (Fin.castAdd 3 (residualIndex a t (.inl j)))) ∧
    (∀ j, q.2.1 j = k (Fin.castAdd 3 (residualIndex a t (.inr (.inl j))))) ∧
    (∀ j, q.2.2 (fillingSlot a (.inl j)) = k (Fin.castAdd 3 (digitIndex a j))) ∧
    (∀ j, q.2.2 (fillingSlot a (.inr (.inr j))) = k (Fin.castAdd 3 (secondaryIndex a j))) ∧
    (∀ j, q.2.2 (fillingSlot a (.inr (.inl j))) = k (Fin.natAdd (residualCount a t) j)) := by
  have hat (i : Fin t ⊕ Fin a.hardCount ⊕ Fin (size a)) :
      Sum.elim q.1 (Sum.elim q.2.1 q.2.2) i =
        k (primaryLast a t (index t a.hardCount (size a) i)) :=
    (appendBlocks_at q i).symm.trans (congrFun hq (index t a.hardCount (size a) i))
  exact ⟨fun j => by simpa only [Sum.elim_inl, primaryLast_travel] using hat (Sum.inl j),
    fun j => by simpa only [Sum.elim_inl, Sum.elim_inr, primaryLast_hard] using hat (Sum.inr (Sum.inl j)),
    fun j => by
      simpa only [Sum.elim_inr, primaryLast_digit] using (hat (Sum.inr (Sum.inr (fillingSlot a (.inl j))))),
    fun j => by
      simpa only [Sum.elim_inr, primaryLast_secondary] using
        (hat (Sum.inr (Sum.inr (fillingSlot a (.inr (.inr j)))))),
    fun j => by
      simpa only [Sum.elim_inr, primaryLast_primary] using
        (hat (Sum.inr (Sum.inr (fillingSlot a (.inr (.inl j))))))⟩

private theorem primaryLast_observe {a : Cell} {t : ℕ}
    {k : Shell (residualCount a t + 3)} {q : OrderedShell a t}
    (hq : appendBlocks t a.hardCount (size a) q = k ∘ primaryLast a t) :
    observe c a q =
      observationOfResidual a (Body.momentum c (k ∘ Fin.natAdd (residualCount a t)))
        (k ∘ Fin.castAdd 3) := by
  obtain ⟨ht, hh, hd, hs, hp⟩ := primaryLast_slots a k q hq
  have he : (fun j => q.2.2 (fillingSlot a (.inr (.inl j)))) =
      k ∘ Fin.natAdd (residualCount a t) := funext hp
  unfold observe observationOfResidual
  congr 1
  · exact funext ht
  · exact funext hh
  · exact funext hd
  · exact funext hs
  · exact congrArg (Body.momentum c) he

private theorem primaryLast_marker {a : Cell} {t : ℕ}
    {k : Shell (residualCount a t + 3)} {q : OrderedShell a t}
    (hq : appendBlocks t a.hardCount (size a) q = k ∘ primaryLast a t) :
    markerProduct c a q =
      (∏ j : Fin 3, Body.marker a.scale true (frequency c (k (Fin.natAdd (residualCount a t) j)))) := by
  simp only [markerProduct, (primaryLast_slots a k q hq).2.2.2.2]

private theorem primaryLast_spinTests {a : Cell} {t : ℕ}
    {σ : Spins (residualCount a t + 3)}
    {s : Spins t × Spins a.hardCount × Spins (size a)}
    (hs : appendBlocks t a.hardCount (size a) s = σ ∘ primaryLast a t) :
    (s.2.1 = fun _ => sc) ∧ s.2.2 = vacancyScalarSpin (size a) ↔
      residualScalar a (σ ∘ Fin.castAdd 3) ∧
        ∀ j : Fin 3, σ (Fin.natAdd (residualCount a t) j) = sc := by
  obtain ⟨_, hh, hd, hS, hp⟩ := primaryLast_slots a σ s hs
  constructor
  · rintro ⟨hh',hf'⟩
    refine ⟨⟨fun j => (hh j).symm.trans (congrFun hh' j),
      fun j => (hd j).symm.trans (congrFun hf' _),
      fun j => (hS j).symm.trans (congrFun hf' _)⟩,
      fun j => (hp j).symm.trans (congrFun hf' _)⟩
  · rintro ⟨⟨hh',hd',hS'⟩,hp'⟩
    refine ⟨funext fun j => (hh j).trans (hh' j), funext fun j => ?_⟩
    obtain ⟨i,rfl⟩ := (fillingSlot a).surjective j
    rcases i with i | (i | i)
    · exact (hd i).trans (hd' i)
    · exact (hp i).trans (hp' i)
    · exact (hS i).trans (hS' i)

private theorem primaryLast_ae {a : Cell} {t : ℕ} {P : Shell (residualCount a t + 3) → Prop}
    (h : ∀ᵐ q ∂chartMeasure a t, P (appendBlocks t a.hardCount (size a) q ∘ (primaryLast a t).symm)) :
    ∀ᵐ k ∂volume, P k := by
  have hm := appendBlocks_preserving t a.hardCount (size a)
  have he := (appendMeasurableEquiv t a.hardCount (size a)).measurableEmbedding
  have ho : ∀ᵐ k ∂(volume : Measure (Shell (t + (a.hardCount + size a)))),
      P (k ∘ (primaryLast a t).symm) := by
    rw [← hm.map_eq]
    exact he.ae_map_iff.mpr h
  filter_upwards [(primaryLast_preserving a t).quasiMeasurePreserving.ae ho] with k hk
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hk

open MovingBlockSymmetrization (orderedCoefficient)

/-- The whole-shell shifted-row factor after moving the primary triple to
the last slots. The filling-spin premise is the support of the physical
filling profile on its scalar string. -/
theorem primaryLast_chart_factor
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (t : ℕ)
    (hfill : ∀ᵐ k ∂chartMeasure a.val t, ∀ σ : Spins t, ∀ ρ : Spins (size a.val),
      MovingFieldBridge.raw x F a hN hmargin v t (size a.val) k σ ρ ≠ 0 →
        ρ = vacancyScalarSpin (size a.val)) :
    ∃ g : Space3 → Sector (residualCount a.val t),
      ∀ᵐ k : Shell (residualCount a.val t + 3) ∂volume, ∀ σ,
        MovingShiftedRow.positionedChart c a.val
          (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
          (k ∘ primaryLast a.val t) (σ ∘ primaryLast a.val t) =
        if ∀ j : Fin 3, σ (Fin.natAdd (residualCount a.val t) j) = sc then
          (∏ j : Fin 3, Body.marker a.val.scale true
            (frequency c (k (Fin.natAdd (residualCount a.val t) j)))) *
            g (Body.momentum c (k ∘ Fin.natAdd (residualCount a.val t)))
              (k ∘ Fin.castAdd 3) (σ ∘ Fin.castAdd 3)
        else 0 := by
  let scalar := vacancyScalarSpin (size a.val)
  choose f hf using fun σ : Spins t =>
    positionedChart_raw_literal_factor x F a hN hmargin v σ scalar
  let g (Q : Space3) (k : Shell (residualCount a.val t)) (σ : Spins (residualCount a.val t)) :=
    if residualScalar a.val σ then
      f (fun j => σ (residualIndex a.val t (.inl j))) (observationOfResidual a.val Q k)
    else 0
  refine ⟨g, primaryLast_ae (a := a.val) (t := t) ?_⟩
  filter_upwards [ae_all_iff.mpr hf, hfill] with q hq hF σ
  let k := appendBlocks t a.val.hardCount (size a.val) q ∘ (primaryLast a.val t).symm
  have hK : appendBlocks t a.val.hardCount (size a.val) q = k ∘ primaryLast a.val t := by
    funext j
    simp [k, Function.comp_apply]
  obtain ⟨s, hs⟩ := (appendBlocks t a.val.hardCount (size a.val)).surjective
    (σ ∘ primaryLast a.val t)
  have hS := primaryLast_spinTests hs
  have ht : s.1 = fun j => σ (Fin.castAdd 3 (residualIndex a.val t (.inl j))) :=
    funext (primaryLast_slots a.val σ s hs).1
  change MovingShiftedRow.positionedChart c a.val
    (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
    (k ∘ primaryLast a.val t) (σ ∘ primaryLast a.val t) = _
  rw [← hK, ← hs]
  by_cases h : (s.2.1 = fun _ => sc) ∧ s.2.2 = scalar
  · have ⟨hr,hp⟩ := hS.mp h
    have hq' := hq s.1
    change MovingShiftedRow.positionedChart c a.val
      (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
      (appendBlocks t a.val.hardCount (size a.val) q)
      (appendBlocks t a.val.hardCount (size a.val) (s.1, (fun _ => sc), scalar)) =
        markerProduct c a.val q * f s.1 (observe c a.val q) at hq'
    rcases s with ⟨st,sh,sf⟩
    obtain ⟨rfl,rfl⟩ := h
    rw [hq', primaryLast_marker hK, primaryLast_observe hK, ite_eq_left hp]
    have hσ : (fun j : Fin t => (σ ∘ Fin.castAdd 3) (residualIndex a.val t (.inl j))) = st := ht.symm
    simp only [g, ite_eq_left hr, hσ]
    rfl
  · have hz : orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val))
        (appendBlocks t a.val.hardCount (size a.val) q)
        (appendBlocks t a.val.hardCount (size a.val) s) = 0 := by
      rw [orderedCoefficient, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      split
      · rename_i hh
        by_contra hn
        exact h ⟨hh, hF s.1 s.2.2 hn⟩
      · rfl
    simp only [MovingShiftedRow.positionedChart, hz, zero_div, ite_self]
    by_cases hp : ∀ j : Fin 3, σ (Fin.natAdd (residualCount a.val t) j) = sc
    · have hr : ¬ residualScalar a.val (σ ∘ Fin.castAdd 3) := fun hr => h (hS.mpr ⟨hr,hp⟩)
      simp [hp, g, hr]
    · simp [hp]

/-- The permutation on the cast shell used by the frozen shifted-row theorem. -/
def primaryLastPerm (a : Cell) (t : ℕ) : Equiv.Perm (Fin (residualCount a t + 3)) :=
  (finCongr (chartSize a t)).symm.trans (primaryLast a t)

private theorem sector_cast_apply {n l : ℕ} (h : n = l) (u : Sector n) (e : Fin n ≃ Fin l)
    (k : Shell l) (σ : Spins l) :
    (h ▸ u : Sector l) (k ∘ ((finCongr h).symm.trans e)) (σ ∘ ((finCongr h).symm.trans e)) =
      u (k ∘ e) (σ ∘ e) := by
  subst l
  rfl

theorem primaryLast_cast (a : Cell) (t : ℕ) (u : Sector (t + (a.hardCount + size a)))
    (k : Shell (residualCount a t + 3)) (σ : Spins (residualCount a t + 3)) :
    (chartSize a t ▸ u : Sector (residualCount a t + 3))
      (k ∘ primaryLastPerm a t) (σ ∘ primaryLastPerm a t) =
      u (k ∘ primaryLast a t) (σ ∘ primaryLast a t) :=
  sector_cast_apply (chartSize a t) u (primaryLast a t) k σ

/-- With the frozen row and price support, the reindexed positioned chart
is the exact ordered term used in the shifted row construction. -/
theorem primaryLast_orderedTerm
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (t : ℕ) {U : Set ℝ}
    (hfill : ∀ᵐ k ∂chartMeasure a.val t, ∀ σ : Spins t, ∀ ρ : Spins (size a.val),
      MovingFieldBridge.raw x F a hN hmargin v t (size a.val) k σ ρ ≠ 0 →
        ρ = vacancyScalarSpin (size a.val))
    (hrow : ∀ᵐ k : Shell (residualCount a.val t + 3) ∂volume, ∀ σ,
      MovingShiftedRow.positionedChart c a.val
        (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val)))
        (k ∘ primaryLast a.val t) (σ ∘ primaryLast a.val t) ≠ 0 →
      let y := k ∘ Fin.natAdd (residualCount a.val t)
      let z := k ∘ Fin.castAdd 3
      Body.row p c a.val.scale true true (Body.momentum c y) z (σ ∘ Fin.castAdd 3) ∧
        Body.price p c a.val.scale true z ∈ U) :
    ∃ g : Space3 → Sector (residualCount a.val t),
      (fun k σ => (chartSize a.val t ▸ MovingShiftedRow.positionedChart c a.val
        (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v t (size a.val))) :
            Sector (residualCount a.val t + 3))
        (k ∘ primaryLastPerm a.val t) (σ ∘ primaryLastPerm a.val t)) =ᵐ[volume]
      MovingShiftedRow.orderedTerm p c a.val.scale true true U g := by
  obtain ⟨g, hg⟩ := primaryLast_chart_factor x F a hN hmargin v t hfill
  refine ⟨g, ?_⟩
  have h := MovingShiftedRow.orderedTerm_of_factor hg hrow
  filter_upwards [h] with k hk
  funext σ
  exact (primaryLast_cast a.val t _ k σ).trans (congrFun hk σ)

end QG.Scalar.Binding.MovingAttachedMarker

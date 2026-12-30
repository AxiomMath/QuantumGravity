import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldGenerators
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMeasurableField
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedCoefficients

/-! The selected graph read and its pullback to the physical ordered shell. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open QG.Canonical.ReserveFibre
open scoped ENNReal

set_option maxHeartbeats 1600000

namespace QG.Scalar.Binding.MovingFieldBridge

open MovingFieldGenerators MovingFillingFamilies HardFibreProduct
open MovingBlockSymmetrization (OccupationCoefficients occupationMass)
open MovingOrderedCoefficients (extract extract_ae_of extract_memLp extract_mass_hasSum)

variable {c : Constants}

abbrev shellMeasure (a : Cell) : Measure (Ordered a) :=
  occupationMeasure.prod ((volume : Measure (Shell a.hardCount)).prod occupationMeasure)

theorem ae_shell_iff {a : Cell} {P : Ordered a → Prop} :
    (∀ᵐ e ∂shellMeasure a, P e) ↔
      ∀ n l (t : Spins n) (f : Spins l),
        ∀ᵐ q : Shell n × Shell a.hardCount × Shell l
          ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.hardCount)).prod volume)),
          P (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩) := by
  rcases a with ⟨j,s,o,k⟩
  cases o
  · constructor
    · intro h n l t f
      exact MovingOrderedCoefficients.ae_ascending_iff.mp h ⟨n,t⟩ ⟨l,f⟩
    · intro h
      exact MovingOrderedCoefficients.ae_ascending_iff.mpr fun ⟨n,t⟩ ⟨l,f⟩ => h n l t f
  · constructor
    · intro h n l t f
      exact MovingOrderedCoefficients.ae_ascending_iff.mp h ⟨n,t⟩ ⟨l,f⟩
    · intro h
      exact MovingOrderedCoefficients.ae_ascending_iff.mpr fun ⟨n,t⟩ ⟨l,f⟩ => h n l t f

def physical (c : Constants) (a : Cell) (e : Ordered a) : Base × Ordered a :=
  ((Body.energy c e.2.1, Body.momentum c e.2.1 + remainderMomentum c e.2.2), e)

theorem physical_measurableEmbedding (a : Cell) : MeasurableEmbedding (physical c a) := by
  let total (e : Ordered a) := (Body.energy c e.2.1, Body.momentum c e.2.1 + remainderMomentum c e.2.2)
  have htotal : Measurable total :=
    ((vacancyTotals_measurable c _).fst.comp measurable_snd.fst).prodMk
      (((vacancyTotals_measurable c _).snd.comp measurable_snd.fst).add
        ((measurable_remainderMomentum c).comp measurable_snd.snd))
  have hr : Set.range (physical c a) = {ze | ze.1 = total ze.2} := by
    ext ⟨z,e⟩
    constructor
    · rintro ⟨e', he⟩
      cases he
      rfl
    · intro h
      exact ⟨e, Prod.ext h.symm rfl⟩
  exact MeasurableEmbedding.of_measurable_inverse (htotal.prodMk measurable_id)
    (hr ▸ measurableSet_eq_fun measurable_fst (htotal.comp measurable_snd)) measurable_snd (fun _ => rfl)

/-- Joint and physical representatives of the same continuous linear read. -/
structure Bridge (a : Cell) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : ∀ z : Base, E →L[ℂ]
      Lp ℂ 2 (occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2))) where
  graphMeasure : Measure (Base × Ordered a)
  physicalLaw : MeasurePreserving (physical c a) (shellMeasure a) graphMeasure
  read : Lp E 2 (volume : Measure Base) →L[ℂ] Lp ℂ 2 graphMeasure
  slices : ∀ u : Lp E 2 (volume : Measure Base), ∀ᵐ z : Base ∂volume,
    (fun e => read u (z,e)) =ᵐ[occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2)] K z (u z)
  ae_fibres : ∀ {P : Base × Ordered a → Prop}, (∀ᵐ ze ∂graphMeasure, P ze) →
    ∀ᵐ z : Base ∂volume, ∀ᵐ e ∂occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2), P (z,e)
  ae_graph : ∀ {P : Base × Ordered a → Prop}, MeasurableSet {ze | P ze} →
    (∀ᵐ z : Base ∂volume, ∀ᵐ e ∂occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a).recoiling z.1 z.2), P (z,e)) →
    ∀ᵐ ze ∂graphMeasure, P ze
  norm_eq : ∀ u : Lp E 2 (volume : Measure Base),
    (∀ᵐ z : Base ∂volume, ‖K z (u z)‖ = ‖u z‖) → ‖read u‖ = ‖u‖

variable (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

/-- Use the exact physical graph measure for either hard occupation. -/
def bridge : Bridge a.val (localRead (first := first) x F a hN hmargin) := by
  rcases a with ⟨⟨j,s,t,k⟩, ha⟩
  cases t
  · let H := MovingHardGeometry.densityPatch c (n := 8) (Or.inr rfl)
    refine ⟨fieldMeasure H, physicalGraph_measurePreserving H, ?_, ?_,
      MovingMeasurableField.ae_fibre_of_ae_field H, MovingMeasurableField.ae_field_of_ae_fibre H, ?_⟩
    · exact MovingMeasurableField.read H _ (localRead_bound (first := first) x F _ hN hmargin)
        (pairGenerators (first := first) x _ hN) (dense_pairGenerators (first := first) x _ hN)
        (pairRead x F _ hN) (measurable_pairRead x F _ hN)
        (fun v => ae_of_all _ fun z => pairRead_ae x F _ hN hmargin v z)
    · intro u
      exact MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u
    · exact fun u hu => MovingMeasurableField.norm_eq_of_reads H _
        (MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u) hu
  · let H := MovingHardGeometry.densityPatch c (n := 7) (Or.inl rfl)
    refine ⟨fieldMeasure H, physicalGraph_measurePreserving H, ?_, ?_,
      MovingMeasurableField.ae_fibre_of_ae_field H, MovingMeasurableField.ae_field_of_ae_fibre H, ?_⟩
    · exact MovingMeasurableField.read H _ (localRead_bound (first := first) x F _ hN hmargin)
        (pairGenerators (first := first) x _ hN) (dense_pairGenerators (first := first) x _ hN)
        (pairRead x F _ hN) (measurable_pairRead x F _ hN)
        (fun v => ae_of_all _ fun z => pairRead_ae x F _ hN hmargin v z)
    · intro u
      exact MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u
    · exact fun u hu => MovingMeasurableField.norm_eq_of_reads H _
        (MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u) hu

/-- The coefficient class on the original ordered momenta and spin labels. -/
def coefficient : MovingCellCoefficients.State a.val c first (N (rowCell a)) →ₗ[ℂ]
    Lp ℂ 2 (shellMeasure a.val) :=
  let B := bridge (first := first) x F a hN hmargin
  (Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw).toLinearMap.comp
    (B.read.toLinearMap.comp (MovingCellSections.curry x))

theorem coefficient_norm (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    ‖coefficient x F a hN hmargin v‖ = ‖v‖ := by
  let B := bridge (first := first) x F a hN hmargin
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw (B.read (MovingCellSections.curry x v))‖ = _
  rw [LinearIsometry.norm_map]
  refine (B.norm_eq (MovingCellSections.curry x v) ?_).trans (MovingSectionSupport.curry_norm x v)
  filter_upwards [MovingSectionSupport.curry_zero_off_fibreDomain x v] with z hz
  by_cases h : a.val.fibreDomain first z.1 z.2
  · exact localRead_norm x F a hN hmargin z h _
  · let u : (product (first := first) x a hN).internal.E := MovingCellSections.curry x v z
    have hu : u = 0 := hz h
    change ‖localRead (first := first) x F a hN hmargin z u‖ = ‖u‖
    simp only [hu, map_zero, norm_zero]

theorem coefficient_ae (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    coefficient x F a hN hmargin v =ᵐ[shellMeasure a.val] fun e =>
      (bridge (first := first) x F a hN hmargin).read (MovingCellSections.curry x v) (physical c a.val e) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- Linear representatives on each ordered occupation, including the
zero-travelling and zero-filling branches of the physical measure. -/
def raw : MovingCellCoefficients.State a.val c first (N (rowCell a)) →ₗ[ℂ]
    OccupationCoefficients a.val.hardCount := by
  rcases a with ⟨⟨j,s,t,k⟩, ha⟩
  cases t
  · exact extract (coefficient (first := first) x F _ hN hmargin)
  · exact extract (coefficient (first := first) x F _ hN hmargin)

theorem raw_memLp (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    MemLp (fun q : Shell n × Shell a.val.hardCount × Shell l => raw x F a hN hmargin v n l q t f)
      2 ((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)) := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o
  · exact extract_memLp (coefficient x F _ hN hmargin) v t f
  · exact extract_memLp (coefficient x F _ hN hmargin) v t f

theorem raw_mass_hasSum (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    HasSum (occupationMass (raw x F a hN hmargin v)) (‖v‖ ^ 2) := by
  rw [← coefficient_norm x F a hN hmargin v]
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o
  · exact extract_mass_hasSum (coefficient x F _ hN hmargin) v
  · exact extract_mass_hasSum (coefficient x F _ hN hmargin) v

theorem raw_ae (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    (fun q : Shell n × Shell a.val.hardCount × Shell l => raw x F a hN hmargin v n l q t f)
      =ᵐ[(volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)]
    fun q => (bridge (first := first) x F a hN hmargin).read (MovingCellSections.curry x v)
      (physical c a.val (⟨n, q.1, t⟩, q.2.1, ⟨l, q.2.2, f⟩)) := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o
  · exact extract_ae_of (coefficient x F _ hN hmargin) v (coefficient_ae x F _ hN hmargin v) t f
  · exact extract_ae_of (coefficient x F _ hN hmargin) v (coefficient_ae x F _ hN hmargin v) t f

end QG.Scalar.Binding.MovingFieldBridge

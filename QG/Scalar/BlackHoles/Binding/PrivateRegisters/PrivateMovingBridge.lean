import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingCell

/-! Joint graph and ordered coefficients for the marked Bose code.
The physical pullback acts on unrestricted input sections as well. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open QG.Canonical.ReserveFibre
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingBridge

open HardFibreProduct
open MovingBlockSymmetrization (OccupationCoefficients occupationMass)
open MovingFillingFamilies (ActiveCell RowCell rowCell mate)
open MovingFieldGenerators (Ordered Base)
open MovingFieldBridge (Bridge shellMeasure physical ae_shell_iff)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingCell

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

/-- Use the exact physical graph measure for either hard occupation. -/
def bridge : Bridge a.val (localRead S hm a) := by
  rcases a with ⟨⟨j,s,t,k⟩, ha⟩
  cases t
  · let H := MovingHardGeometry.densityPatch c (n := 8) (Or.inr rfl)
    refine ⟨fieldMeasure H, physicalGraph_measurePreserving H, ?_, ?_,
      MovingMeasurableField.ae_fibre_of_ae_field H, MovingMeasurableField.ae_field_of_ae_fibre H, ?_⟩
    · exact MovingMeasurableField.read H _ (localRead_bound S hm _)
        (pairGenerators S _) (dense_pairGenerators S _)
        (pairRead S hm _) (measurable_pairRead S hm _)
        (fun v => ae_of_all _ fun z => pairRead_ae S hm _ v z)
    · intro u
      exact MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u
    · exact fun u hu => MovingMeasurableField.norm_eq_of_reads H _
        (MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u) hu
  · let H := MovingHardGeometry.densityPatch c (n := 7) (Or.inl rfl)
    refine ⟨fieldMeasure H, physicalGraph_measurePreserving H, ?_, ?_,
      MovingMeasurableField.ae_fibre_of_ae_field H, MovingMeasurableField.ae_field_of_ae_fibre H, ?_⟩
    · exact MovingMeasurableField.read H _ (localRead_bound S hm _)
        (pairGenerators S _) (dense_pairGenerators S _)
        (pairRead S hm _) (measurable_pairRead S hm _)
        (fun v => ae_of_all _ fun z => pairRead_ae S hm _ v z)
    · intro u
      exact MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u
    · exact fun u hu => MovingMeasurableField.norm_eq_of_reads H _
        (MovingMeasurableField.read_reads H _ _ _ _ _ _ _ u) hu

/-- The coefficient class on the original ordered momenta and spin labels. -/
def coefficient : MovingCellCoefficients.State a.val c S.first (digits S m) →ₗ[ℂ]
    Lp ℂ 2 (shellMeasure a.val) :=
  let B := bridge S hm a
  (Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw).toLinearMap.comp
    (B.read.toLinearMap.comp (MovingCellSections.curry x))

theorem coefficient_norm (v : MovingCellCoefficients.State a.val c S.first (digits S m)) :
    ‖coefficient S hm a v‖ = ‖v‖ := by
  let B := bridge S hm a
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw (B.read (MovingCellSections.curry x v))‖ = _
  rw [LinearIsometry.norm_map]
  refine (B.norm_eq (MovingCellSections.curry x v) ?_).trans (MovingSectionSupport.curry_norm x v)
  filter_upwards [MovingSectionSupport.curry_zero_off_fibreDomain x v] with z hz
  by_cases h : a.val.fibreDomain S.first z.1 z.2
  · exact localRead_norm S hm a z h _
  · let u : (product S a).internal.E := MovingCellSections.curry x v z
    have hu : u = 0 := hz h
    change ‖localRead S hm a z u‖ = ‖u‖
    simp only [hu, map_zero, norm_zero]

theorem coefficient_ae (v : MovingCellCoefficients.State a.val c S.first (digits S m)) :
    coefficient S hm a v =ᵐ[shellMeasure a.val] fun e =>
      (bridge S hm a).read (MovingCellSections.curry x v) (physical c a.val e) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- Use the existing sector extractor at the two physical hard counts. -/
def components : ∀ a : Cell, Lp ℂ 2 (shellMeasure a) →ₗ[ℂ] OccupationCoefficients a.hardCount
  | ⟨_,_,false,_⟩ => MovingOrderedCoefficients.coefficients 8
  | ⟨_,_,true,_⟩ => MovingOrderedCoefficients.coefficients 7

private theorem components_memLp (z : Cell) (u : Lp ℂ 2 (shellMeasure z))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    MemLp (fun q : Shell n × Shell z.hardCount × Shell l => components z u n l q t f)
      2 ((volume : Measure (Shell n)).prod ((volume : Measure (Shell z.hardCount)).prod volume)) := by
  rcases z with ⟨j,s,o,k⟩
  cases o
  · exact MovingOrderedCoefficients.coefficients_memLp (n := 8) u t f
  · exact MovingOrderedCoefficients.coefficients_memLp (n := 7) u t f

private theorem components_mass (z : Cell) (u : Lp ℂ 2 (shellMeasure z)) :
    HasSum (occupationMass (components z u)) (‖u‖ ^ 2) := by
  rcases z with ⟨j,s,o,k⟩
  cases o
  · exact MovingOrderedCoefficients.coefficients_mass_hasSum (n := 8) u
  · exact MovingOrderedCoefficients.coefficients_mass_hasSum (n := 7) u

private theorem components_ae (z : Cell) (u : Lp ℂ 2 (shellMeasure z))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    (fun q : Shell n × Shell z.hardCount × Shell l => components z u n l q t f)
      =ᵐ[(volume : Measure (Shell n)).prod ((volume : Measure (Shell z.hardCount)).prod volume)]
        fun q => u (⟨n,q.1,t⟩, q.2.1, ⟨l,q.2.2,f⟩) := by
  rcases z with ⟨j,s,o,k⟩
  cases o
  · exact MovingOrderedCoefficients.coefficients_ae (n := 8) u t f
  · exact MovingOrderedCoefficients.coefficients_ae (n := 7) u t f

/-- Linear representatives on each ordered occupation, including the
zero-travelling and zero-filling branches of the physical measure. -/
def raw : MovingCellCoefficients.State a.val c S.first (digits S m) →ₗ[ℂ]
    OccupationCoefficients a.val.hardCount :=
  (components a.val).comp (coefficient S hm a)

theorem raw_memLp (v : MovingCellCoefficients.State a.val c S.first (digits S m))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    MemLp (fun q : Shell n × Shell a.val.hardCount × Shell l => raw S hm a v n l q t f)
      2 ((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)) :=
  components_memLp a.val (coefficient S hm a v) t f

theorem raw_mass_hasSum (v : MovingCellCoefficients.State a.val c S.first (digits S m)) :
    HasSum (occupationMass (raw S hm a v)) (‖v‖ ^ 2) := by
  rw [← coefficient_norm S hm a v]
  exact components_mass a.val (coefficient S hm a v)

theorem raw_ae (v : MovingCellCoefficients.State a.val c S.first (digits S m))
    {n l : ℕ} (t : Spins n) (f : Spins l) :
    (fun q : Shell n × Shell a.val.hardCount × Shell l => raw S hm a v n l q t f)
      =ᵐ[(volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)]
    fun q => (bridge S hm a).read (MovingCellSections.curry x v)
      (physical c a.val (⟨n, q.1, t⟩, q.2.1, ⟨l, q.2.2, f⟩)) := by
  exact (components_ae a.val (coefficient S hm a v) t f).trans
    (ae_shell_iff.mp (coefficient_ae S hm a v) n l t f)

/-- Continuous graph read pulled back along the actual total map. -/
def orderedRead : Lp (product S a).internal.E 2 (volume : Measure Base) →L[ℂ]
    Lp ℂ 2 (shellMeasure a.val) :=
  let B := bridge S hm a
  (Lp.compMeasurePreservingₗᵢ ℂ _ B.physicalLaw).toContinuousLinearMap.comp B.read

theorem orderedRead_ae (u : Lp (product S a).internal.E 2 (volume : Measure Base)) :
    orderedRead S hm a u =ᵐ[shellMeasure a.val] fun e => (bridge S hm a).read u (physical c a.val e) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- Evaluation on the dense family of base indicators with pure internal data. -/
theorem indicator_read (v : pairGenerators S a) {s : Set Base}
    (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
    orderedRead S hm a (indicatorConstLp 2 hs hν v.val) =ᵐ[shellMeasure a.val] fun e =>
      if (physical c a.val e).1 ∈ s then pairRead S hm a v (physical c a.val e) else 0 := by
  let B := bridge S hm a
  let I := indicatorConstLp 2 hs hν v.val
  let G (ze : Base × Ordered a.val) : ℂ :=
    if ze.1 ∈ s then pairRead S hm a v ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst)
    (measurable_pairRead S hm a v) measurable_const
  have hEq : (B.read I : Base × Ordered a.val → ℂ) =ᵐ[B.graphMeasure] G := by
    apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read I)).measurable hG)
    have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v.val) := indicatorConstLp_coeFn
    filter_upwards [B.slices I, hI] with z hz hi
    by_cases hz' : z ∈ s
    · rw [hi, Set.indicator_of_mem hz'] at hz
      exact hz.trans ((pairRead_ae S hm a v z).symm.mono
        (fun e he => by simpa only [G, ite_eq_left hz'] using he))
    · rw [hi, Set.indicator_of_notMem hz', map_zero] at hz
      exact hz.trans ((Lp.coeFn_zero ℂ 2 _).mono
        (fun e he => by simpa only [G, ite_eq_right hz', Pi.zero_apply] using he))
  exact (orderedRead_ae S hm a I).trans (B.physicalLaw.quasiMeasurePreserving.ae hEq)


end QG.Scalar.Binding.PrivateMovingBridge

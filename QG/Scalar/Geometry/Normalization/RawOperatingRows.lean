import QG.Scalar.Geometry.Normalization.PriorRecipe

/-! Concrete event rows on the ordinary cut displacement and the actual
installed energy resolution. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel Witness Construction

variable {c : Constants}

private theorem stock_ext {V : Type} [NormedAddCommGroup V] {ρ σ : Density V}
    (h : ρ.vec = σ.vec) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

private theorem rawVacuum_norm (b : ElementaryBoundary c) : ‖b.boundary.fock.o‖ = 1 := by
  change ‖b.continuum.D.S.vacuum‖ = 1
  exact Cutoffs.vacuumNorm b.continuum.D

/-- The cut Weyl applied to the actual raw vacuum. A zero label gives the
true blank, while other labels specify the independent displaced stocks. -/
def rawCutStock (b : ElementaryBoundary c) (z : Label) : State b.H :=
  Density.pure (b.boundary.cut.W z b.boundary.fock.o)
    (((b.boundary.cut.W z).norm_map _).trans (rawVacuum_norm b))

theorem rawCutStock_blank (b : ElementaryBoundary c) :
    rawCutStock b 0 = Density.pure b.boundary.fock.o (rawVacuum_norm b) := by
  apply stock_ext
  funext i
  simp only [rawCutStock, Density.pure, b.laws.zero]

/-- The label and energy window for each stock are set at the actual
prefix. The free energy PVM is the original one at the spectral port. -/
def cutEnergyRow (b : ElementaryBoundary c) (z : List ℝ → Label)
    (event : List ℝ → Set ℝ) (hevent : ∀ r, MeasurableSet (event r))
    (target : List ℝ → ℝ) (tol : ℝ) (htol : 0 ≤ tol) : RawCalibrationRow b.H :=
  RawCalibrationRow.projection .field .spectral (fun r => rawCutStock b (z r))
    (fun _ => b.boundary.fock.energy) event hevent target tol htol

/-- After installation, the actual stock is precisely the physical
cut-displaced vacuum and the observation is the physical energy event. -/
theorem cutEnergyRow_physical {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (hc : CutPowerCore b) (a : Approximation c (h.onCut.continuum hc))
    (o : OperatingData b.H) (z : List ℝ → Label)
    (event : List ℝ → Set ℝ) (hevent : ∀ r, MeasurableSet (event r))
    (target : List ℝ → ℝ) (tol : ℝ) (htol : 0 ≤ tol) (r : List ℝ) :
    let x := h.realized hc a o
    let row := (cutEnergyRow b z event hevent target tol htol).installed m
    row.stock r = displacedVacuum x (z r) ∧ row.observe r = x.D.energy.P (event r) := by
  intro x row
  have hv : m.field (b.boundary.cut.W (z r) b.boundary.fock.o) = x.kick (z r) x.o := by
    rw [Realized.kick, x.Q.fields]
    change _ = m.field (b.boundary.cut.W (z r) (m.field.symm b.boundary.fock.o))
    rw [m.field.symm_apply_eq.mpr h.field.1.symm]
  refine ⟨?_, ?_⟩
  · apply stock_ext
    funext j
    change m.field (if j = 0 then b.boundary.cut.W (z r) b.boundary.fock.o else 0) =
      if j = 0 then x.kick (z r) x.o else 0
    by_cases hj : j = 0 <;> simp [hj, hv] <;> rfl
  · apply ContinuousLinearMap.ext
    intro v
    change m.spectral.symm (b.boundary.fock.energy.P (event r) (m.spectral v)) =
      Recognition.carry m.spectral.symm (b.boundary.fock.energy.P (event r)) v
    rw [Recognition.carryApply, LinearIsometryEquiv.symm_symm]

/-- State-law form of the exact calibrated reading for either realized fit. -/
theorem cutEnergyRow_value {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (hc : CutPowerCore b) (a : Approximation c (h.onCut.continuum hc))
    (o : OperatingData b.H) (z : List ℝ → Label)
    (event : List ℝ → Set ℝ) (hevent : ∀ r, MeasurableSet (event r))
    (target : List ℝ → ℝ) (tol : ℝ) (htol : 0 ≤ tol) (r : List ℝ) :
    let x := h.realized hc a o
    let row := (cutEnergyRow b z event hevent target tol htol).installed m
    QG.Scalar.Integration.CalibrationRow.value row r =
      (stateLaw (displacedVacuum x (z r)) x.D.energy).real (event r) := by
  obtain ⟨hs, ho⟩ := cutEnergyRow_physical h hc a o z event hevent target tol htol r
  intro x row
  change ((row.stock r).read (row.observe r)).re = _
  rw [show row.stock r = _ from hs, show row.observe r = _ from ho]
  exact (congrArg Complex.re (readProjection (displacedVacuum x (z r)) x.D.energy
    (hevent r))).trans (Complex.ofReal_re _)

private theorem stateLaw_pure {H : Hilbert} {X : Type} [MeasurableSpace X]
    (A : ScalarModel.Spectral H X) (u : H.E) (hu : ‖u‖ = 1) :
    stateLaw (Density.pure u hu) A = A.law u := by
  let := A.finite u
  apply Recognition.finiteMeasureExt
  intro D hD
  apply Complex.ofReal_injective
  rw [← readProjection _ _ hD, pureRead, ← Recognition.boundedInd A hD,
    Recognition.boundedDiag A (Recognition.indBB hD), Recognition.indIntegral _ hD]

/-- Check the unloaded vacuum at the energy origin with zero tolerance.
This is a physical row, independently available in either fit. -/
def blankEnergyRow (b : ElementaryBoundary c) : RawCalibrationRow b.H :=
  cutEnergyRow b (fun _ => 0) (fun _ => {0}) (fun _ => measurableSet_singleton 0)
    (fun _ => 1) 0 le_rfl

theorem blankEnergyRow_value {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (r : List ℝ) :
    QG.Scalar.Integration.CalibrationRow.value ((blankEnergyRow b).installed m) r = 1 := by
  let U := m.field.trans m.spectral
  have hU : U b.boundary.fock.o = b.boundary.fock.o := by
    change m.spectral (m.field b.boundary.fock.o) = b.boundary.fock.o
    rw [h.field.1, h.spectral.1]
  have hstock : inFrame U (rawCutStock b 0) = Density.pure b.boundary.fock.o (rawVacuum_norm b) := by
    rw [rawCutStock_blank]
    apply stock_ext
    funext j
    change U (if j = 0 then b.boundary.fock.o else 0) = if j = 0 then b.boundary.fock.o else 0
    by_cases hj : j = 0 <;> simp [hj, hU]
  have hlaw : b.boundary.fock.energy.law b.boundary.fock.o = Measure.dirac 0 :=
    Recognition.stationaryLaw b.continuum.D.S b.continuum.D.energy b.continuum.D.wait
  have hvalue := RawCalibrationRow.installed_projection_value m .field .spectral
    (fun _ => rawCutStock b 0) (fun _ => b.boundary.fock.energy) (fun _ => {0})
    (fun _ => measurableSet_singleton 0) (fun _ => 1) 0 le_rfl r
  change QG.Scalar.Integration.CalibrationRow.value ((blankEnergyRow b).installed m) r =
    (stateLaw (inFrame U (rawCutStock b 0)) b.boundary.fock.energy).real {0} at hvalue
  rw [hvalue, hstock, stateLaw_pure, hlaw]
  exact Measure.dirac_real_apply_of_mem (Set.mem_singleton 0)

theorem blankEnergyRow_accepts {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (r : List ℝ) :
    QG.Scalar.Integration.orderedTests [(blankEnergyRow b).installed m] r := by
  change |QG.Scalar.Integration.CalibrationRow.value ((blankEnergyRow b).installed m) r - 1| ≤ 0 ∧ True
  rw [blankEnergyRow_value h r, sub_self, abs_zero]
  exact ⟨le_rfl, trivial⟩

/-- The verified blank attaches to an arbitrary later calibration list.
The later stock choices see the measured blank value in the prefix. -/
theorem blankEnergyRow_cons {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (rows : List (CalibrationRow b.H)) (r : List ℝ) :
    let row := (blankEnergyRow b).installed m
    QG.Scalar.Integration.orderedReadings (row :: rows) r = 1 :: QG.Scalar.Integration.orderedReadings rows (r ++ [1]) ∧
      (QG.Scalar.Integration.orderedTests (row :: rows) r ↔ QG.Scalar.Integration.orderedTests rows (r ++ [1])) := by
  intro row
  have hv : QG.Scalar.Integration.CalibrationRow.value row r = 1 := blankEnergyRow_value h r
  refine ⟨?_, ?_⟩
  · simp only [QG.Scalar.Integration.orderedReadings, hv]
  · change (|QG.Scalar.Integration.CalibrationRow.value row r - 1| ≤ 0 ∧ QG.Scalar.Integration.orderedTests rows
      (r ++ [QG.Scalar.Integration.CalibrationRow.value row r])) ↔ _
    simp only [hv, sub_self, abs_zero, le_refl, true_and]

end QG.Scalar.Geometry

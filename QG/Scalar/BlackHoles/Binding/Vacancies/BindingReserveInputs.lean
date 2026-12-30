import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalChains
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveMomentum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveRotation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSign

/-! The moving reserve, the fixed table, and the first-copy threshold on one
choice of the marker scale floor. -/

noncomputable section
set_option maxHeartbeats 900000

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open QG.Canonical.MovingProduct (Product)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.BindingReserveInputs

open MovingReserveInstall
open GlobalTableSpectrum (floor)

variable {c : Constants} (x : Realized c) {b : Radius} (p : Body.Calibration b)

/-- Input data selected before any of the factors. -/
structure Data (j : ℕ) (C τ : ℝ) where
  supply : MovingRowSet.Supply p (floor j) C τ
  charts : MovingRowSet.Charts x supply
  enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j
  rowVacancyApart : ∀ m ≥ floor j, ∀ copy U {v : x.H.E},
    v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
    V.reads w → ⟪v, w⟫_ℂ = 0

theorem eventually_data {C τ : ℝ} (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, Nonempty (Data x p j C τ) := by
  obtain ⟨jR, hR⟩ := eventually_fixedInputs x p hC hτ
  obtain ⟨jH, _, hH, _⟩ := BindingCopySupport.exists_uniform_orthogonality_floor p x
  refine ⟨max jR jH, ?_⟩
  intro j hj
  obtain ⟨S, F, E⟩ := hR j ((le_max_left jR jH).trans hj)
  have hfloor := ((le_max_right jR jH).trans hj).trans (le_max_right 1024 j)
  exact ⟨⟨S, F, E, fun m hm => hH m (hfloor.trans hm)⟩⟩

/-- Only the common energy enclosure and the row-by-row separation
enter the aggregate identity, independently of the moving digits. -/
theorem aggregate_vacancy {j : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    (apart : ∀ m ≥ floor j, ∀ copy U {v : x.H.E},
      v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v,w⟫_ℂ = 0)
    (copy : Bool) {I : Set ℝ} (V : Vacancy x I)
    {w : x.H.E} (hw : V.reads w) : RowProjections.aggregate x p (floor j) copy w = 0 := by
  refine (RowProjections.rowSum x p (floor j)
    (GlobalTableSpectrum.pairwiseRows p x enclosure) copy w).unique ?_
  refine (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0).congr_fun ?_
  intro m
  change RowProjections.row x p (floor j) m copy w = 0
  by_cases hm : floor j ≤ m
  · apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
      (RowProjections.rowProjection x p (floor j) m copy).1.adjoint_eq]
    apply apart m hm copy Set.univ _ V hw
    rw [← RowProjections.rowRange x p (floor j) m hm copy]
    exact ⟨u, rfl⟩
  · rw [RowProjections.rowBeforeStart x p (floor j) m (lt_of_not_ge hm), zero_apply]

namespace Data

variable {x p} {j : ℕ} {C τ : ℝ} (D : Data x p j C τ)

abbrev fixed : FixedCompression.Inputs p x j :=
  fixedInputs x D.supply D.charts D.enclosure

theorem headApart : BindingFirstCopies.HeadVacancyOrthogonal D.fixed := by
  intro m hm v hv I V w hw
  obtain ⟨u, rfl⟩ := hv
  let R := RowProjections.row x p (floor j) m
  have hrow (copy : Bool) (s : x.H.E) : ⟪R copy s, w⟫_ℂ = 0 := by
    apply D.rowVacancyApart m hm copy Set.univ _ V hw
    rw [← RowProjections.rowRange x p (floor j) m hm copy]
    exact ⟨s, rfl⟩
  change ⟪R false u + (R true u - R true (D.fixed.moving u)), w⟫_ℂ = 0
  simp only [inner_add_left, inner_sub_left, hrow, sub_zero, add_zero]

include D in
/-- Every physical scalar vacancy is killed by each ambient row aggregate. -/
theorem aggregate_vacancy_zero (copy : Bool) {I : Set ℝ} (V : Vacancy x I)
    {w : x.H.E} (hw : V.reads w) : RowProjections.aggregate x p (floor j) copy w = 0 :=
  aggregate_vacancy x p D.enclosure D.rowVacancyApart copy V hw

theorem momentum : MomentumMap D.fixed.moving :=
  MovingReserveMomentum.momentum x D.supply

theorem mate : Function.Commute D.fixed.moving x.θ.boundary.symmetry.mate :=
  mate_projection x D.supply

theorem sign : Commute D.fixed.moving (unitaryOp x.θ.boundary.symmetry.sign) :=
  MovingReserveSign.fixed_sign x D.supply D.charts D.enclosure

theorem rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute D.fixed.moving (unitaryOp (x.F.boost A)) :=
  MovingReserveRotation.commutes x D.supply A hA

/-- The symmetries of the concrete reserve at the already selected floor. -/
theorem symmetries
    (rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
      Commute D.fixed.moving (unitaryOp (x.F.boost A))) :
    BindingPhysicalSource.MovingSymmetries D.fixed where
  momentum := D.momentum
  sign := D.sign
  mate := D.mate
  rotation := rotation

theorem physicalSymmetries : BindingPhysicalSource.MovingSymmetries D.fixed :=
  D.symmetries D.rotation

/-- The binding factor constructed from the physical reserve and both chains. -/
abbrev binding (symm : BindingPhysicalSource.MovingSymmetries D.fixed) : Unitary x.H x.H :=
  BindingPhysicalChains.unitary D.fixed symm D.headApart

theorem equivariant : x.θ.boundary.symmetry.equivariant (D.binding D.physicalSymmetries) :=
  BindingPhysicalChains.equivariant D.fixed D.physicalSymmetries D.headApart

theorem preserves_bin {f : Factors x} (symm : BindingPhysicalSource.MovingSymmetries D.fixed)
    (hBind : f.binding = D.binding symm)
    (i : ℕ) (k : Fin (BindingMesh.count i)) (v : x.H.E) (hv : D.fixed.fixed v = v)
    (hcut : (FixedCompression.spectrum D.fixed).P (BindingMesh.bin i k) v = v) :
    (normalizedOrdinaryKinetic x).P (BindingMesh.bin i k) (f.binding v) = f.binding v :=
  BindingInstallation.preserves_bin (BindingPhysicalChains.inputs D.fixed symm D.headApart) hBind
    (BindingPhysicalChains.exactBinSupport D.fixed symm D.headApart) i k v hv hcut

theorem rapid_of_ordinary {f : Factors x}
    (symm : BindingPhysicalSource.MovingSymmetries D.fixed) (hBind : f.binding = D.binding symm)
    (hInstalled : x.J = f.finalMap) (hMap : x.energyMap = f.particle.symm.trans f.radial)
    (hUnmoved : ∀ v, f.occupied (D.fixed.fixed v) = D.fixed.fixed v ∧
      f.finalMap (D.fixed.fixed v) = f.stopped (D.fixed.fixed v))
    (hOrdinary : BindingTrueGraph.OrdinaryDefect x D.fixed.fixed (FixedCompression.spectrum D.fixed)
      (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.radial)) :
    RapidFixedPriceGraph x D.fixed.fixed (FixedCompression.spectrum D.fixed) :=
  BindingInstallation.rapid (BindingPhysicalChains.inputs D.fixed symm D.headApart) hBind
    hInstalled hUnmoved (BindingPhysicalChains.exactBinSupport D.fixed symm D.headApart)
    ((BindingTrueGraph.rapid_factors_iff x f hMap _ _ _).mpr hOrdinary)

/-- The selected physical chains and their canonical moving product use
one assignment, with the graph comparison at the actual final map. -/
def installed {f : Factors x}
    (symm : BindingPhysicalSource.MovingSymmetries D.fixed)
    (hBind : f.binding = BindingPhysicalChains.unitary D.fixed symm D.headApart)
    (hUnmoved : ∀ v, f.occupied (D.fixed.fixed v) = D.fixed.fixed v ∧
      f.finalMap (D.fixed.fixed v) = f.stopped (D.fixed.fixed v))
    (hGraph : RapidFixedPriceGraph x D.fixed.fixed (FixedCompression.spectrum D.fixed))
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048)) :
    let A := BindingPhysicalChains.inputs D.fixed symm D.headApart
    let K := BindingChainAssembly.completion A hBind hUnmoved hGraph
    let M := FixedCompression.assignment D.fixed K
    Binding M × Product M :=
  ⟨BindingChainAssembly.assemble _ hBind hUnmoved hGraph,
    assignedProduct x D.supply D.charts D.enclosure _ hC hτ⟩

end Data

end QG.Scalar.Binding.BindingReserveInputs

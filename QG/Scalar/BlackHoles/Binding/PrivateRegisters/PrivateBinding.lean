import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSymmetry
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingFactor

/-! A preselected binding on the localized moving reserve. The
construction works for any additional stage floors and uses the
actual column spaces at every scale of the chosen schedule. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open QG.Canonical.BindingRanges
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PrivateBinding

open GlobalTableSpectrum (floor)
open PrivateSchedule (Schedule)
open PrivateMovingProduct (fixedInputs)
open private fixedRow_inner_eq_zero from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCopySupport

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b}
    {τ : ℝ} {j : ℕ}

/-- The same threshold works for the physical table, both shift
chains and every vacancy read on the original row ranges. -/
structure Table (S : Schedule x p τ) (j : ℕ) : Prop where
  start : S.first ≤ floor j
  energy : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j
  vacancy : ∀ m ≥ floor j, ∀ copy U {v : x.H.E},
    v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
      V.reads w → ⟪v,w⟫_ℂ = 0

theorem eventually_table (S : Schedule x p τ) : ∀ᶠ j : ℕ in atTop, Table S j := by
  obtain ⟨i,hE⟩ := exists_sectionEnergyEnclosure p x
  obtain ⟨l,_,hV,_⟩ := BindingCopySupport.exists_uniform_orthogonality_floor p x
  filter_upwards [eventually_ge_atTop S.first, eventually_ge_atTop i, eventually_ge_atTop l]
    with j hS hi hl
  exact ⟨hS.trans (le_max_right 1024 j), fun m hm => hE m (hi.trans hm),
    fun m hm => hV m (hl.trans ((le_max_right 1024 j).trans hm))⟩

variable {S : Schedule x p τ} (T : Table S j)

abbrev Table.schedule := PrivateMovingRows.restrict S T.start

abbrev Table.fixed := fixedInputs S T.start T.energy

theorem Table.headApart : BindingFirstCopies.HeadVacancyOrthogonal T.fixed := by
  rintro m hm _ ⟨u,rfl⟩ I V w hw
  exact fixedRow_inner_eq_zero T.fixed hm (fun copy _ hv => T.vacancy m hm copy _ hv V hw) u

theorem Table.symmetries : BindingPhysicalSource.MovingSymmetries T.fixed :=
  PrivateMovingSymmetry.symmetries S T.start T.energy

abbrev Table.chains : BindingChainAssembly.Inputs T.fixed :=
  BindingPhysicalChains.inputs T.fixed T.symmetries T.headApart

theorem Table.exact :
    BindingCompletionGraph.ExactBinSupport T.fixed T.chains.head :=
  BindingPhysicalChains.exactBinSupport T.fixed T.symmetries T.headApart

theorem Table.graph :
    GraphControl x.F.energy (BindingChainAssembly.unitary T.chains) ∧
    GraphControl x.F.energy (BindingChainAssembly.unitary T.chains).symm :=
  BindingReserveGraph.graph T.chains T.exact

variable {S₀ : Schedule (elementaryInputs c).witness radiusCalibration τ}
    (D : Table S₀ j)

/-- Choose the actual registered factor before the occupied and late
maps. The two graph directions use the original selected bin support. -/
def bind : FactorMap (elementaryBoundary c) where
  map := BindingChainAssembly.unitary D.chains
  symmetry := BindingPhysicalChains.equivariant D.fixed D.symmetries D.headApart
  forward := D.graph.1
  backward := D.graph.2

theorem low (v : completedHilbert.E) :
    let w := (elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v
    (bind D).map w = w ∧ (bind D).map.symm w = w :=
  BindingReserveGraph.fixes_lowNumber D.chains v

end QG.Scalar.Binding.PrivateBinding

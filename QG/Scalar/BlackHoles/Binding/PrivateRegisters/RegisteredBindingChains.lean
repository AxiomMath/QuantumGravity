import QG.Scalar.BlackHoles.Binding.Vacancies.RegisteredBindingRows

/-! Registration of the original binding chains and all exact bin
supports after selecting the other factors on the same carrier. -/

noncomputable section

namespace QG.Scalar.Binding.PhysicalBindingFactor

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open BindingReserveInputs (Data)

variable {c : Constants} {j : ℕ} {C τ : ℝ}
variable (D : Data (elementaryInputs c).witness radiusCalibration j C τ)
variable {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c))
  (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o
variable (G : FixedCompression.Inputs radiusCalibration (elementaryInputs c).witness j)
    (A : BindingChainAssembly.Inputs G)

private def selected : FixedCompression.Inputs radiusCalibration x₀ j where
  enclosure := G.enclosure
  moving := G.moving
  project := G.project
  below := G.below
  scaleCommutes := G.scaleCommutes

private theorem selected_eq (G' : FixedCompression.Inputs radiusCalibration x₀ j)
    (h : G'.moving = G.moving) : G' = selected F plan o G := by
  exact fixed_ext h
where
  fixed_ext {G G' : FixedCompression.Inputs radiusCalibration x₀ j}
      (h : G.moving = G'.moving) : G = G' := by
    cases G
    cases G'
    congr

private theorem same_spectrum :
    FixedCompression.spectrum (selected F plan o G) = FixedCompression.spectrum G := by
  rfl

private def selectedChains : BindingChainAssembly.Inputs (selected F plan o G) where
  head := A.head
  headNorm := A.headNorm
  first := A.first
  assigned := A.assigned
  firstIntertwining := by
    let H := A.firstIntertwining
    exact ⟨H.vacuum, H.momentum, H.sign, H.mate, H.rotation⟩
  assignedIntertwining := by
    let H := A.assignedIntertwining
    exact ⟨H.vacuum, H.momentum, H.sign, H.mate, H.rotation⟩
  firstHeadRange := A.firstHeadRange
  assignedHeadRange := by
    intro m i
    unfold BindingChainAssembly.stripProjection
    rw [same_spectrum]
    exact A.assignedHeadRange m i
  firstCopies := A.firstCopies
  assignedCopies := A.assignedCopies

private theorem selected_bins
    (bins : BindingCompletionGraph.ExactBinSupport G A.head) :
    BindingCompletionGraph.ExactBinSupport (selected F plan o G)
      (selectedChains F plan o G A).head := by
  intro a v
  have hv := v.property
  change v.val ∈ ((FixedCompression.spectrum (selected F plan o G)).P (BindingHeadBins.window a.2) *
    (selected F plan o G).fixedRow a.1).range at hv
  rw [same_spectrum] at hv
  exact bins a ⟨v.val, hv⟩

/-- Register the chosen chains on any physical moving reserve with
the same projection on the final realization. -/
theorem register_chains (bins : BindingCompletionGraph.ExactBinSupport G A.head)
    (G' : FixedCompression.Inputs radiusCalibration x₀ j) (h : G'.moving = G.moving) :
    ∃ T : BindingChainAssembly.Inputs G',
      BindingChainAssembly.unitary A = BindingChainAssembly.unitary T ∧
      BindingCompletionGraph.ExactBinSupport G' T.head := by
  rw [selected_eq F plan o G G' h]
  exact ⟨selectedChains F plan o G A, rfl, selected_bins F plan o G A bins⟩

set_option maxHeartbeats 800000 in
/-- Both shifts, their ambient head and the bin restrictions come from
the preselected factor, uniformly over the final registration. -/
theorem exists_registered_chains :
    ∃ T : BindingChainAssembly.Inputs (rows D F plan o).fixed,
      (bind D).map = BindingChainAssembly.unitary T ∧
      BindingCompletionGraph.ExactBinSupport (rows D F plan o).fixed T.head :=
  register_chains F plan o D.fixed
    (BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart)
    (BindingPhysicalChains.exactBinSupport D.fixed D.physicalSymmetries D.headApart)
    (rows D F plan o).fixed (same_moving D F plan o)

end QG.Scalar.Binding.PhysicalBindingFactor

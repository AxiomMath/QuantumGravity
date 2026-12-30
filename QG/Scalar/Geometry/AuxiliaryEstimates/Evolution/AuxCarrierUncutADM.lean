import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierNearFlatADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedPricedUncutEvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetime
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree

/-! The ADM coefficients on the same uncut spacetime and at the same phase. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem contDiffOn_admBlocks {n : ℕ∞ω} {g : Metric4} {J : Set Four}
    (hg : ∀ i j, ContDiffOn ℝ n (fun p => g p i j) J)
    (hh : ∀ p ∈ J, (spatialBlock (g p)).PosDef)
    (hN : ∀ p ∈ J, 0 < blockLapse (g p)) :
    (∀ i j, ContDiffOn ℝ n (fun p => (spatialBlock (g p))⁻¹ i j) J) ∧
    ContDiffOn ℝ n (fun p => blockLapse (g p)) J ∧
    (∀ i, ContDiffOn ℝ n (fun p => shiftOf (g p) i) J) := by
  have hInv (i j : Axis) : ContDiffOn ℝ n (fun p => (spatialBlock (g p))⁻¹ i j) J :=
    Fields.inv_contDiffOn_entries (h := fun p => spatialBlock (g p)) (fun a b => hg a.succ b.succ)
      (fun p hp => (hh p hp).det_pos.ne') i j
  have hV (i : Axis) : ContDiffOn ℝ n (fun p => shiftOf (g p) i) J := by
    change ContDiffOn ℝ n (fun p => ∑ j : Axis, (spatialBlock (g p))⁻¹ i j * g p 0 j.succ) J
    exact ContDiffOn.sum fun j _ => (hInv i j).mul (hg 0 j.succ)
  have hN₂ : ContDiffOn ℝ n (fun p => blockLapseSq (g p)) J := by
    unfold blockLapseSq dotProduct
    exact (ContDiffOn.sum fun i _ => (hg 0 i.succ).mul (hV i)).sub (hg 0 0)
  exact ⟨hInv, hN₂.sqrt fun p hp => (Real.sqrt_pos.mp (hN p hp)).ne', hV⟩

end QG.Scalar.Geometry.ADM

namespace QG.Scalar.Geometry.AuxiliaryPrice
open MeasureTheory QG.Scalar.Fields QG.Canonical.Energy

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  {U : CarrierUncutEvolution c P M Q ρ a v₀}

/-- Symmetry of the physical metric offsets follows from the same uncut
comparison state and the actual localized entrance. -/
theorem CarrierUncutEvolution.configuration_symmetric
    (ha : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) {t : ℝ}
    (ht : t ∈ Icc (-ρ) ρ) (θ : ℝ) (x : Space3) (i j : Index) :
    U.configurationField θ (.inl (i,j)) (t,x) =
      U.configurationField θ (.inl (j,i)) (t,x) := by
  unfold CarrierUncutEvolution.configurationField
  rw [U.configuration_readout ht, U.configuration_readout ht, ha i j,
    (U.symmetric t ht).1 i j]

theorem CarrierUncutEvolution.development_symmetric
    (ha : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) (θ : ℝ) {p : Four}
    (hp : p.1 ∈ Icc (-ρ) ρ) : ((U.development θ).1 p).IsSymm := by
  have hFlat : flat4.IsSymm := ADM.assemble_symm _ _ _ Matrix.isSymm_one
  apply Matrix.IsSymm.ext
  intro i j
  change flat4 j i + U.configurationField θ (.inl (j,i)) p =
    flat4 i j + U.configurationField θ (.inl (i,j)) p
  rw [hFlat.apply i j, U.configuration_symmetric ha hp θ p.2 j i]

/-- Third order regularity for the metric and scalar with the original
physical reduced equations, on the joint open spacetime slab. -/
theorem CarrierUncutComparison.development_three_reduced
    {S B : ℝ} {u : ℕ → ℝ → CylinderReducedState} (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) :
    let J := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
    let Z := U.development θ
    (∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) J) ∧ ContDiffOn ℝ 3 Z.2 J ∧
    ∀ p ∈ J, Gauge.ReducedEinsteinScalar c Z.1 Z.2 p := by
  intro J Z
  refine ⟨fun i j => ?_, hU.configuration_contDiffOn_three ha hEntrance θ (.inr ()),
    (CarrierUncutComparison.development_reduced U hU ha hEntrance θ).2.2⟩
  exact contDiffOn_const.add (hU.configuration_contDiffOn_three ha hEntrance θ (.inl (i,j)))

/-- The uniform configuration price provides the subluminal ADM chart
for the physical metric on the whole closed comparison slab. -/
theorem CarrierUncutPhysicalPrices.development_adm
    {S Gmax CM CZ η r : ℝ} (hP : CarrierUncutPhysicalPrices S Gmax CM CZ η U)
    (hSmall : CZ * (S^η * (weakScale S)^2) < r)
    (hNear : ∀ z : ReducedConfiguration, ‖z‖ < r →
      (∀ i j : Index, z (.inl (i,j)) = z (.inl (j,i))) →
      let g := reducedMetric z
      let h := spatialBlock g
      let N := ADM.blockLapse g
      let V := shiftOf g
      h.PosDef ∧ 1/2 < N ∧ N < 2 ∧ g = assemble h N V ∧ g.det < 0 ∧
      (∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5))
    (ha : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i)))
    (θ : ℝ) (p : Four) (hp : p.1 ∈ Icc (-ρ) ρ) :
    let g := (U.development θ).1 p
    let h := spatialBlock g
    let N := ADM.blockLapse g
    let V := shiftOf g
    h.PosDef ∧ 1/2 < N ∧ N < 2 ∧ g = assemble h N V ∧ g.det < 0 ∧
    (∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5) :=
  hNear _ ((hP.configuration p.1 hp θ p.2).trans_lt hSmall)
    (U.configuration_symmetric ha hp θ p.2)

end QG.Scalar.Geometry.AuxiliaryPrice

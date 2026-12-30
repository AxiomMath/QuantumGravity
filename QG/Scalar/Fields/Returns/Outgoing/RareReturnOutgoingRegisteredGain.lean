import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredInsertionOrdinary

/-! The ordinary count gain and the bounded-return comparison on the same
registered radial product. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration

open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry

variable {c : Constants} {collision : CollisionData}

set_option maxHeartbeats 3000000 in
/-- The selected insertion has the inverse-count graph gain with one
constant per count order, uniformly in the upper ordinary energy cap. -/
theorem rareReturn_registered_upperInsertionGain
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (b : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    RareReturnUpperInsertionGain (rareReturnRegisteredRadial selection b F hF plan o)
      completedSectors := by
  have hr : OrdinaryBandReserve (packets (base c)) collision := by
    have h := b.prescription.ordinary
    with_unfolding_all exact h
  have hGain : RareReturnUpperCellCoreWidthGain selection.core upper := by
    intro j
    obtain ⟨C, hC, h⟩ := exists_rareReturn_upperCellCoreEnergyBound selection.core hr upper
      completedSectors rfl j
    exact ⟨C, hC.le, h⟩
  have hCell := rareReturn_upperCellInsertionGain_of_core_width_ordinary selection.core hr upper
    completedSectors rfl hGain
  let ops := operating selection.core o
  let hf : F.radial.map = RadialProduct.comparison selection.low upper := congrArg FactorMap.map hF
  let radial := RadialProduct.assemble selection.low upper b.mass b.above b.outside b.shift
    (f := RadialRegistration.factors F ops) hf
  exact rareReturn_registered_upperInsertionGain_of_cell_gain F plan ops radial
    completedSectors rfl hCell

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a bounded count schedule the full signed radial comparison costs
every fixed inverse scale power in the ordinary outgoing energy graph.
The three support conditions refer to the literal pre-radial word. -/
theorem rareReturn_outgoing_registered_bounded_signed
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (b : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (A : Shear c) {f : Amp} (hf : Annular f)
    {d η loss : ℝ} (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let radial := rareReturnRegisteredRadial selection b F hF plan o
    ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      x.F.energy.P (Iic (R*(L n)^η)) w = w →
        let E := x.F.energy
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
        ∃ y, Graph E.operator u y ∧ ∀ (s : ℝ) (ePre : x.H.E),
          let U := x.J.trans x.energyMap
          let V := (((((factors.emission.trans factors.occupied).trans
            factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
          let v := E.P (Ioi d) (x.F.free s u)
          let yv := E.P (Ioi d) (x.F.free s y)
          let r := V yv + ePre
          let a := E.P (Iio (c.mass*radial.M.B)) (V v)
          let hi := E.P (Ici (c.mass*radial.M.B))
          let B := R*(L n)^η/(L n)
          Graph E.operator (V v) r → E.P (Ioi d) a = a →
          (∀ k, ∀ᵐ p ∂volume, (∃ i : Fin k, B < c.hbar * ‖p i‖) →
            completedSectors.wave k a p = 0) →
          (∀ k, ∀ᵐ p ∂volume, (∃ i : Fin k, B < c.hbar * ‖p i‖) →
            completedSectors.wave k (hi (V v)) p = 0) →
          ∃ e, Graph E.operator (U v) (U yv + e) ∧
            ‖e‖ ≤ ‖ePre‖ + C/(L n)^j*‖w‖ := by
  intro ops x factors radial j
  have hUpper : RareReturnUpperInsertionGain radial completedSectors :=
    rareReturn_registered_upperInsertionGain selection b F hF plan o
  obtain ⟨K, hK, hMid⟩ := rareReturn_outgoing_bounded_insertion_of_gain (x := x) radial completedSectors
    rfl hUpper (η := η) hη₁ j
  obtain ⟨C, hC, hAll⟩ := (rareReturn_outgoing_registered_bounded_upper selection b F hF plan o A hf
    hd hη hη₁ hLoss hLoss₁ L β hL hβ).2.2.2.2.2 j
  refine ⟨C+K, add_nonneg hC hK, ?_⟩
  filter_upwards [hAll, hL.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hnL
  intro R hR hRup w hw E u
  obtain ⟨y, hy, hTail⟩ := hn R hR hRup w hw
  refine ⟨y, hy, ?_⟩
  intro s ePre U V v yv r a hi B hGraph hFloor hLo hHi
  let bound := K/(L n)^j*‖w‖
  have hNorm : ‖V v‖ ≤ ‖w‖ := calc
    _ = ‖v‖ := V.norm_map _
    _ ≤ ‖x.F.free s u‖ := reached_projection_contract E measurableSet_Ioi _
    _ = ‖u‖ := QG.Scalar.Scattering.free_norm _ _
    _ = ‖w‖ := (rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n)).norm_map _
  let mid := E.P (Icc (c.mass * radial.M.B) (c.mass * (L n)^(1/32 : ℝ)))
  let I := radial.upper.insert.run 1
  have hApply (hg : Graph E.operator (mid (V v)) (mid r)) :
      ∃ g, Graph E.operator (I (mid (V v))) (I (mid r) + g) ∧ ‖g‖ ≤ bound := by
    have hComputed := hMid (L := L n) (R := R) hnL hR hRup (v := V v) (y := r)
    obtain ⟨g, h, hN⟩ := hComputed hHi hg
    refine ⟨g, h, hN.trans ?_⟩
    exact mul_le_mul_of_nonneg_left hNorm (div_nonneg hK (pow_nonneg (zero_le_one.trans hnL) j))
  have hFinal := hTail s ePre hGraph hFloor hLo hHi bound
  obtain ⟨e, he, heN⟩ := hFinal hApply
  refine ⟨e, he, heN.trans_eq ?_⟩
  change ‖ePre‖ + C/(L n)^j*‖w‖ + K/(L n)^j*‖w‖ = _
  rw [add_assoc, ← add_mul, ← add_div]

end QG.Scalar.Fields

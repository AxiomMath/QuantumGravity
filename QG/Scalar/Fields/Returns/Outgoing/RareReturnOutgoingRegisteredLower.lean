import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighRadial
import QG.Scalar.Scattering.LowerClock.LowerGainRegistered

/-! The registered lower radial defect on the reached strict lower cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration

open private closing_energy_column from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private reached_projection_contract from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

/-- The actual six-factor radial product on the selected cut. -/
def rareReturnRegisteredRadial (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (b : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :=
  let ops := operating selection.core o
  let hf := congrArg FactorMap.map hF
  let R := RadialProduct.assemble selection.low upper b.mass b.above b.outside b.shift
    (f := RadialRegistration.factors F ops) hf
  RadialRegistration.product F plan ops R

private theorem rareReturn_registered_radial_lowerGain (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (b : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :
    let R := rareReturnRegisteredRadial selection b F hF plan o
    (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
      ∀ {loss : ℝ}, 0 < loss → loss < 1 → ∀ j ℓ : ℕ,
        AppliedLowerGain R completedSectors loss j ℓ := by
  intro R
  let ops := operating selection.core o
  let q := atCut F plan ops selection.core.fullSignedPackets
  have hf : F.radial.map = RadialProduct.comparison selection.low upper := congrArg FactorMap.map hF
  have hGraphs := (b.register (RadialRegistration.factors F ops) hf).1
  have h := b.prescription
  obtain ⟨G⟩ := h.gated
  let G' : LowerClockGatedOperator q collision R.ϑ R.bands (c.mass * R.M.B) :=
    ⟨G.op, G.skew, G.energy, G.entry⟩
  have hp : LowerClockPrescription R.low := ⟨h.ordinary, h.rows, ⟨G'⟩, h.half, h.shifts⟩
  refine ⟨fun out => hGraphs out, hp, ?_⟩
  intro loss hLoss hLoss₁ j ℓ
  exact lowerGain_applied R (coreBounds F plan ops (installedBounds selection.core))
    selection.core.fullSignedRealization_generator hp.ordinary hp.rows selection.gain G'
    R.low.shifts.small.1 hp.half hp.shifts completedSectors rfl hLoss hLoss₁ j ℓ

/-- At Hilbert order, the graph image is the raw defect. The applied radial column
preserves the bound on that defect. -/
theorem rareReturn_outgoing_high_lower_radial_of_applied
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {loss : ℝ} (hLoss : 0 < loss) (hLoss' : loss < 1) (j : ℕ)
    (hGain : AppliedLowerGain R S loss 0 (3+j)) :
    ∃ K ≥ (0 : ℝ), ∀ {d B : ℝ}, 0 < d → 0 ≤ B →
      ∀ {v y : x.H.E}, x.F.energy.P (Ioi d) v = v →
        x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
        (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n v k = 0) →
        Graph x.F.energy.operator v y →
        ∃ e, Graph x.F.energy.operator (factors.radial v) (factors.radial y + e) ∧
          ‖e‖ ≤ K*((max 1 B)^3*(B/d)^j*‖v‖) := by
  obtain ⟨K, _, hK, _, _, hRaw⟩ := hGain
  refine ⟨K, hK, fun hd hB => ?_⟩
  apply rareReturn_outgoing_high_lower_radial_gain R S hF hd hB R.low.shifts.small.1
    hLoss.le (by linarith) hK j
  intro v z hLower hz
  obtain ⟨a, ha, haN⟩ := hRaw hLower (i := 0) le_rfl (by simpa using hz)
  simp only [pow_zero, Complex.ofReal_one] at ha
  rwa [graphUnique ha (graphOne x.F.energy _)] at haN

set_option maxHeartbeats 3000000 in
/-- The selected lower estimate gives all fixed inverse scale powers on the strict lower
part of the reached pre-radial word. The incident floor and one-leg cap are hypotheses on
that reached vector. With the closed upper defect on its projected energy image, the same
estimate enters the installed high column. -/
theorem rareReturn_outgoing_registered_lower_signed
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (radialBounds : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core radialBounds)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (A : Shear c) {f : Amp} (hf : Annular f)
    {d η loss : ℝ} (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let radial := rareReturnRegisteredRadial selection radialBounds F hF plan o
    radial.M = selection.mesh ∧ radial.low.apply = selection.low.apply ∧
    radial.upper.fit.map = upper.fit.map ∧ (∀ out, radial.EndGraphBounds out) ∧
    QG.Scalar.Scattering.LowerClockPrescription radial.low ∧
    ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) → ∀ b : ℝ, ∀ w : x.H.E,
      x.F.energy.P (Iic (R*L^η)) w = w →
        let E := x.F.energy
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f L b w
        ∃ y, Graph E.operator u y ∧ ∀ (s : ℝ) (ePre : x.H.E),
          let U := x.J.trans x.energyMap
          let V := (((((factors.emission.trans factors.occupied).trans
            factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
          let v := E.P (Ioi d) (x.F.free s u)
          let yv := E.P (Ioi d) (x.F.free s y)
          let r := V yv + ePre
          let lo := E.P (Iio (c.mass*radial.M.B))
          let hi := E.P (Ici (c.mass*radial.M.B))
          let a := lo (V v)
          let B := R*L^η/L
          Graph E.operator (V v) r → E.P (Ioi d) a = a →
          (∀ n, ∀ᵐ k ∂volume,
            (∃ i : Fin n, B < c.hbar * ‖k i‖) → completedSectors.wave n a k = 0) →
          (∃ eLo, Graph E.operator (factors.radial a) (factors.radial (lo r) + eLo) ∧
            ‖eLo‖ ≤ C/L^j*‖w‖) ∧
          (∀ Khi : ℝ, (Graph E.operator (hi (V v)) (hi r) →
            ∃ eHi, Graph E.operator (factors.radial (hi (V v)))
              (factors.radial (hi r) + eHi) ∧ ‖eHi‖ ≤ Khi) →
            ∃ e, Graph E.operator (U v) (U yv + e) ∧ ‖e‖ ≤ ‖ePre‖ + C/L^j*‖w‖ + Khi) := by
  intro ops x factors radial
  obtain ⟨hEnds, hPrescription, hGain⟩ :=
    rareReturn_registered_radial_lowerGain selection radialBounds F hF plan o
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  refine ⟨rfl, rfl, rfl, hEnds, hPrescription, ?_⟩
  intro j
  obtain ⟨K, hK, hLower⟩ := rareReturn_outgoing_high_lower_radial_of_applied radial
    completedSectors rfl hLoss hLoss₁ (4*j) (hGain hLoss hLoss₁ 0 (3+4*j))
  let C := K*(1/d)^(4*j)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  intro R hR hRup b w hw E u
  have hL₀ := zero_lt_one.trans_le hL
  have hCap : 0 ≤ R*L^η := by positivity
  obtain ⟨z, hz⟩ := rareReturn_outgoing_capped_frame_graph (x := x)
    A completedSectors rfl hf hL₀ hCap b 1 hw
  obtain ⟨y, hy, _⟩ := closing_energy_column (freeOrbit x.F c.quantum).positive
    (p := 0) le_rfl (by simpa only [Nat.cast_one, zero_add] using hz)
  refine ⟨y, hy, ?_⟩
  intro s ePre U V v yv r lo hi a B hPre hFloor hSoft
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBSmall : B ≤ L^(-(1/4) : ℝ) := by
    calc
      _ ≤ (L^(1/100 : ℝ)*L^η)/L := by dsimp only [B]; gcongr
      _ = L^(1/100+η-1 : ℝ) := by
        rw [← Real.rpow_add hL₀]
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hBOne : B ≤ 1 := hBSmall.trans (by
    rw [← Real.rpow_zero L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hPow : (B/d)^(4*j) ≤ (1/d)^(4*j)/L^j := by
    apply (pow_le_pow_left₀ (div_nonneg hB hd.le)
      (div_le_div_of_nonneg_right hBSmall hd.le) (4*j)).trans_eq
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    rw [show (-(1/4) : ℝ) * ((4*j : ℕ) : ℝ) = -(j : ℝ) by push_cast; ring,
      Real.rpow_neg hL₀.le, Real.rpow_natCast, one_div, inv_pow]
    ring
  have haLower : lo a = a := by
    change (lo * lo) (V v) = a
    dsimp only [lo]
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have haNorm : ‖a‖ ≤ ‖w‖ := calc
    _ ≤ ‖V v‖ := reached_projection_contract E measurableSet_Iio _
    _ = ‖v‖ := V.norm_map _
    _ ≤ ‖x.F.free s u‖ := reached_projection_contract E measurableSet_Ioi _
    _ = ‖u‖ := QG.Scalar.Scattering.free_norm _ _
    _ = ‖w‖ := (rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f L b).norm_map _
  have hLo : Graph E.operator a (lo r) →
      ∃ e, Graph E.operator (factors.radial a) (factors.radial (lo r) + e) ∧
        ‖e‖ ≤ C/L^j*‖w‖ := by
    intro ha
    obtain ⟨e, he, heN⟩ := hLower hd hB hFloor haLower hSoft ha
    refine ⟨e, he, heN.trans ?_⟩
    rw [max_eq_left hBOne, one_pow, one_mul]
    calc
      _ ≤ K * (((1/d)^(4*j)/L^j)*‖w‖) := by gcongr
      _ = C/L^j*‖w‖ := by dsimp only [C]; ring
  exact ⟨hLo (projectionGraph measurableSet_Iio freqMeas hPre), fun Khi hHi =>
    rareReturn_outgoing_installed_of_radial_split radial hAssigned hPre hLo hHi⟩

end QG.Scalar.Fields

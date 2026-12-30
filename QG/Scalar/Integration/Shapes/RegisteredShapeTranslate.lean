import QG.Scalar.Integration.Shapes.RegisteredShapePlaced
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalAllowedSamples
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! Spatial translation on the physical column before chart registration. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Recognition QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open RegisteredClockBlocks (lineCharacters)
open QG.Scalar.Microscopic.PhysicalAllowedSamples (inserted_momentum)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ReadsTT ScalarClockBand)
open QG.Scalar.Microscopic.PhysicalPolygonRead (OrderedCoordinates IsOccupied coordinatesOnly orderedWave
  orderedMomentumEq_of_rows chart_factor_pos)
open private column_occupied column_ordered lab_ae_of_shell
  from QG.Scalar.Integration.Shapes.RegisteredShapePlaced
open private coordinates_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private momentum phase_comp from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilCharacter
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

variable {c : Constants}

private theorem translate_wave (x : Realized c) (Y : Space3) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, x.F.wave n (Canonical.SpatialInput.translate x Y v) k =
      lineCharacters.val Y (Body.momentum c k) • x.F.wave n v k := by
  filter_upwards [fock_charge_bounded_wave x.F (charBB c.hbar (0, c.length • Y)) v n] with k hk
  have hMomentum : momentum c (freeTotal c.hbar k) = Body.momentum c k := by
    rw [momentum, freeTotal_space, ← Finset.smul_sum, smul_smul, div_mul_cancel₀ _ c.quantum.ne']
    rfl
  change x.F.wave n (x.F.charge.bounded (character c.hbar (0, c.length • Y)) v) k = _
  rw [hk, ← phase_comp (c := c) Y]
  change lineCharacters.val Y (momentum c (freeTotal c.hbar k)) • x.F.wave n v k = _
  rw [hMomentum]

private theorem lineCharacters_add_momentum (Y P Q : Space3) :
    lineCharacters.val Y (P + Q) = lineCharacters.val Y P * lineCharacters.val Y Q := by
  change cis (-⟪Y, P + Q⟫_ℝ) = cis (-⟪Y, P⟫_ℝ) * cis (-⟪Y, Q⟫_ℝ)
  simp only [cis, inner_add_right, neg_add, Complex.ofReal_add, mul_add, Complex.exp_add]

variable {x : Realized c} {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  [IsProbabilityMeasure μ] {A : Chart s μ shape}
  {z : IdleLaw.Slot} {U U' : Lp x.H.E 2 (polygonMeasure μ)} {v v' : x.H.E}

/-- Ambient translation multiplies the residual translation by the
character at the full inserted carrier momentum on the original rows. -/
theorem Column.translate (h : Column x A z U v) (h' : Column x A z U' v')
    (hμ : uniformFrames μ) (C : OrderedCoordinates (x := x) A)
    (hTT : ReadsTT A) (hBand : ScalarClockBand A) (Y : Space3)
    (hU : ∀ᵐ q ∂polygonMeasure μ,
      U' q = lineCharacters.val Y q.2.1 • Canonical.SpatialInput.translate x Y (U q)) :
    Canonical.SpatialInput.translate x Y v = v' := by
  have hOccupied : IsOccupied A (Canonical.SpatialInput.translate x Y v) := by
    intro n
    filter_upwards [column_occupied h n, translate_wave x Y v n] with k hOcc hTr σ hNonzero
    apply hOcc σ
    intro hZero
    apply hNonzero
    rw [hTr, Pi.smul_apply, hZero, smul_zero]
  apply C.determines _ _ hOccupied (column_occupied h')
  apply orderedMomentumEq_of_rows A
  intro odd
  have hRows : ∀ᵐ a ∂rows μ odd,
      U' (coordinatesOnly a) = lineCharacters.val Y a.momentum •
        Canonical.SpatialInput.translate x Y (U (coordinatesOnly a)) := by
    let _ : IsProbabilityMeasure μ := hμ.1
    exact (coordinates_qmp (μ := μ) odd).ae hU
  have hFullWave (n : ℕ) := lab_ae_of_shell A c (C.jacobianMeasurable odd)
    (translate_wave x Y v (16 + scalarCount odd + n))
  filter_upwards [hRows, ae_all_iff.mpr hFullWave,
    ae_all_iff.mpr (column_ordered h C.jacobianMeasurable hTT hBand odd),
    ae_all_iff.mpr (column_ordered h' C.jacobianMeasurable hTT hBand odd)]
    with a hRow hFull hRead hRead' ha n
  have hResidual := translate_wave x Y (U (coordinatesOnly a)) n
  have hScalar := (fockSections x).wave_smul n (lineCharacters.val Y a.momentum)
    (Canonical.SpatialInput.translate x Y (U (coordinatesOnly a)))
  filter_upwards [hFull n ha, hRead n ha, hRead' n ha, hResidual, hScalar] with k hFull hRead hRead' hRest hSmul j τ
  let phase := lineCharacters.val Y (a.momentum + Body.momentum c k)
  have hOrdered :
      orderedWave odd n (Canonical.SpatialInput.translate x Y v) (A.momenta a) k j τ =
        phase • orderedWave odd n v (A.momenta a) k j τ := by
    simpa only [orderedWave, Pi.smul_apply, inserted_momentum A ha k, phase] using
      congrFun hFull (insertSpins odd τ j)
  have hCoefficient : x.F.wave n (U' (coordinatesOnly a)) k j =
      phase • x.F.wave n (U (coordinatesOnly a)) k j := by
    have hs := congrFun hSmul j
    simp only [fockSections, Pi.smul_apply] at hs
    have hr := congrFun hRest j
    rw [Pi.smul_apply] at hr
    dsimp only [phase]
    rw [hRow, hs, hr, smul_smul, lineCharacters_add_momentum]
  apply smul_right_injective (M := ℂ) (chart_factor_pos (c := c) A ha n).ne'
  dsimp only
  rw [hOrdered, smul_comm, hRead j τ, hRead' j τ, hCoefficient]
  split_ifs
  · exact smul_comm _ _ _
  · exact smul_zero _

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid

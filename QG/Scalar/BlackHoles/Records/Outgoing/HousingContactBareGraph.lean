import QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph
import QG.Scalar.BlackHoles.Records.Outgoing.HousingGridInstall
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl
import QG.Spectral.Weights

/-! The field mass graph supplies the field term of the literal contact row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven
open private kit_free_factor field_wait_deriv_zero forward_zero_apply rotorWait_path_deriv_iff
  from QG.Scalar.BlackHoles.Records.Histories.LoadedEntranceGraph
open private pair_hasDerivAt from QG.Scalar.BlackHoles.Records.Histories.PoweredBlankEntrance
open private forward_phase_hasDerivAt from QG.Scalar.BlackHoles.Records.Outgoing.EntranceFactorPrices
open private mass_mul_length from QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector
open private placedSplit from QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
  {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
  {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {H : HousingTensor G} {P : PortBank T}

private theorem housing_field_clock_scale (c : Constants) : (c.length / c.hbar) * c.mass = 1 := by
  rw [div_mul_eq_mul_div, mul_comm c.length, mass_mul_length, div_self c.quantum.ne']

private theorem contact_stock_hasDerivAt (a : JointColumn H P) {y : P.spectators.E}
    (hy : Graph P.spectatorCharge.operator a.rest y) :
    let S := P.sector a.armed (loanUp d R a.level) a.number
    let p := stockPrice t (loanUp d R a.level) a.number
    HasDerivAt (fun q : ℝ => E.charges.bounded (forward 1 q) (S a.rest))
      (-Complex.I • (p • S a.rest + S y)) 0 := by
  let S := P.sector a.armed (loanUp d R a.level) a.number
  let p := stockPrice t (loanUp d R a.level) a.number
  have hd := (S.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 ((spectral_forward_hasDerivAt_zero_iff P.spectatorCharge _ _).mpr hy)
  have hh := (forward_phase_hasDerivAt p).smul hd
  simp only [Function.comp_def, forward_zero_apply,
    show forward 1 0 p = 1 by simp [forward], one_smul] at hh
  change HasDerivAt (fun q : ℝ => forward 1 q p • S (P.spectatorCharge.bounded (forward 1 q) a.rest))
    (S (-Complex.I • y) + (-Complex.I * (p : ℂ)) • S a.rest) 0 at hh
  rw [map_smul, mul_smul, Complex.coe_smul, ← smul_add, add_comm (S y)] at hh
  simpa only [S, p, P.energy] using hh

/-- The exact bare image of a placed contact row with the field in mass
units, arbitrary stock spectator, and the original placed rotor image. -/
def housingContactBareImage (a : JointColumn H P) (fieldOut : x.H.E)
    (stockOut : P.spectators.E) (rotorOut : E.kit.H.E) : E.kit.H.E :=
  let S := P.sector a.armed (loanUp d R a.level) a.number
  let u := S a.rest
  let p := stockPrice t (loanUp d R a.level) a.number
  E.placed (E.kit.split.pair fieldOut (E.extras.pair u a.rotor) +
    E.kit.split.pair a.field (E.extras.pair (p • u + S stockOut) a.rotor)) + rotorOut

/-- Units' installed-row derivative follows from the field mass graph and
the actual stock and placed-rotor derivatives. -/
theorem JointColumn.hasDerivAt_bare_of_massGraph (a : JointColumn H P)
    (pose : Canonical.AppliedControls.Frame E)
    {v : x.H.E} {y : P.spectators.E} {z : E.kit.H.E}
    (hv : Graph (housingMassSpectrum x).operator a.field v)
    (hy : Graph P.spectatorCharge.operator a.rest y)
    (hz : HasDerivAt (fun q : ℝ => placedRotorWait E q a.vector) (-Complex.I • z) 0) :
    HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) a.vector)
      (-Complex.I • housingContactBareImage a v y z) 0 := by
  let S := P.sector a.armed (loanUp d R a.level) a.number
  let u := S a.rest
  let F (q : ℝ) := E.placed (E.kit.split.pair (x.wait (c.length * q) a.field)
    (E.extras.pair (E.charges.bounded (forward 1 q) u) a.rotor))
  let A := pairWith E.extras a.rotor
  let B := pairWith E.kit.split (E.extras.pair u a.rotor)
  let L := pairWith (swapLegs E.kit.split) a.field
  let stock := stockPrice t (loanUp d R a.level) a.number • u + S y
  let body := E.placed (B v + L (A stock))
  have hfield : HasDerivAt (fun q : ℝ => x.wait (c.length * q) a.field) (-Complex.I • v) 0 := by
    have h := field_wait_deriv_zero ((housingMassSpectrum_graph x _ _).mp hv)
    rwa [Complex.coe_smul, smul_smul, housing_field_clock_scale c, one_smul] at h
  have hstock : HasDerivAt (fun q : ℝ => E.charges.bounded (forward 1 q) u) (-Complex.I • stock) 0 :=
    contact_stock_hasDerivAt a hy
  have hzero : x.wait (c.length * 0) a.field = a.field := by
    simp only [Realized.wait, x.D.wait, mul_zero, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  have hF0 : F 0 = a.vector := by simp only [F, JointColumn.vector, hzero, forward_zero_apply, u, S]
  have hprod := pair_hasDerivAt E.kit.split hfield
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hstock)
  have hplaced := (E.placed.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 hprod
  simp only [Function.comp_def, hzero, forward_zero_apply] at hplaced
  change HasDerivAt F (E.placed (L (A (-Complex.I • stock)) + B (-Complex.I • v))) 0 at hplaced
  simp only [map_add, map_smul, ← smul_add] at hplaced
  have hderiv : HasDerivAt F (-Complex.I • body) 0 := by
    simpa only [body, map_add, add_comm (E.placed (L (A stock)))] using hplaced
  have h := (rotorWait_path_deriv_iff E hderiv).mpr (by rwa [hF0])
  rw [← smul_add] at h
  change HasDerivAt (fun q => placedRotorWait E q (F q))
    (-Complex.I • housingContactBareImage a v y z) 0 at h
  convert h using 1
  funext q
  let : IsProbabilityMeasure E.frame.μ := E.frame.uniform.1
  have hp : ∀ᵐ b ∂(volume.prod E.frame.μ), ∀ v,
      Canonical.AppliedControls.poseOp x b (pose.rotation b.2) (x.wait (c.length * q) v) =
        x.wait (c.length * q) (Canonical.AppliedControls.poseOp x b (pose.rotation b.2) v) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae pose.rotations] with b hb
    exact pose_wait_commutes b (pose.rotation b.2) hb (c.length * q)
  rw [kit_free_factor, JointColumn.vector, placed_fieldStock_pair pose _ _ hp]
  rfl

/-- The same derivative on the mounted carrier keeps the original dial. -/
theorem JointColumn.mounted_bare_of_massGraph (a : JointColumn H P) (Y : Engine E)
    (pose : Canonical.AppliedControls.Frame E) (clock : Y.dial.H.E)
    {v : x.H.E} {y : P.spectators.E} {z : E.kit.H.E}
    (hv : Graph (housingMassSpectrum x).operator a.field v)
    (hy : Graph P.spectatorCharge.operator a.rest y)
    (hz : HasDerivAt (fun q : ℝ => placedRotorWait E q a.vector) (-Complex.I • z) 0) :
    Graph Y.base.operator (Y.parts.pair a.vector clock)
      (Y.parts.pair (housingContactBareImage a v y z) clock) := by
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  simp_rw [Y.sum]
  let L := pairWith Y.parts clock
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (JointColumn.hasDerivAt_bare_of_massGraph a pose hv hy hz)
  change HasDerivAt (fun q => L (E.kit.free (c.length * q) a.vector))
    (L (-Complex.I • housingContactBareImage a v y z)) 0 at h
  rw [map_smul] at h
  exact h

/-- The installed row of any active retained digit has the bare derivative
from a bounded graph defect on the same grid, with the spectator and placed
rotor domains supplied on the actual contact column. -/
theorem JointColumn.hasDerivAt_bare_of_gridDefect (a : JointColumn H P)
    (pose : Canonical.AppliedControls.Frame E)
    (hR : 0 < R) (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (defect : Op x.H)
    (hV : ∀ (s : Fin (s₀ + 1)) u (w : (housingSoftSpace x R d.ζ).E),
      G.V s.val u (housingSoftIso x R d.ζ w) = housingGridPair v hv s u w)
    (hgraph : ∀ (s : Fin (s₀ + 1)) u (w : (housingSoftSpace x R d.ζ).E),
      let input := x.J (housingGridPair v hv s u w)
      let grid := x.J (raised d R s.val • housingGridPair v hv s u w +
        housingGridPair v hv s u (housingSoftEnergy x R d.ζ hR w))
      Graph (housingMassSpectrum x).operator input (grid + defect input - G.correction input))
    {r : LevelIndex d R s₀} (hr : a.level = some r)
    {y : P.spectators.E} {z : E.kit.H.E}
    (hy : Graph P.spectatorCharge.operator a.rest y)
    (hz : HasDerivAt (fun q : ℝ => placedRotorWait E q a.vector) (-Complex.I • z) 0) :
    ∃ w : (housingSoftSpace x R d.ζ).E, housingSoftIso x R d.ζ w = H.softIso a.soft ∧
      let grid := x.J (raised d R r.1.val • housingGridPair v hv r.1 (ket r.2) w +
        housingGridPair v hv r.1 (ket r.2) (housingSoftEnergy x R d.ζ hR w))
      let bareRow := housingContactBareImage a (grid + defect a.field - G.correction a.field) y z
      HasDerivAt (fun q : ℝ => E.kit.free (c.length * q) a.vector) (-Complex.I • bareRow) 0 := by
  have hw : H.softIso a.soft ∈ range (housingSoftIso x R d.ζ) := by
    rw [housingSoftIso_range, ← H.softSpace]
    exact mem_range_self _
  obtain ⟨w, hw⟩ := hw
  refine ⟨w, hw, ?_⟩
  have hfield : a.field = x.J (housingGridPair v hv r.1 (ket r.2) w) := by
    simpa only [JointColumn.field, hr, ← hw] using congrArg x.J (hV r.1 (ket r.2) w)
  apply JointColumn.hasDerivAt_bare_of_massGraph a pose ?_ hy hz
  rw [hfield]
  exact hgraph r.1 (ket r.2) w

/-- On a coherent sum of occupied contact rows, the scheduled plateau pin
cancels the correction in the bare mass graph. The lifted defect is one
bounded field operator acting on the entire placed sum. -/
theorem mountedContactGrid_bare_with_pin (Y : Engine E)
    (pose : Canonical.AppliedControls.Frame E)
    (hR : 0 < R) (v : LevelIndex d R s₀ → (housingHighFock x R).E)
    (hv : Orthonormal ℂ v) (defect : Op x.H)
    (hV : ∀ (s : Fin (s₀ + 1)) u (w : (housingSoftSpace x R d.ζ).E),
      G.V s.val u (housingSoftIso x R d.ζ w) = housingGridPair v hv s u w)
    (hgraph : ∀ (s : Fin (s₀ + 1)) u (w : (housingSoftSpace x R d.ζ).E),
      let input := x.J (housingGridPair v hv s u w)
      let grid := x.J (raised d R s.val • housingGridPair v hv s u w +
        housingGridPair v hv s u (housingSoftEnergy x R d.ζ hR w))
      Graph (housingMassSpectrum x).operator input (grid + defect input - G.correction input))
    {ι : Type} [Fintype ι] (a : ι → JointColumn H P) (r : ι → LevelIndex d R s₀)
    (hr : ∀ i, (a i).level = some (r i)) (y : ι → P.spectators.E) (z : ι → E.kit.H.E)
    (hy : ∀ i, Graph P.spectatorCharge.operator (a i).rest (y i))
    (hz : ∀ i, HasDerivAt (fun q : ℝ => placedRotorWait E q (a i).vector)
      (-Complex.I • z i) 0)
    {on returned stop q : ℝ} (hon : on < loadTime R + 2) (hstop : returned < stop)
    (hq : q ∈ Icc (loadTime R + 2) returned) :
    ∃ (w : ι → (housingSoftSpace x R d.ζ).E) (L : Op E.kit.H),
      (∀ i, housingSoftIso x R d.ζ (w i) = H.softIso (a i).soft) ∧ ‖L‖ ≤ ‖defect‖ ∧
      ∀ (α : ι → ℂ) (clock : Y.dial.H.E),
        let input := ∑ i, α i • (a i).vector
        let grid i := x.J (raised d R (r i).1.val • housingGridPair v hv (r i).1 (ket (r i).2) (w i) +
          housingGridPair v hv (r i).1 (ket (r i).2) (housingSoftEnergy x R d.ζ hR (w i)))
        let ideal := ∑ i, α i • housingContactBareImage (a i) (grid i) (y i) (z i)
        let pin := installedPinControl E G on returned stop q
        Graph Y.base.operator (Y.parts.pair input clock)
          (Y.parts.pair (ideal + L input - pin input) clock) ∧
        ‖Y.parts.pair (L input) clock‖ ≤ ‖defect‖ * ‖Y.parts.pair input clock‖ := by
  classical
  have hsoft (i : ι) : H.softIso (a i).soft ∈ range (housingSoftIso x R d.ζ) := by
    rw [housingSoftIso_range, ← H.softSpace]
    exact mem_range_self _
  choose w hw using hsoft
  let J := placedSplit E
  let L := J.left.pull defect
  let pin := installedPinControl E G on returned stop q
  have hp : pin = J.left.pull G.correction := by
    change installedPinControl E G on returned stop q = _
    rw [installedPinControl, pinScale_one hon hstop hq, one_smul]
  let grid (i : ι) := x.J (raised d R (r i).1.val • housingGridPair v hv (r i).1 (ket (r i).2) (w i) +
    housingGridPair v hv (r i).1 (ket (r i).2) (housingSoftEnergy x R d.ζ hR (w i)))
  let ideal (i : ι) := housingContactBareImage (a i) (grid i) (y i) (z i)
  have hL : ‖L‖ ≤ ‖defect‖ := pullNorm _ _
  refine ⟨w, L, hw, hL, fun α clock => ⟨?_, ?_⟩⟩
  · have hrow (i : ι) : Graph Y.base.operator (Y.parts.pair (a i).vector clock)
        (Y.parts.pair (ideal i + L (a i).vector - pin (a i).vector) clock) := by
      have hf : (a i).field = x.J (housingGridPair v hv (r i).1 (ket (r i).2) (w i)) := by
        simpa only [JointColumn.field, hr i, ← hw i] using
          congrArg x.J (hV (r i).1 (ket (r i).2) (w i))
      have hg : Graph (housingMassSpectrum x).operator (a i).field
          (grid i + defect (a i).field - G.correction (a i).field) := by
        rw [hf]
        exact hgraph (r i).1 (ket (r i).2) (w i)
      have hm := JointColumn.mounted_bare_of_massGraph (a i) Y pose clock hg (hy i) (hz i)
      let stock := P.sector (a i).armed (loanUp d R (a i).level) (a i).number (a i).rest
      let extra := E.extras.pair stock (a i).rotor
      have hrow : (a i).vector = J.pair (a i).field extra := rfl
      have hsplit : housingContactBareImage (a i)
          (grid i + defect (a i).field - G.correction (a i).field) (y i) (z i) =
          ideal i + L (a i).vector - pin (a i).vector := by
        rw [hp, hrow]
        simp only [L, J.first, ideal, housingContactBareImage, map_add]
        let A := pairWith J extra
        change A (grid i + defect (a i).field - G.correction (a i).field) + _ + _ =
          (A (grid i) + _ + _) + A (defect (a i).field) - A (G.correction (a i).field)
        simp only [map_add, map_sub]
        abel
      rwa [hsplit] at hm
    have h := QG.Spectral.graphSum Finset.univ α hrow
    let K := pairWith Y.parts clock
    change Graph Y.base.operator (∑ i, α i • K (a i).vector)
      (∑ i, α i • K (ideal i + L (a i).vector - pin (a i).vector)) at h
    change Graph Y.base.operator (K (∑ i, α i • (a i).vector))
      (K (∑ i, α i • ideal i + L (∑ i, α i • (a i).vector) - pin (∑ i, α i • (a i).vector)))
    simp only [map_sub, map_add, map_sum, map_smul, ← smul_add, ← smul_sub,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simpa only [map_sub, map_add] using h
  · rw [pairNorm, pairNorm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _)

end QG.Scalar.Records

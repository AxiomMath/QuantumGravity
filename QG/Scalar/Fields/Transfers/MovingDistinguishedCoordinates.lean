import QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy

/-! Cartesian hard momentum, with the hard spin among the active indices. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

/-- Active soft modes together with the spin of the distinguished leg. -/
abbrev MovingDistinguishedActive (d : ℕ) := Spins 1 × Modes d

def movingDistinguishedActiveMeasure (d : ℕ) : Measure (MovingDistinguishedActive d) :=
  Measure.count.prod (dm d)

instance (d : ℕ) : SigmaFinite (movingDistinguishedActiveMeasure d) := by
  unfold movingDistinguishedActiveMeasure
  infer_instance

private def movingDistinguishedJoin (d n : ℕ) :
    MovingDistinguishedActive d × (Space3 × Modes n) ≃ᵐ Modes 1 × Modes (d+n) :=
  let I := MeasurableEquiv.refl (Spins 1)
  let X := MeasurableEquiv.refl (Modes n)
  let H := MeasurableEquiv.funUnique (Fin 1) Space3
  MeasurableEquiv.prodAssoc.trans <|
    (I.prodCongr MeasurableEquiv.prodAssoc.symm).trans <|
    (I.prodCongr (MeasurableEquiv.prodComm.prodCongr X)).trans <|
    (I.prodCongr MeasurableEquiv.prodAssoc).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Modes d × Modes n))).trans <|
    (H.symm.prodCongr I).prodCongr (joinEquiv d n)

private theorem movingDistinguishedJoin_preserving (d n : ℕ) :
    MeasurePreserving (movingDistinguishedJoin d n)
      ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)))
      ((dm 1).prod (dm (d+n))) := by
  let ι : Measure (Spins 1) := Measure.count
  let π : Measure Space3 := volume
  let α := dm d
  let ξ := dm n
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm (α := Modes d) (β := Space3))
      (α.prod π) (π.prod α) := Measure.measurePreserving_swap
  have hSpin : MeasurePreserving (MeasurableEquiv.prodComm (α := Spins 1) (β := Space3))
      (ι.prod π) (π.prod ι) := Measure.measurePreserving_swap
  have hH := (volume_preserving_funUnique (Fin 1) Space3).symm
  have hJoin : MeasurePreserving (joinEquiv d n) (α.prod ξ) (dm (d+n)) := by
    simpa only [funext (joinEquiv_apply (d := d) (n := n)), Function.uncurry_def] using
      join_preserving d n
  exact ((hH.prod (MeasurePreserving.id ι)).prod hJoin).comp <|
    (hSpin.prod (MeasurePreserving.id (α.prod ξ))).comp <|
    (measurePreserving_prodAssoc ι π (α.prod ξ)).symm.comp <|
    ((MeasurePreserving.id ι).prod (measurePreserving_prodAssoc π α ξ)).comp <|
    ((MeasurePreserving.id ι).prod (hSwap.prod (MeasurePreserving.id ξ))).comp <|
    ((MeasurePreserving.id ι).prod (measurePreserving_prodAssoc α π ξ).symm).comp <|
    measurePreserving_prodAssoc ι α (π.prod ξ)

/-- The weighted removed wave, now with a single Cartesian momentum as
the translation variable and the remaining soft modes split off. -/
def movingDistinguishedCoordinates {d n : ℕ} (w : Space3 → ℝ)
    (u : Sector (1+(d+n))) (p : MovingDistinguishedActive d × (Space3 × Modes n)) : ℂ :=
  movingDistinguishedWave w u (movingDistinguishedJoin d n p)

theorem movingDistinguishedCoordinates_apply {d n : ℕ} (w : Space3 → ℝ)
    (u : Sector (1+(d+n))) (p : MovingDistinguishedActive d × (Space3 × Modes n)) :
    movingDistinguishedCoordinates w u p =
      movingDistinguishedWave w u ((fun _ => p.2.1,p.1.1),join p.1.2 p.2.2) := by
  change movingDistinguishedWave w u
    ((fun _ => p.2.1,p.1.1),joinEquiv d n (p.1.2,p.2.2)) = _
  rw [joinEquiv_apply]

/-- Splitting off any number of active coordinates keeps the exact
weighted removal norm on the original measure. -/
theorem movingDistinguishedCoordinates_norm {d n : ℕ} {w : Space3 → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ k, w k ∈ Set.Icc 0 M)
    {u : Sector (1+(d+n))} (hu : SymmetricSector u) :
    MemLp (movingDistinguishedCoordinates (d := d) (n := n) w u) 2
      ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))) ∧
    (∫ p, ‖movingDistinguishedCoordinates (d := d) (n := n) w u p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))) =
    ∫ p, ‖movingDistinguishedWave w u p‖^2 ∂(dm 1).prod (dm (d+n)) := by
  have hp := movingDistinguishedJoin_preserving d n
  have h := (movingDistinguished_sector_norm hw hM hu).1
  refine ⟨h.comp_measurePreserving hp, ?_⟩
  exact hp.integral_comp' (fun p : Modes 1 × Modes (d+n) => ‖movingDistinguishedWave w u p‖^2)

end QG.Scalar.Fields

import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledNormalizedRaw
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfileBounds
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots

/-! Regroup the fixed-anchor mode measure into the two exterior Fourier
variables, the five interior momenta, the spins and the unchanged list. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal Fields
open private crossProduct from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSquaredSlots

private theorem installedCrossProduct_preserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving (crossProduct (A := A) (B := B) (C := C) (D := D))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) :=
  ((measurePreserving_prodAssoc α γ (β.prod δ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id α).prod
      ((measurePreserving_prodAssoc γ β δ).comp
        ((measurePreserving_swap (μ := β) (ν := γ)).prod (MeasurePreserving.id δ) |>.comp
          ((measurePreserving_prodAssoc β γ δ).symm MeasurableEquiv.prodAssoc)))).comp
      (measurePreserving_prodAssoc α β (γ.prod δ)))

private abbrev splitExterior (p : ℕ) : Shell (p+2) ≃ᵐ Space3 × Shell (p+1) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+2) => Space3) 0

private theorem splitExterior_symm (p : ℕ) (k : Space3) (u : Shell (p+1)) :
    (splitExterior p).symm (k,u) = Fin.cons k u := by
  exact Fin.insertNth_zero' _ _

private abbrev anchorShellChart (s q o i : ℕ) :
    InteriorChart s q o i × (Space3 × Space3) ≃ᵐ
      (Shell (o+2) × Shell (i+2)) × Spectator s q :=
  (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl _)).trans <|
    MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl _).prodCongr <|
      crossProduct.trans <|
        ((MeasurableEquiv.prodComm.trans (splitExterior o).symm).prodCongr
          (MeasurableEquiv.prodComm.trans (splitExterior i).symm))).trans
      MeasurableEquiv.prodComm

private theorem anchorShellChart_preserving (V : Set Space3) (s q o i : ℕ) :
    MeasurePreserving (anchorShellChart s q o i)
      ((interiorChartMeasure V s q o i).prod volume)
      (((volume : Measure (Shell (o+2))).prod (volume : Measure (Shell (i+2)))).prod
        (spectatorMeasure V s q)) := by
  let τ := spectatorMeasure V s q
  let α : Measure (Shell (o+1)) := volume
  let β : Measure (Shell (i+1)) := volume
  let κ : Measure Space3 := volume
  let : SFinite κ := inferInstanceAs (SFinite (volume : Measure Space3))
  let : SFinite α := inferInstanceAs (SFinite (volume : Measure (Shell (o+1))))
  let : SFinite β := inferInstanceAs (SFinite (volume : Measure (Shell (i+1))))
  have ho := ((volume_preserving_piFinSuccAbove (fun _ : Fin (o+2) => Space3) 0).symm
    (splitExterior o)).comp (measurePreserving_swap (μ := α) (ν := κ))
  have hi := ((volume_preserving_piFinSuccAbove (fun _ : Fin (i+2) => Space3) 0).symm
    (splitExterior i)).comp (measurePreserving_swap (μ := β) (ν := κ))
  exact (measurePreserving_swap (μ := τ)).comp
    (((MeasurePreserving.id τ).prod ((ho.prod hi).comp
      (installedCrossProduct_preserving α β κ κ))).comp
      ((measurePreserving_prodAssoc τ (α.prod β) (κ.prod κ)).comp
        ((measurePreserving_prodAssoc τ α β).prod (MeasurePreserving.id (κ.prod κ)))))

private theorem anchorShellChart_apply (s q o i : ℕ)
    (z : InteriorChart s q o i) (kl : Space3 × Space3) :
    anchorShellChart s q o i (z,kl) =
      ((Fin.cons kl.1 z.1.2,Fin.cons kl.2 z.2),z.1.1) := by
  change (((splitExterior o).symm (kl.1,z.1.2),
    (splitExterior i).symm (kl.2,z.2)),z.1.1) = _
  rw [splitExterior_symm, splitExterior_symm]

private abbrev anchorModeChart (s q p n : ℕ) :
    (Spins p × Spins n) × ((Shell p × Shell n) × Spectator s q) ≃ᵐ
      (Modes p × Modes n) × Spectator s q :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.trans crossProduct).prodCongr (MeasurableEquiv.refl _))

private theorem anchorModeChart_preserving (V : Set Space3) (s q p n : ℕ) :
    MeasurePreserving (anchorModeChart s q p n)
      ((count : Measure (Spins p × Spins n)).prod
        (((volume : Measure (Shell p)).prod (volume : Measure (Shell n))).prod
          (spectatorMeasure V s q)))
      (((dm p).prod (dm n)).prod (spectatorMeasure V s q)) := by
  let κ : Measure (Spins p) := count
  let ι : Measure (Spins n) := count
  let α : Measure (Shell p) := volume
  let β : Measure (Shell n) := volume
  let τ := spectatorMeasure V s q
  let : SFinite κ := inferInstanceAs (SFinite (count : Measure (Spins p)))
  let : SFinite ι := inferInstanceAs (SFinite (count : Measure (Spins n)))
  let : SFinite α := inferInstanceAs (SFinite (volume : Measure (Shell p)))
  let : SFinite β := inferInstanceAs (SFinite (volume : Measure (Shell n)))
  have hc : (count : Measure (Spins p × Spins n)) = κ.prod ι := by
    apply Measure.ext_of_singleton
    intro z
    rw [show ({z} : Set (Spins p × Spins n)) = {z.1} ×ˢ {z.2} by
      ext ⟨a,b⟩; simp, Measure.prod_prod]
    rw [show ({z.1} ×ˢ {z.2} : Set (Spins p × Spins n)) = {z} by
      ext ⟨a,b⟩; simp]
    simp [κ, ι]
  rw [hc]
  exact (((installedCrossProduct_preserving α β κ ι).comp
    (measurePreserving_swap (μ := κ.prod ι) (ν := α.prod β))).prod
    (MeasurePreserving.id τ)).comp
      ((measurePreserving_prodAssoc (κ.prod ι) (α.prod β) τ).symm
        MeasurableEquiv.prodAssoc)

/-- Separate the active spins, the five interior momenta and the two
outside momenta in the fixed-anchor labelled integral. -/
theorem installedLabelledRow_anchorChart {c : Constants} {j : ℕ} (x : Realized c)
    (s q o i : ℕ) (K : Modes (o+2) → Modes (i+2) → ℂ) (v w : x.H.E)
    (hInt : Integrable (installedLabelledRowIntegrand (s := s) (q := q) x.F (unitBand j) K v w)
      (((dm (o+2)).prod (dm (i+2))).prod (spectatorMeasure (unitBand j) s q))) :
    (∫ z, installedLabelledRowIntegrand (s := s) (q := q) x.F (unitBand j) K v w z
      ∂((dm (o+2)).prod (dm (i+2))).prod (spectatorMeasure (unitBand j) s q)) =
    ∑ a : Spins (o+2), ∑ b : Spins (i+2), ∫ z : InteriorChart s q o i, (∫ kl : Space3 × Space3,
      installedLabelledRowIntegrand x.F (unitBand j) K v w
        (((Fin.cons kl.1 z.1.2,a),(Fin.cons kl.2 z.2,b)),z.1.1))
      ∂interiorChartMeasure (unitBand j) s q o i := by
  let V := unitBand j
  let H := installedLabelledRowIntegrand (s := s) (q := q) x.F V K v w
  let E := anchorModeChart s q (o+2) (i+2)
  let M := anchorShellChart s q o i
  let μ := interiorChartMeasure V s q o i
  have hE := anchorModeChart_preserving V s q (o+2) (i+2)
  have hM := anchorShellChart_preserving V s q o i
  let ρ := (count : Measure (Spins (o+2) × Spins (i+2)))
  let ν := ((volume : Measure (Shell (o+2))).prod (volume : Measure (Shell (i+2)))).prod
    (spectatorMeasure V s q)
  have hExt : Integrable (fun z => H (E z)) (ρ.prod ν) :=
    hE.integrable_comp_of_integrable hInt
  rw [← hE.integral_comp E.measurableEmbedding H, integral_prod _ hExt,
    integral_count, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let ab := (a,b)
  have hi := hExt.prod_right_ae
  rw [ae_count_iff] at hi
  let f (z : (Shell (o+2) × Shell (i+2)) × Spectator s q) := H (E (ab,z))
  have hF : Integrable (fun z => f (M z)) (μ.prod (volume : Measure (Space3 × Space3))) :=
    hM.integrable_comp_of_integrable (hi ab)
  change (∫ z, f z ∂ν) = _
  rw [← hM.integral_comp M.measurableEmbedding f, integral_prod _ hF]
  apply integral_congr_ae
  refine ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun kl => ?_)
  change H (E (ab,M (z,kl))) = _
  rw [anchorShellChart_apply]
  rfl

end QG.Scalar.Scattering.ParticleCalibration

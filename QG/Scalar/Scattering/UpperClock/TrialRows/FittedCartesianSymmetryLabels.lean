import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryGeometry

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel
open scoped Classical

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

abbrev Labels (s d : ℕ) := Spins d × Spins s

abbrev labelled {s d : ℕ} (k : Shell d × Shell s) (i : Labels s d) : Spectator s d :=
  (((k.1,i.1),k.2),i.2)

abbrev label {s d : ℕ} (z : Spectator s d) : Labels s d := (z.1.1.2,z.2)

abbrev relabel {s d : ℕ} (z : Spectator s d) (i : Labels s d) : Spectator s d :=
  labelled (z.1.1.1,z.1.2) i

private def slide (A B C : Type*) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    (A × B) × C ≃ᵐ (A × C) × B :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm)

private theorem slide_preserving {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (slide A B C) ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) :=
  ((measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ν) (ν := ρ))).comp
      (measurePreserving_prodAssoc μ ν ρ))

private theorem product_count {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] [Fintype B] :
    (count : Measure A).prod (count : Measure B) = count := by
  apply Measure.ext_of_singleton
  intro x
  rw [show ({x} : Set (A × B)) = {x.1} ×ˢ {x.2} by ext y; simp [Prod.ext_iff], Measure.prod_prod]
  simp

abbrev spectatorLabelsChart (s d : ℕ) : Spectator s d ≃ᵐ (Shell d × Shell s) × Labels s d :=
  ((slide (Shell d) (Spins d) (Shell s)).prodCongr (MeasurableEquiv.refl (Spins s))).trans
    MeasurableEquiv.prodAssoc

abbrev spectatorMomentumMeasure (V : Set Space3) (s d : ℕ) : Measure (Shell d × Shell s) :=
  (volume.restrict (trialLegSet Vᶜ d)).prod volume

instance (V : Set Space3) (s d : ℕ) : SFinite (spectatorMomentumMeasure V s d) := by
  change SFinite (((volume : Measure (Shell d)).restrict (trialLegSet Vᶜ d)).prod
    (volume : Measure (Shell s)))
  infer_instance

theorem spectatorLabelsChart_preserving (V : Set Space3) (s d : ℕ) :
    MeasurePreserving (spectatorLabelsChart s d) (spectatorMeasure V s d)
      ((spectatorMomentumMeasure V s d).prod count) := by
  let μ : Measure (Shell d) := volume.restrict (trialLegSet Vᶜ d)
  let ν : Measure (Shell s) := volume
  let ρ : Measure (Spins d) := count
  let σ : Measure (Spins s) := count
  let L := (μ.prod ρ).prod ν
  let D := (μ.prod ν).prod ρ
  let hL : SFinite L := inferInstanceAs
    (SFinite ((trialAnnularSpectators V d).prod (volume : Measure (Shell s))))
  let hD : SFinite D := by
    change SFinite ((spectatorMomentumMeasure V s d).prod (count : Measure (Spins d)))
    exact Measure.prod.instSFinite
  have h₁ : MeasurePreserving (slide (Shell d) (Spins d) (Shell s)) L D :=
    slide_preserving μ ρ ν
  have h := (measurePreserving_prodAssoc (μ.prod ν) ρ σ).comp
    (h₁.prod (MeasurePreserving.id σ))
  rw [show ρ.prod σ = count from product_count] at h
  exact h

abbrev carrierLabelsChart (s d : ℕ) (A : Type*) [MeasurableSpace A] :
    Spectator s d × A ≃ᵐ ((Shell d × Shell s) × A) × Labels s d :=
  ((spectatorLabelsChart s d).prodCongr (MeasurableEquiv.refl A)).trans (slide _ _ _)

theorem carrierLabelsChart_preserving (V : Set Space3) (s d : ℕ)
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SFinite ρ] :
    MeasurePreserving (carrierLabelsChart s d A) ((spectatorMeasure V s d).prod ρ)
      (((spectatorMomentumMeasure V s d).prod ρ).prod count) :=
  (slide_preserving (spectatorMomentumMeasure V s d) (count : Measure (Labels s d)) ρ).comp
    ((spectatorLabelsChart_preserving V s d).prod (MeasurePreserving.id ρ))

theorem carrier_relabel_ae {V : Set Space3} {s d : ℕ} {A : Type*} [MeasurableSpace A]
    {ρ : Measure A} [SFinite ρ] {P : Spectator s d × A → Prop}
    (hP : ∀ᵐ z ∂(spectatorMeasure V s d).prod ρ, P z) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod ρ, ∀ i, P (relabel z.1 i,z.2) := by
  let e := carrierLabelsChart s d A
  let h := carrierLabelsChart_preserving V s d ρ
  have hh := ae_ae_of_ae_prod ((h.symm e).quasiMeasurePreserving.ae hP)
  have hi := hh.mono (fun _ hx => ae_count_iff.mp hx)
  exact (h.quasiMeasurePreserving.ae (quasiMeasurePreserving_fst.ae hi))

abbrev rowLabelsChart (s d m : ℕ) :
    RowOutput s d m ≃ᵐ ((Shell d × Shell s) × (Space3 × Shell (m+1))) × Labels s d :=
  MeasurableEquiv.prodAssoc.trans (carrierLabelsChart s d _)

theorem rowLabelsChart_preserving (c : Constants) (V : Set Space3) (s d m : ℕ) :
    MeasurePreserving (rowLabelsChart s d m) (rowMeasure c V s d m)
      (((spectatorMomentumMeasure V s d).prod
        ((trialSpatialMeasure c).prod (volume : Measure (Shell (m+1))))).prod count) :=
  (carrierLabelsChart_preserving V s d _).comp (measurePreserving_prodAssoc _ _ _)

end FittedCartesianSymmetry
end QG.Scalar.Scattering

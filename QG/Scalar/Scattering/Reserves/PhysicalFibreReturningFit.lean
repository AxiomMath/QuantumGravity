import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields
import QG.Scalar.Scattering.Reserves.PhysicalFibreInstalledSymmetry
import QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

/-! Disintegrate the installed decisions and splice their physical axial classes
using the global symmetries of the rounded cell. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass)

local notation "K" => internalFibreHilbert

set_option maxHeartbeats 750000 in
/-- The global rotation, scalar sign and mate symmetries of the actual
rounded cell give a measurable returning splice for each physical class.
The free fitted decision supplies its own symmetry laws. -/
theorem exists_measured_returningInstalledLargeReserveFit_of_roundedSymmetry
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
    (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16 / V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (j m : ℕ) (hj : V.blocks.active j) (hm : (V.blocks.d j)^8 < (m : ℝ))
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (hFitted : Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : Commute (upperCountClass x V.blocks j (some m)) (fittedCell J M j))
    (hRot : ∀ g : VacancySO3,
      Commute (fittedCell J M j) (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    (hSign : Commute (fittedCell J M j) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : Function.Commute (fittedCell J M j) x.θ.boundary.symmetry.mate) :
    let T := fittedProjection d V A * upperCountClass x V.blocks j (some m) * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x V.blocks j (some m) * cellProjection x M j
    ∃ (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hUVac : Commute U (x.F.number.P {(0 : ℝ)}))
      (X Z Q F L : Space3 → Op K),
      (∀ v, Measurable (fun P => X P v) ∧ Measurable (fun P => Z P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTVac) u
        =ᵐ[volume] fun P => X P (u P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x U hUVac) u
        =ᵐ[volume] fun P => Z P (u P)) ∧
      (∀ v, Measurable (fun P => Q P v) ∧ Measurable (fun P => F P v)) ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        let Xc := Kc * X P
        let Zc := Kc * Z P
        FourReserveCellPolar Xc Zc (largeReserveSpanProjection (c := c) V.blocks ϑ j m s odd P)
          (Q P) (F P) a ∧
        (L P).adjoint * L P = Xc ∧ L P * (L P).adjoint = Zc ∧
        L P * Q P = F P ∧ L P * Kc = L P ∧ Kc * L P = L P) := by
  dsimp only
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  obtain ⟨hTVac, hUVac, X, Z, hMeas, hProj, hXrep, hZrep⟩ :=
    exists_fittedLargeReserveCellFields d V A J hOutside hSpatial j m hFitted hCount
  have hCarrier := fittedProjection_equivariant d V A
  have hOccup := upperCountClass_spatiallyEquivariant x V.blocks j (some m)
  have hFree := fittedFreeCountCell_spatiallyEquivariant d V A j (some m)
  have hXclass := ae_installedFibre_class_symmetry x _ hTVac X hXrep
    (fun v => (hMeas v).1.stronglyMeasurable)
    (fun g => ((hCarrier.2.1 _ (physicalRotationLorentz_rest g)).mul_left
      (hOccup.2.1 _ (physicalRotationLorentz_rest g))).mul_left (hRot g))
    ((hCarrier.2.2.1.mul_left hOccup.2.2.1).mul_left hSign)
    (fun v => by
      change fittedProjection d V A (upperCountClass x V.blocks j (some m)
        (fittedCell J M j (x.θ.boundary.symmetry.mate v))) = _
      rw [hMate v, hOccup.2.2.2, hCarrier.2.2.2]
      rfl)
  have hZclass := ae_installedFibre_class_symmetry x _ hUVac Z hZrep
    (fun v => (hMeas v).2.stronglyMeasurable)
    (fun g => hFree.2.1 _ (physicalRotationLorentz_rest g)) hFree.2.2.1 hFree.2.2.2
  obtain ⟨Q, F, L, hQF, hL, hReturn, hPolar⟩ := exists_measured_returningInstalledLargeReserveFit
    d V A J hOutside hA hFloor hSoft hStage hSlow j m hj hm hfloor s odd ha
    X Z hTVac hUVac hXrep hZrep (fun v => (hMeas v).1) (fun v => (hMeas v).2)
    (hProj.mono fun _ hp _ => hp)
    ((hXclass.and hZclass).mono fun _ h _ => ⟨(h.1 (-s) odd).1, (h.2 (-s) odd).1⟩)
    ((hXclass.and hZclass).mono fun _ h he => ⟨(h.1 (-s) odd).2 he.1, (h.2 (-s) odd).2 he.1⟩)
  exact ⟨hTVac, hUVac, X, Z, Q, F, L, hMeas, hProj, hXrep, hZrep, hQF, hL, hReturn, hPolar⟩

end QG.Scalar.Scattering

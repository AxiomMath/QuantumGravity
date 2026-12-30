import QG.Scalar.Scattering.UpperClock.Calibration.FittedPhysicalTrial
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
import QG.Scalar.Scattering.Reserves.PhysicalDirectionInstalledMap

/-! Select one concrete physical fitted map, keeping its class restrictions
and both representatives of each retained overlap. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock
open QG.Scalar.Binding (FixedRowHilbertSum VacancySO3)
open QG.Scalar.Integration (upperCountClass)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
  {ϑ : LogMass.Cutoff}

/-- Each restriction of the actual unitary has the selected polar, in
the physical momentum bundle, with the stated threshold. -/
structure PhysicalFittedMatch {d : Design c M} {V : CellReserve.Data x M ϑ}
    (F : Fit d V) (α : ℝ) : Prop extends FittedClassMatch F where
  carrier : F.X = fittedProjection d V F.region
  polar : ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
    InstalledFittedPolar d V F.region F.flat j m α
      (unitaryOp F.map * (F.X * upperCountClass x V.blocks j m * fittedCell F.flat M j))

set_option maxHeartbeats 900000 in
/-- The two decisions of the rounded trial, with the literal row
symmetries, give an upper fit. All fibre choices, both free limits,
the energy bounds and the frozen class transport concern this map. -/
theorem exists_roundedPhysicalFit (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    {r ζ : ℝ} {C : ℕ → Op x.H} (G : TrialShellBounds x.F.energy C r ζ)
    (rows : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (hA : V.blocks.a ≤ 4) (hFloor : 16 ≤ V.blocks.Eres) (hSoft : 16 / V.blocks.a ≤ V.blocks.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ d.windows.stage r)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (hSpatial : ∀ D : Set Space3, MeasurableSet D →
      E.P (Prod.snd ⁻¹' D) = x.F.charge.P (Prod.snd ⁻¹' D))
    (hReduce : ∀ D, MeasurableSet D → Commute A.active (E.P D))
    (hOutside : ∀ D, MeasurableSet D →
      E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hRow : ∀ j, rows.row (V.blocks.block j) * (fittedCell E M j * A.active) =
      fittedCell E M j * A.active)
    (hEnds : ∀ j (out : Bool) (v : x.H.E),
      Tendsto (fun t => delayFreeConjugate x (fittedCell E M j) t v)
        (times out) (𝓝 (cellProjection x M j v)))
    (hControls : TrialRoundedControls x d A V G rows E)
    (hSmall : ∀ j I, Commute (shellLegCountProjection x
        (trialSmallLegRegion_measurable c (V.blocks.d j)) I) (fittedCell E M j))
    (hSign : ∀ k, Commute (C k) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : ∀ k, Function.Commute (C k) x.θ.boundary.symmetry.mate)
    (hRot : ∀ k (g : VacancySO3),
      Commute (C k) (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ F : Fit d V, F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α := by
  have hSize := fitted_active_size V.blocks hFloor
  have hSym (j : ℕ) := fittedCell_physical_symmetries d A V G rows E hControls hSpatial hOutside
    j (hRow j) hSign hMate hRot
  have hFit (j : ℕ) : Commute (fittedProjection d V A) (fittedCell E M j) := by
    have hD : MeasurableSet ((fun p : Four => max p.1 ‖p.2‖) ⁻¹' cellEvent c M j) :=
      (measurable_fst.max measurable_snd.norm) (cellEvent_measurable c M j)
    exact fittedProjection_commutes_trialEvent d V A E hD (hReduce _ hD) (hOutside _ hD)
  have hCount := fitted_trial_count V.blocks E hSmall
  obtain ⟨L, hL⟩ := exists_installedFittedCellMaps d V A E hOutside hSpatial hA hFloor hSoft
    hStage hSlow (fun j hj => (hSize j hj).1) (fun j hj => (hSize j hj).2) hα
    (fun j _ => hFit j) (fun j m _ _ => hCount j m) (fun j _ => (hSym j).1)
    (fun j _ => (hSym j).2.1) (fun j _ => (hSym j).2.2)
    (fun j m _ _ => fitted_trial_projected_decay E j _ (hEnds j))
  obtain ⟨F,hFA,hFX,hFE,hMatch,hAct⟩ := exists_fittedUnitaryFit_withClasses d V A E rows L
    (by linarith) hSlow hSpatial hOutside hReduce (hControls.initial rfl rfl)
    hControls.upper hControls.lower hRow (fun j m _ _ => hCount j m)
    (fun j m hj hm => by
      obtain ⟨_,_,_,_,_,_,hi,hf,he,hd,_⟩ := hL j m hj hm
      exact ⟨hi,hf,he,hd⟩)
  refine ⟨F,hFA,hFE,hMatch,by rw [hFA,hFX],?_⟩
  intro j m hj hm
  rw [hFA,hFE,hFX,hAct j m hj hm]
  exact hL j m hj hm

end QG.Scalar.Scattering

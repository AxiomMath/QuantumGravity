import QG.Scalar.Scattering.Reserves.PhysicalDirectionInstalledFit
import QG.Scalar.Scattering.Reserves.PhysicalDirectionInstalledVacuum
import QG.Scalar.Scattering.Reserves.FittedFibreSum
import QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeDecay

/-! The installed physical class splices give the ambient cell map and
its adjoint free limit on each active fitted count cut. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass)

local notation "K" => internalFibreHilbert

private theorem fourReserveCellPolar_zero {a : ℝ} (ha : 0 < a) :
    FourReserveCellPolar 0 0 0 0 0 a := by
  have hz := IsStarProjection.zero (Op K)
  have hm : (0 : Op K) * 0 = 0 := mul_zero _
  have hp := reserveExcludedPolar_spec 0 0 0 hz hz hz hm hm ha
  exact ⟨hz, hz, hz, hm, hm, by simpa only [zero_mul] using hp.2.1,
    by simpa only [zero_mul] using hp.2.2.2.2.1⟩

/-- The physical partial isometry of a cell and count with its actual
class restrictions and retained overlap. Both signs are represented on
the same positive occupation bundle. -/
def InstalledFittedPolar {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (J : Spectral x.H Four)
    (j : ℕ) (m : Option ℕ) (a : ℝ) (W : Op x.H) : Prop :=
    let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
    ∃ (G X Z : Space3 → Op K) (L Q B : ℤ → Bool → Space3 → Op K),
      W.adjoint * W = T ∧ W * W.adjoint = U ∧ CellFrame.spatiallyEquivariant x W ∧
      CellFrame.decaysOnFree x (W.adjoint - U) ∧ W * x.F.number.P {(0 : ℝ)} = 0 ∧
      (∀ᵐ P ∂volume, ∀ s odd,
        let D := (physicalAxialAction P).classProjection (-s) odd
        let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P else 0
        FourReserveCellPolar (D * X P) (D * Z P) R (Q s odd P) (B s odd P) a ∧
        G P * D = L s odd P ∧ D * G P = L s odd P ∧
        (L s odd P).adjoint * L s odd P = D * X P ∧ L s odd P * (L s odd P).adjoint = D * Z P ∧
        L s odd P * Q s odd P = B s odd P ∧ G P * Q s odd P = B s odd P ∧
        R * (L s odd P * (D * X P - R - Q s odd P)) = L s odd P * (D * X P - R - Q s odd P)) ∧
      ∃ (hTN : Commute T (x.F.number.P {(0 : ℝ)})) (hUN : Commute U (x.F.number.P {(0 : ℝ)}))
        (hW : Commute W (x.F.number.P {(0 : ℝ)})) (hAdj : Commute W.adjoint (x.F.number.P {(0 : ℝ)})),
        T * x.F.number.P {(0 : ℝ)} = 0 ∧ U * x.F.number.P {(0 : ℝ)} = 0 ∧
        (∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P)) ∧
        (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTN) u =ᵐ[volume]
          fun P => X P (u P)) ∧
        (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x U hUN) u =ᵐ[volume]
          fun P => Z P (u P)) ∧
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x W hW v) =ᵐ[volume]
          fun P => G P (trialPositiveBundle x v P)) ∧
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x W.adjoint hAdj v) =ᵐ[volume]
          fun P => (G P).adjoint (trialPositiveBundle x v P))

set_option maxHeartbeats 1250000 in
/-- Assemble a single fitted trial/free count cut, keeping the physical
class restrictions of its represented map and the exact retained polar. -/
theorem exists_installedFittedFibreMap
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
    (j : ℕ) (m : Option ℕ) (hj : V.blocks.active j)
    (hm : match m with | none => (4 : ℝ) ≤ (V.blocks.d j)^8 | some n => (V.blocks.d j)^8 < (n : ℝ))
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hFitted : Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : Commute (upperCountClass x V.blocks j m) (fittedCell J M j))
    (hRot : ∀ g : VacancySO3,
      Commute (fittedCell J M j) (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    (hSign : Commute (fittedCell J M j) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : Function.Commute (fittedCell J M j) x.θ.boundary.symmetry.mate)
    (hTrialDiff : CellFrame.decaysOnFree x
      (fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j -
        fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j)) :
    ∃ W : Op x.H, InstalledFittedPolar d V A J j m a W := by
  simp only [InstalledFittedPolar]
  let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
  let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
  obtain ⟨hTN, hUN, X, Z, Q, B, L, _, hProj, hXrep, hZrep, hZero, hReduce,
    _, hMeas, hCov, hReturn, hSpliceZero, hSpec⟩ :=
    exists_measured_equivariantFittedReserveClassFit d V A J hOutside hSpatial hA hFloor hSoft
      hStage hSlow j m hj hm hfloor ha.1 hFitted hCount hRot hSign hMate
  obtain ⟨hT0, hU0⟩ := fittedCountCuts_kill_vacuum d V A J hOutside j m
  obtain ⟨W, G, hInitial, hFinal, hEquiv, hWVac, _, _, hGSpec, hW, hAdj, hWrep, hAdjrep⟩ :=
    exists_fittedFibreMap x T U hTN hUN hT0 hU0 X Z L hProj hXrep hZrep hReduce hMeas hReturn hCov
      (hSpec.mono fun _ h s odd => ⟨(h s odd).1, (h s odd).2.1, (h s odd).2.2.2.1, (h s odd).2.2.2.2.1⟩)
  have hSplice : ∀ᵐ P ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P else 0
      FourReserveCellPolar (D * X P) (D * Z P) R (Q s odd P) (B s odd P) a ∧
        (L s odd P).adjoint * L s odd P = D * X P ∧
        L s odd P * (L s odd P).adjoint = D * Z P ∧ L s odd P * Q s odd P = B s odd P := by
    filter_upwards [hSpec] with P hp s odd
    obtain ⟨hi, hf, hRetained, _, _, hPolar, _⟩ := hp s odd
    refine ⟨?_, hi, hf, hRetained⟩
    by_cases he : eligible c M j P
    · simpa only [ite_eq_left he] using hPolar he
    · obtain ⟨hx, hz⟩ := hZero P he
      obtain ⟨hq, hb, _⟩ := hSpliceZero s odd P he
      simpa only [ite_eq_right he, hx, hz, hq, hb, mul_zero] using fourReserveCellPolar_zero ha.1
  have hDecay := fittedFibreAdjoint_decaysOnFree_of_physicalSplices x V.blocks ϑ j m hfloor W T U
    hWVac hU0 hAdj hTN hUN G X Z L Q B hAdjrep hXrep hZrep
    (hGSpec.mono fun _ hp s odd => (hp.2.2.2 s odd).1) ha hSplice hTrialDiff
  refine ⟨W, G, X, Z, L, Q, B, hInitial, hFinal, hEquiv, hDecay, hWVac, ?_,
    hTN, hUN, hW, hAdj, hT0, hU0, hProj, hXrep, hZrep, hWrep, hAdjrep⟩
  filter_upwards [hSplice, hGSpec, hSpec] with P hs hg hP s odd
  let D := (physicalAxialAction P).classProjection (-s) odd
  let R := if eligible c M j P then fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P else 0
  obtain ⟨hp, hi, hf, hRetained⟩ := hs s odd
  obtain ⟨hGD, hDG⟩ := hg.2.2.2 s odd
  have hDefect : R * (L s odd P * (D * X P - R - Q s odd P)) =
      L s odd P * (D * X P - R - Q s odd P) := by
    by_cases he : eligible c M j P
    · simpa only [R, ite_eq_left he] using (hP s odd).2.2.2.2.2.2
    · simp only [R, ite_eq_right he, (hSpliceZero s odd P he).2.2, zero_mul]
  refine ⟨hp, hGD, hDG, hi, hf, hRetained, ?_, hDefect⟩
  have hPolar := reserveExcludedPolar_spec (D * X P) (D * Z P) R
      hp.trialProjection hp.freeProjection hp.reserveProjection hp.trialReserve hp.freeReserve ha.1
  have hXQ : (D * X P) * Q s odd P = Q s odd P := by
    rw [hp.retained]
    exact hPolar.2.1
  have hDQ : D * Q s odd P = Q s odd P := calc
    _ = D * ((D * X P) * Q s odd P) := congrArg (D * ·) hXQ.symm
    _ = (D * X P) * Q s odd P := by
      have hId : D * D = D := ((physicalAxialAction P).classProjection_isStarProjection (-s) odd).1.eq
      simp only [← mul_assoc, hId]
    _ = Q s odd P := hXQ
  calc
    G P * Q s odd P = G P * (D * Q s odd P) := congrArg (G P * ·) hDQ.symm
    _ = B s odd P := by rw [← mul_assoc, hGD, hRetained]

set_option maxHeartbeats 900000 in
/-- The installed class maps supply the cellwise partial isometries and
adjoint decay required by the fitted unitary assembly. -/
theorem exists_installedFittedCellMaps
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
    (hSmall : ∀ j, V.blocks.active j → (4 : ℝ) ≤ (V.blocks.d j)^8)
    (hMeshFloor : ∀ j, V.blocks.active j → (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hFitted : ∀ j, V.blocks.active j → Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
      Commute (upperCountClass x V.blocks j m) (fittedCell J M j))
    (hRot : ∀ j, V.blocks.active j → ∀ g : VacancySO3,
      Commute (fittedCell J M j) (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    (hSign : ∀ j, V.blocks.active j →
      Commute (fittedCell J M j) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : ∀ j, V.blocks.active j → Function.Commute (fittedCell J M j) x.θ.boundary.symmetry.mate)
    (hTrialDiff : ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
      CellFrame.decaysOnFree x
        (fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j -
          fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j)) :
    ∃ L : ℕ → Option ℕ → Op x.H,
      ∀ j m, V.blocks.active j → m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ)) →
        InstalledFittedPolar d V A J j m a (L j m) := by
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let valid (j : ℕ) (m : Option ℕ) := m.elim True (fun n => (V.blocks.d j)^8 < (n : ℝ))
  have hCell (j : ℕ) (m : Option ℕ) (h : V.blocks.active j ∧ valid j m) :
      ∃ W, InstalledFittedPolar d V A J j m a W := by
    exact exists_installedFittedFibreMap d V A J hOutside hSpatial hA hFloor hSoft hStage hSlow
        j m h.1 (by
          cases m with
          | none => exact hSmall j h.1
          | some n => exact h.2)
        (hMeshFloor j h.1) ha (hFitted j h.1) (hCount j m h.1 h.2)
        (hRot j h.1) (hSign j h.1) (hMate j h.1) (hTrialDiff j m h.1 h.2)
  let L (j : ℕ) (m : Option ℕ) : Op x.H :=
    if h : V.blocks.active j ∧ valid j m then (hCell j m h).choose else 0
  refine ⟨L, fun j m hj hm => ?_⟩
  have h : V.blocks.active j ∧ valid j m := ⟨hj, hm⟩
  simpa only [L, dite_eq_left h] using (hCell j m h).choose_spec

end QG.Scalar.Scattering

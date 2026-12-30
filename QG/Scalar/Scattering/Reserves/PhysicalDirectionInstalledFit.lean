import QG.Scalar.Scattering.Reserves.FittedReserveClassSplice
import QG.Scalar.Scattering.Reserves.PhysicalDirectionSplice

/-! The installed trial and free count cuts admit a rotation-equivariant
measurable splice on each physical axial and parity class. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingInternalRotation (representation spatial)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass)
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice

local notation "K" => internalFibreHilbert

private theorem physicalClassProjection_rotation_at
    (g : VacancySO3) {P : Space3} (hP : P ≠ 0) (s : ℤ) (odd : Bool) (v : InternalFibre) :
    (physicalAxialAction (spatial g P)).classProjection s odd (representation g v) =
      representation g ((physicalAxialAction P).classProjection s odd v) := by
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  obtain ⟨t, ht⟩ := physicalDirection_rotation_change_apply g hP
  let U := standardDirectionAxialAction
  have hComm : U.rotation t (U.classProjection s odd u) =
      U.classProjection s odd (U.rotation t u) :=
    U.classProjection_commutes s odd (U.rotation t).toContinuousLinearEquiv.toContinuousLinearMap
      (fun a w => by
        change U.rotation t (U.rotation a w) = U.rotation a (U.rotation t w)
        rw [← U.rotation_add, ← U.rotation_add, add_comm t a])
      (fun w => (U.sign_rotation t w).symm) u
  rw [ht, physicalDirection_classProjection_transport, physicalDirection_classProjection_transport,
    ht, hComm]

set_option maxHeartbeats 900000 in
/-- The installed count fields and their exact reserve-excluded polar
admit a splice with both proper-rotation covariance and pointwise mate return. -/
theorem exists_measured_equivariantFittedReserveClassFit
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
    (hfloor : (V.blocks.d j)^(-4 : ℤ) ≤ M.edge j / 8) {a : ℝ} (ha : 0 < a)
    (hFitted : Commute (fittedProjection d V A) (fittedCell J M j))
    (hCount : Commute (upperCountClass x V.blocks j m) (fittedCell J M j))
    (hRot : ∀ g : VacancySO3,
      Commute (fittedCell J M j) (unitaryOp (x.F.boost (physicalRotationLorentz g))))
    (hSign : Commute (fittedCell J M j) (unitaryOp x.θ.boundary.symmetry.sign))
    (hMate : Function.Commute (fittedCell J M j) x.θ.boundary.symmetry.mate) :
    let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
    let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
    ∃ (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hUVac : Commute U (x.F.number.P {(0 : ℝ)}))
      (X Z : Space3 → Op K) (Q F L : ℤ → Bool → Space3 → Op K),
      (∀ v, Measurable (fun P => X P v) ∧ Measurable (fun P => Z P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x T hTVac) u
        =ᵐ[volume] fun P => X P (u P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (trialPositiveRestrict x U hUVac) u
        =ᵐ[volume] fun P => Z P (u P)) ∧
      (∀ P : Space3, ¬eligible c M j P → X P = 0 ∧ Z P = 0) ∧
      (∀ᵐ P : Space3 ∂volume, ∀ s odd,
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        Commute Kc (X P) ∧ Commute Kc (Z P)) ∧
      (∀ s odd v, Measurable (fun P => Q s odd P v) ∧ Measurable (fun P => F s odd P v)) ∧
      (∀ s odd (w : Space3 → InternalFibre), Measurable w →
        Measurable (fun P => L s odd P (w P)) ∧ Measurable (fun P => (L s odd P).adjoint (w P))) ∧
      (∀ g : VacancySO3, ∀ s odd, ∀ᵐ P ∂volume, ∀ v : InternalFibre,
        L s odd (spatial g P) (representation g v) = representation g (L s odd P v)) ∧
      (∀ s odd (P : Space3), P ≠ 0 → ∀ v : InternalFibre,
        L s odd (-P) (internalFibreMate v) = internalFibreMate (L s odd P v)) ∧
      (∀ s odd (P : Space3), ¬eligible c M j P → Q s odd P = 0 ∧ F s odd P = 0 ∧ L s odd P = 0) ∧
      (∀ᵐ P : Space3 ∂volume, ∀ s odd,
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        let Xc := Kc * X P
        let Zc := Kc * Z P
        let R := fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P
        (L s odd P).adjoint * L s odd P = Xc ∧ L s odd P * (L s odd P).adjoint = Zc ∧
        L s odd P * Q s odd P = F s odd P ∧ L s odd P * Kc = L s odd P ∧ Kc * L s odd P = L s odd P ∧
        (eligible c M j P → FourReserveCellPolar Xc Zc R (Q s odd P) (F s odd P) a) ∧
        R * (L s odd P * (Xc - R - Q s odd P)) = L s odd P * (Xc - R - Q s odd P)) := by
  dsimp only
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  obtain ⟨hTVac, hUVac, X, Z, Q, F, _, hMeas, hProj, hXrep, hZrep, hZero, hReduce,
    hQF, _, _, hSpliceZero, hSpec⟩ :=
    exists_measured_returningFittedReserveClassFit d V A J hOutside hSpatial hA hFloor hSoft
      hStage hSlow j m hj hm hfloor ha hFitted hCount hRot hSign hMate
  let T := fittedProjection d V A * upperCountClass x V.blocks j m * fittedCell J M j
  let U := fittedProjection d V A * upperCountClass x V.blocks j m * cellProjection x M j
  have hCarrier := fittedProjection_equivariant d V A
  have hOccup := upperCountClass_spatiallyEquivariant x V.blocks j m
  have hFree := fittedFreeCountCell_spatiallyEquivariant d V A j m
  have hTRot (g : VacancySO3) : Commute T (unitaryOp (x.F.boost (physicalRotationLorentz g))) :=
    ((hCarrier.2.1 _ (physicalRotationLorentz_rest g)).mul_left
      (hOccup.2.1 _ (physicalRotationLorentz_rest g))).mul_left (hRot g)
  have hURot (g : VacancySO3) : Commute U (unitaryOp (x.F.boost (physicalRotationLorentz g))) :=
    hFree.2.1 _ (physicalRotationLorentz_rest g)
  have hXRot (g : VacancySO3) := ae_installedFibre_rotation x T hTVac X hXrep g (hTRot g)
  have hZRot (g : VacancySO3) := ae_installedFibre_rotation x U hUVac Z hZrep g (hURot g)
  have hXclass := ae_installedFibre_class_symmetry x T hTVac X hXrep
    (fun v => (hMeas v).1.stronglyMeasurable) hTRot
    ((hCarrier.2.2.1.mul_left hOccup.2.2.1).mul_left hSign)
    (fun v => by
      change fittedProjection d V A (upperCountClass x V.blocks j m
        (fittedCell J M j (x.θ.boundary.symmetry.mate v))) = _
      rw [hMate v, hOccup.2.2.2, hCarrier.2.2.2]
      rfl)
  have hZclass := ae_installedFibre_class_symmetry x U hUVac Z hZrep
    (fun v => (hMeas v).2.stronglyMeasurable) hURot hFree.2.2.1 hFree.2.2.2
  have hSplice (s : ℤ) (odd : Bool) := by
    let D (P : Space3) := (physicalAxialAction P).classProjection (-s) odd
    let Xc (P : Space3) := D P * X P
    let Zc (P : Space3) := D P * Z P
    have hD (v : InternalFibre) : Measurable (fun P => D P v) :=
      (physicalClassProjection_stronglyMeasurable (-s) odd
        (fun _ => v) stronglyMeasurable_const).measurable
    refine exists_measurable_physicalDirectionSplice (c := c) V.blocks ϑ j m hfloor s odd ha
      Xc Zc (Q s odd) (F s odd)
      (fun v => measurable_operatorFamily_apply hD (hMeas v).1)
      (fun v => measurable_operatorFamily_apply hD (hMeas v).2)
      (fun v => (hQF s odd v).1) (fun v => (hQF s odd v).2) ?_ ?_ ?_ ?_ ?_ ?_
    · intro P he
      exact ⟨by simp only [Xc, (hZero P he).1, mul_zero],
        by simp only [Zc, (hZero P he).2, mul_zero], (hSpliceZero s odd P he).2.1⟩
    · filter_upwards [hSpec] with P hp he
      exact (hp s odd).2.2.2.2.2 he
    · intro g
      filter_upwards [hXRot g, physicalDirection_ae_nonzero] with P hX hP v
      change D (spatial g P) (X (spatial g P) (representation g v)) =
        representation g (D P (X P v))
      rw [hX v]
      exact physicalClassProjection_rotation_at g hP (-s) odd (X P v)
    · intro g
      filter_upwards [hZRot g, physicalDirection_ae_nonzero] with P hZ hP v
      change D (spatial g P) (Z (spatial g P) (representation g v)) =
        representation g (D P (Z P v))
      rw [hZ v]
      exact physicalClassProjection_rotation_at g hP (-s) odd (Z P v)
    · filter_upwards [hXclass, hZclass] with P hx hz he
      exact ⟨(hx (-s) odd).2 he.1, (hz (-s) odd).2 he.1⟩
    · apply ae_of_all
      intro P _
      change D P * (D P * X P) = D P * X P ∧ D P * (D P * Z P) = D P * Z P
      have hId : D P * D P = D P := ((physicalAxialAction P).classProjection_isStarProjection (-s) odd).1.eq
      simp only [← mul_assoc, hId, and_self]
  choose L hL hCov hReturn hLZero hLSpec using hSplice
  exact ⟨hTVac, hUVac, X, Z, Q, F, L, hMeas, hProj, hXrep, hZrep, hZero, hReduce,
    hQF, hL, fun g s odd => hCov s odd g, hReturn,
    fun s odd P he => ⟨(hSpliceZero s odd P he).1, (hSpliceZero s odd P he).2.1, hLZero s odd P he⟩,
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun odd => hLSpec s odd⟩

end QG.Scalar.Scattering

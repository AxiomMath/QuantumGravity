import QG.Scalar.Scattering.Reserves.FittedReserveClassFields
import QG.Scalar.Scattering.Reserves.FittedReserveClassTransport
import QG.Scalar.Scattering.Reserves.PhysicalFibreReturningFit
import QG.Scalar.Scattering.Reserves.FourReserveReturningFit

/-! One pair of installed count fields supplies every physical axial and
parity splice. All representatives are extended by zero off eligibility. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock
open QG.Scalar.Integration (upperCountClass)
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
open private classCut_projection from QG.Scalar.Scattering.Reserves.LargeReserveInstalledFit

local notation "K" => internalFibreHilbert

private theorem exists_returningFittedReserveClassSplice
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {M : UpperMesh} (C : Blocks M) (ϑ : LogMass.Cutoff)
    (j : ℕ) (m : Option ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (X Z : Space3 → Op K)
    (hX : ∀ v, Measurable (fun P => X P v)) (hZ : ∀ v, Measurable (fun P => Z P v))
    (hZero : ∀ P : Space3, ¬eligible c M j P → X P = 0 ∧ Z P = 0)
    (hCut : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P
      IsStarProjection (X P) ∧ IsStarProjection (Z P) ∧ X P * R = R ∧ Z P * R = R)
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      conjugateInternal (X (-P)) = X P ∧ conjugateInternal (Z (-P)) = Z P)
    (hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let Kc := (physicalAxialAction P).classProjection (-s) odd
      Kc * X P = X P ∧ Kc * Z P = Z P) :
    ∃ Q F L : Space3 → Op K,
      (∀ v, Measurable (fun P => Q P v) ∧ Measurable (fun P => F P v)) ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ P : Space3, ¬eligible c M j P → Q P = 0 ∧ F P = 0 ∧ L P = 0) ∧
      (∀ᵐ P : Space3 ∂volume,
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧
        L P * Q P = F P ∧ L P * Kc = L P ∧ Kc * L P = L P ∧
        (eligible c M j P → FourReserveCellPolar (X P) (Z P)
          (fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P) (Q P) (F P) a)) := by
  have hRaw : ∃ Q F L : Space3 → Op K,
      (∀ v, Measurable (fun P => Q P v) ∧ Measurable (fun P => F P v)) ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        FourReserveCellPolar (X P) (Z P) (fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P)
            (Q P) (F P) a ∧
        (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧
        L P * Q P = F P ∧ L P * Kc = L P ∧ Kc * L P = L P) := by
    cases m with
    | none => exact exists_measured_returningFourReserveFit c M ϑ j s odd ha X Z hX hZ hCut hMate hClass
    | some m => exact exists_measured_returningLargeReserveFit C ϑ j m hfloor s odd ha X Z hX hZ hCut hMate hClass
  obtain ⟨Q, F, L, hQF, hL, hReturn, hSpec⟩ := hRaw
  let cut (Y : Space3 → Op K) (P : Space3) : Op K := if eligible c M j P then Y P else 0
  let E := {P | eligible c M j P}
  have hE : MeasurableSet E := measurableSet_eligible c M j
  have hMeas (Y : Space3 → Op K) (w : Space3 → InternalFibre)
      (hY : Measurable (fun P => Y P (w P))) : Measurable (fun P => cut Y P (w P)) := by
    have he (P : Space3) : cut Y P (w P) = E.indicator (fun P => Y P (w P)) P := by
      by_cases hP : eligible c M j P <;> simp [cut, E, hP]
    simp_rw [he]
    exact hY.indicator hE
  refine ⟨cut Q, cut F, cut L, fun v => ⟨hMeas Q (fun _ => v) (hQF v).1, hMeas F (fun _ => v) (hQF v).2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    have he (P : Space3) : (cut L P).adjoint = cut (fun P => (L P).adjoint) P := by
      by_cases hP : eligible c M j P <;> simp [cut, hP]
    refine ⟨hMeas L w (hL w hw).1, ?_⟩
    simp_rw [he]
    exact hMeas _ w (hL w hw).2
  · intro P hP v
    have hNeg : eligible c M j (-P) ↔ eligible c M j P := by
      simp only [eligible, neg_ne_zero, norm_neg]
    by_cases hp : eligible c M j P
    · simpa only [cut, ite_eq_left hp, ite_eq_left (hNeg.mpr hp)] using hReturn P hP v
    · simp only [cut, ite_eq_right hp, ite_eq_right (fun h => hp (hNeg.mp h)), zero_apply, map_zero]
  · intro P hp
    exact ⟨ite_eq_right hp, ite_eq_right hp, ite_eq_right hp⟩
  · filter_upwards [hSpec] with P hs
    dsimp only
    by_cases hp : eligible c M j P
    · obtain ⟨hPolar, hi, hf, hr, hl, hk⟩ := hs hp
      simpa only [cut, ite_eq_left hp] using ⟨hi, hf, hr, hl, hk, fun _ => hPolar⟩
    · obtain ⟨hx, hz⟩ := hZero P hp
      simp only [cut, ite_eq_right hp, hx, hz, map_zero, mul_zero, zero_mul, hp, false_implies, and_self]

set_option maxHeartbeats 900000 in
/-- Disintegrate one installed trial count decision and the corresponding
free decision, then perform the reserve splice in all their axial/parity
classes on a common conull set of physical momenta. -/
theorem exists_measured_returningFittedReserveClassFit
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
      (∀ s odd (P : Space3), P ≠ 0 → ∀ v : InternalFibre,
        L s odd (-P) (internalFibreMate v) = internalFibreMate (L s odd P v)) ∧
      (∀ s odd (P : Space3), ¬eligible c M j P → Q s odd P = 0 ∧ F s odd P = 0 ∧ L s odd P = 0) ∧
      (∀ᵐ P : Space3 ∂volume, ∀ s odd,
        let Kc := (physicalAxialAction P).classProjection (-s) odd
        let Xc := Kc * X P
        let Zc := Kc * Z P
        (L s odd P).adjoint * L s odd P = Xc ∧ L s odd P * (L s odd P).adjoint = Zc ∧
        L s odd P * Q s odd P = F s odd P ∧ L s odd P * Kc = L s odd P ∧ Kc * L s odd P = L s odd P ∧
        (eligible c M j P → FourReserveCellPolar Xc Zc
          (fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P) (Q s odd P) (F s odd P) a)) := by
  dsimp only
  let : TopologicalSpace.SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  obtain ⟨hTVac, hUVac, X, Z, hMeas, hProj, hXrep, hZrep, hZero⟩ :=
    exists_fittedReserveCountFields d V A J hOutside hSpatial j m hFitted hCount
  have hCarrier := fittedProjection_equivariant d V A
  have hOccup := upperCountClass_spatiallyEquivariant x V.blocks j m
  have hFree := fittedFreeCountCell_spatiallyEquivariant d V A j m
  have hXclass := ae_installedFibre_class_symmetry x _ hTVac X hXrep
    (fun v => (hMeas v).1.stronglyMeasurable)
    (fun g => ((hCarrier.2.1 _ (physicalRotationLorentz_rest g)).mul_left
      (hOccup.2.1 _ (physicalRotationLorentz_rest g))).mul_left (hRot g))
    ((hCarrier.2.2.1.mul_left hOccup.2.2.1).mul_left hSign)
    (fun v => by
      change fittedProjection d V A (upperCountClass x V.blocks j m
        (fittedCell J M j (x.θ.boundary.symmetry.mate v))) = _
      rw [hMate v, hOccup.2.2.2, hCarrier.2.2.2]
      rfl)
  have hZclass := ae_installedFibre_class_symmetry x _ hUVac Z hZrep
    (fun v => (hMeas v).2.stronglyMeasurable)
    (fun g => hFree.2.1 _ (physicalRotationLorentz_rest g)) hFree.2.2.1 hFree.2.2.2
  have hReduce : ∀ᵐ P : Space3 ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      Commute D (X P) ∧ Commute D (Z P) :=
    (hXclass.and hZclass).mono fun _ h s odd => ⟨(h.1 (-s) odd).1, (h.2 (-s) odd).1⟩
  have hR := ae_fittedReserveClassSpanProjection_fixed d V A J hOutside hA hFloor hSoft hStage hSlow
    j m hj hm hfloor X Z hTVac hUVac hXrep hZrep
  let Kc (s : ℤ) (odd : Bool) (P : Space3) := (physicalAxialAction P).classProjection (-s) odd
  have hKp (s : ℤ) (odd : Bool) (P : Space3) : IsStarProjection (Kc s odd P) :=
    (physicalAxialAction P).classProjection_isStarProjection (-s) odd
  have hSplice (s : ℤ) (odd : Bool) := by
    let D := Kc s odd
    let Xc (P : Space3) := D P * X P
    let Zc (P : Space3) := D P * Z P
    have hD (v : InternalFibre) : Measurable (fun P => D P v) :=
      (physicalClassProjection_stronglyMeasurable (-s) odd (fun _ => v) stronglyMeasurable_const).measurable
    have hXc (v : InternalFibre) : Measurable (fun P => Xc P v) :=
      measurable_operatorFamily_apply hD (hMeas v).1
    have hZc (v : InternalFibre) : Measurable (fun P => Zc P v) :=
      measurable_operatorFamily_apply hD (hMeas v).2
    have hCut : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let R := fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P
        IsStarProjection (Xc P) ∧ IsStarProjection (Zc P) ∧ Xc P * R = R ∧ Zc P * R = R := by
      filter_upwards [hProj, hReduce, hR] with P hp hc hr he
      let R := fittedReserveClassSpanProjection (c := c) V.blocks ϑ j m s odd P
      obtain ⟨hx, hz, hd⟩ := hr he s odd
      refine ⟨classCut_projection _ _ hp.1 (hKp s odd P) (hc s odd).1,
        classCut_projection _ _ hp.2 (hKp s odd P) (hc s odd).2, ?_, ?_⟩
      · change (D P * X P) * R = R
        rw [mul_assoc, hx, hd]
      · change (D P * Z P) * R = R
        rw [mul_assoc, hz, hd]
    have hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P → D P * Xc P = Xc P ∧ D P * Zc P = Zc P :=
      ae_of_all _ fun P _ => by
        change D P * (D P * X P) = D P * X P ∧ D P * (D P * Z P) = D P * Z P
        have hId : D P * D P = D P := (hKp s odd P).1.eq
        simp only [← mul_assoc, hId, and_self]
    exact exists_returningFittedReserveClassSplice V.blocks ϑ j m hfloor s odd ha Xc Zc hXc hZc
      (fun P he => by simp only [Xc, Zc, (hZero P he).1, (hZero P he).2, mul_zero, and_self]) hCut
      ((hXclass.and hZclass).mono fun _ h he => ⟨(h.1 (-s) odd).2 he.1, (h.2 (-s) odd).2 he.1⟩) hClass
  choose Q F L hQF hL hReturn hSpliceZero hSpec using hSplice
  exact ⟨hTVac, hUVac, X, Z, Q, F, L, hMeas, hProj, hXrep, hZrep, hZero, hReduce,
    fun s odd v => hQF s odd v, hL, hReturn, hSpliceZero,
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun odd => hSpec s odd⟩

end QG.Scalar.Scattering

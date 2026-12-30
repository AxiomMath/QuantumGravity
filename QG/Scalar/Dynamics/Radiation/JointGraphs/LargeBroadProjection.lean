import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularWeight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

/-! Annular number compression for the projected shell and its half-count weight. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private countDiagonal_commute from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- Active-annulus compression on the input commutes with the physical
symmetry projection and the two energy averages. -/
theorem broad_projectedShell_compression {H : Hilbert} (S : Sectors H)
    (ħ wE wSq s ℓ : ℝ) (U : Op H) (a : ℝ) :
    let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
    (wickVertexDyadic_projectedShell S ħ wE wSq U).comp (N.P (Iic a)) =
      wickVertexDyadic_projectedShell S ħ wE wSq (U.comp (N.P (Iic a))) := by
  intro N
  let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
    (wickVertexDyadic_annulus_measurable s ℓ)
  let P := N.P (Iic a)
  have hRadial (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      A.value n k ∈ Iic a ↔ A.value n l ∈ Iic a := by
    have hCount : A.value n k = A.value n l := by
      simp only [A, relativeEntry_countBandNumber]
      apply Finset.sum_congr rfl
      intro i _
      have hMem : k i ∈ wickVertexDyadic_annulus s ℓ ↔ l i ∈ wickVertexDyadic_annulus s ℓ := by
        simp only [wickVertexDyadic_annulus, mem_ofPred_eq, h i]
      by_cases hk : k i ∈ wickVertexDyadic_annulus s ℓ
      · rw [ite_eq_left hk, ite_eq_left (hMem.mp hk)]
      · rw [ite_eq_right hk, ite_eq_right (fun hl => hk (hMem.mpr hl))]
    rw [hCount]
  have hUnit : (A.spectral S).P univ = ContinuousLinearMap.id ℂ H.E := (A.spectral S).unit
  have hSym : (wickVertexDyadic_physicalSymmetry S U).comp P =
      wickVertexDyadic_physicalSymmetry S (U.comp P) := by
    have h := wickVertexDyadic_physicalSymmetry_compression S A A
      (p := univ) MeasurableSet.univ (q := Iic a) measurableSet_Iic
      (fun _ _ _ _ => by simp) hRadial U
    simpa only [hUnit, ContinuousLinearMap.id_comp] using h
  have hEnergy (t : ℝ) (n : ℕ) (v : H.E) :
      ∀ᵐ k ∂volume, S.wave n ((S.fock ħ).energy.bounded (wave t) v) k =
        wave t (freeTotal ħ k).1 • S.wave n v k := by
    change ∀ᵐ k ∂volume,
      S.wave n ((marginal (S.fock ħ).charge measurable_fst).spectral.bounded (wave t) v) k = _
    rw [marginalBounded (S.fock ħ).charge measurable_fst (waveBB t)]
    exact S.charge_bounded (hbar := ħ)
      ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n v
  have hPhaseE := countDiagonal_commute S A (measurableSet_Iic (a := a)) hEnergy
  have hPhaseSq := countDiagonal_commute S A (measurableSet_Iic (a := a))
    (fun t n v => (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) n v)
  have hAverage (F : Spectrum H) (w : ℝ) (T : Op H)
      (hPhase : ∀ t v, P (F.bounded (wave t) v) = F.bounded (wave t) (P v)) :
      (relativeEntry_countAverage F w T wickVertexPlateauWindow_integrable).comp P =
        relativeEntry_countAverage F w (T.comp P) wickVertexPlateauWindow_integrable := by
    simpa only [ContinuousLinearMap.id_comp] using relativeEntry_countAverage_compression F w
      (ContinuousLinearMap.id ℂ H.E) P T wickVertexPlateauWindow_integrable (fun _ _ => rfl) hPhase
  change (wickVertexDyadic_projectedShell S ħ wE wSq U).comp P =
    wickVertexDyadic_projectedShell S ħ wE wSq (U.comp P)
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  rw [hAverage _ _ _ hPhaseSq, hAverage _ _ _ hPhaseE, hSym]

/-- On a column with capped active count, the energy clip has annular
half-count norm at most the square root of that cap times the original norm. -/
theorem broad_annular_mass {H : Hilbert} (S : Sectors H) {ħ s ℓ D a : ℝ}
    (hħ : 0 < ħ) (hs : 0 < s) (hℓ : 0 < ℓ) (ha : 0 ≤ a) (v : H.E) :
    let h := wickVertexDyadic_annulus_measurable s ℓ
    let N := (relativeEntry_countBandNumber _ h).spectral S
    N.P (Iic a) v = v →
      Real.sqrt (wickVertexDyadic_annularMass S h ((S.fock ħ).energy.P (Iic D) v)) ≤
        Real.sqrt a * ‖v‖ := by
  intro h N hv
  let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ) h
  let E := (S.fock ħ).energy
  let Q := E.P (Iic D)
  let e := ħ/(24*s*ℓ)
  have he : 0 < e := by dsimp [e]; positivity
  have hAnn (k : Space3) (hk : k ∈ wickVertexDyadic_annulus s ℓ) : e ≤ ħ * ‖k‖ := by
    rw [show e = ħ*(1/(24*s*ℓ)) by unfold e; ring]
    exact mul_le_mul_of_nonneg_left hk.1 hħ.le
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  have hf : IsBoundedBorel f := wickVertexDyadic_annularWeightSymbol_borel _
  have hCount : N.P (Iic a) (Q v) = Q v := by
    have hc := DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S A (ShellObservable.charge ħ)
      (measurableSet_Iic (a := a)) (measurable_fst (measurableSet_Iic (a := D)))) v
    change N.P (Iic a) (Q v) = Q (N.P (Iic a) v) at hc
    rw [hc, hv]
  have hEnergyNorm : ‖Q v‖ ≤ ‖v‖ := by
    have hNorm := boundedNorm E (indBB (measurableSet_Iic (a := D))) zero_le_one
      (fun x => by by_cases hx : x ∈ Iic D <;> simp [ind, hx])
    rw [boundedInd E measurableSet_Iic] at hNorm
    simpa only [one_mul] using Q.le_of_opNorm_le hNorm v
  have hBound (x : ℝ) : ‖(f * ind (Iic a)) x‖ ≤ Real.sqrt a := by
    by_cases hx : x ∈ Iic a
    · have hx' : x ≤ a := hx
      rw [Pi.mul_apply, ind, indicator_of_mem hx, Pi.one_apply, mul_one]
      have hMax : max 0 x ≤ a := max_le ha hx'
      change ‖(Real.sqrt (min (D/e) (max 0 x)) : ℂ)‖ ≤ Real.sqrt a
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((min_le_right _ _).trans hMax)
    · rw [Pi.mul_apply, ind, indicator_of_notMem hx, mul_zero, norm_zero]
      exact Real.sqrt_nonneg _
  have hOp := boundedNorm N (bbMul hf (indBB measurableSet_Iic)) (Real.sqrt_nonneg a) hBound
  change Real.sqrt (wickVertexDyadic_annularMass S h (Q v)) ≤ _
  calc
    _ = ‖N.bounded f (Q v)‖ := (wickVertexDyadic_annularWeight_norm S hħ.le he h hAnn v).symm
    _ = ‖N.bounded (f * ind (Iic a)) (Q v)‖ := by
      rw [← boundedMul N hf (indBB measurableSet_Iic), boundedInd N measurableSet_Iic, hCount]
    _ ≤ Real.sqrt a * ‖Q v‖ := (N.bounded _).le_of_opNorm_le hOp _
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergyNorm (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Radiation

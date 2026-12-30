import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleIndexedWord
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFullTensor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPhysicalPlane

/-! Cartesian matrices of finite product kernels on the physical Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private castModes castModes_preserving from QG.Boson.Removal.Pair.Lift
open private countNumberSector countNumberSector_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private wickSectorInner_integral from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPhysicalPlane
open private middle_contract_cast from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleIndexedWord
open private middle_rankOne_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)
  {H : Hilbert} (S : Sectors H) (he : ∀ j a, Amplitude (e j a))

private theorem indexedRemoval_other (m n : ℕ) (hn : n ≠ m) (r : ℝ)
    (A : List (Σ j, I j)) (u : H.E) :
    S.wave n ((responseCalibrationIndexedCreateWord S e he m r A).adjoint u) =ᵐ[volume] 0 := by
  induction A generalizing u with
  | nil =>
    rw [responseCalibrationIndexedCreateWord, countNumberSector_adjoint]
    exact ((ShellObservable.number).spectral_event S {(m : ℝ)}
      (measurableSet_singleton _) n u).mono fun q hq => hq.trans (by
        simp [ShellObservable.number, hn])
  | cons a as ih =>
    simp only [responseCalibrationIndexedCreateWord, ContinuousLinearMap.adjoint_comp,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply]
    exact ih _

/-- The physical joint mode probe ordered by the row's slot map. -/
def responseCalibrationIndexedModeProbe {k : ℕ} (r : ℝ) (P : Fin k → Σ j, I j) : Modes k → ℂ :=
  responseCalibrationIndexedProbe e r (List.ofFn P) ∘ castModes (List.length_ofFn (f := P)).symm

include he in
private theorem indexedModeProbe_memLp {k : ℕ} (r : ℝ) (P : Fin k → Σ j, I j) :
    MemLp (responseCalibrationIndexedModeProbe e r P) 2 (dm k) :=
  (responseCalibration_indexedProbe_memLp e he r (List.ofFn P)).comp_measurePreserving
    (castModes_preserving (List.length_ofFn (f := P)).symm)

private theorem indexedModeProbe_wave {k : ℕ} (r : ℝ) (P : Fin k → Σ j, I j) (m : ℕ) (u : H.E) :
    S.wave m ((responseCalibrationIndexedCreateWord S e he m r (List.ofFn P)).adjoint u) =ᵐ[volume]
      relativeEntry_countContract (responseCalibrationIndexedModeProbe e r P) (S.wave (k+m) u) := by
  unfold responseCalibrationIndexedModeProbe
  rw [middle_contract_cast]
  exact responseCalibration_indexedRemoval_wave e S he r (List.ofFn P) m u

/-- The Cartesian product coefficient on the original shared spectator
is the inner product of the actual two divided indexed removals. -/
theorem responseCalibration_middle_rankOne_wick {k l : ℕ} (m : ℕ) (r : ℝ)
    (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) (x y : H.E) :
    let F := responseCalibrationIndexedModeProbe e r Q
    let G := responseCalibrationIndexedModeProbe e r P
    (∫ z : (Modes l × Modes k) × Modes m,
      (conj (F z.1.1) * G z.1.2) * conj (raw (S.wave (l+m) y) z.1.1 z.2) *
        raw (S.wave (k+m) x) z.1.2 z.2 ∂((dm l).prod (dm k)).prod (dm m)) =
      ⟪(responseCalibrationIndexedCreateWord S e he m r (List.ofFn Q)).adjoint y,
        (responseCalibrationIndexedCreateWord S e he m r (List.ofFn P)).adjoint x⟫_ℂ := by
  intro F G
  let Y := (responseCalibrationIndexedCreateWord S e he m r (List.ofFn Q)).adjoint y
  let X := (responseCalibrationIndexedCreateWord S e he m r (List.ofFn P)).adjoint x
  have hRank := responseCalibration_middle_rankOne
    (count_raw_memLp (d := l) (n := m) (S.valid (l+m) y))
    (count_raw_memLp (d := k) (n := m) (S.valid (k+m) x))
    (indexedModeProbe_memLp e he r Q).star (indexedModeProbe_memLp e he r P).star
  simp only [Pi.star_apply, Complex.star_def, RCLike.conj_conj] at hRank
  rw [hRank]
  have hInner : ⟪Y,X⟫_ℂ = sectorInner (S.wave m Y) (S.wave m X) := by
    rw [← (S.inner _ _).tsum_eq, tsum_eq_single m]
    intro n hn
    rw [sectorInner_congr (indexedRemoval_other e S he m n hn r (List.ofFn Q) y) (EventuallyEq.refl _ _)]
    simp [sectorInner]
  rw [hInner, wickSectorInner_integral (S.valid _ _) (S.valid _ _)]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))).ae (indexedModeProbe_wave e S he r Q m y),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell m)))
      (ν := (Measure.count : Measure (Spins m)))).ae (indexedModeProbe_wave e S he r P m x)] with z hQ hP
  have hY : S.wave m Y z.1 z.2 = relativeEntry_countContract F (S.wave (l+m) y) z.1 z.2 :=
    congrFun hQ z.2
  have hX : S.wave m X z.1 z.2 = relativeEntry_countContract G (S.wave (k+m) x) z.1 z.2 :=
    congrFun hP z.2
  rw [hY, hX]
  rfl

end QG.Scalar.Fields

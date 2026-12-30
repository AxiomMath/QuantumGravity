import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickMatrix
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProjection

/-! Expand the physical Wick matrix using the projected Cartesian coefficient. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private indexedModeProbe_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickMatrix
open private middle_rankOne_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)
  (he : ∀ j a, Amplitude (e j a)) {k l : ℕ}

/-- The Cartesian coefficient for one pair of divided removal words. -/
def responseCalibrationWickKernel (r : ℝ) (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) :
    Lp ℂ 2 ((dm l).prod (dm k)) :=
  let F := responseCalibrationIndexedModeProbe e r Q
  let G := responseCalibrationIndexedModeProbe e r P
  let hF : MemLp (fun z => conj (F z)) 2 (dm l) := (indexedModeProbe_memLp e he r Q).star
  let hG : MemLp (fun z => conj (G z)) 2 (dm k) := (indexedModeProbe_memLp e he r P).star
  (middle_rankOne_memLp hF hG).toLp (fun z => conj (F z.1) * conj (conj (G z.2)))

variable {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)

private def wickMiddleFunctional : Lp ℂ 2 ((dm l).prod (dm k)) →L[ℂ] ℂ :=
  responseCalibration_middleFunctional
    (count_raw_memLp (d := l) (n := m) (S.valid (l+m) y))
    (count_raw_memLp (d := k) (n := m) (S.valid (k+m) x))

theorem responseCalibration_wickMiddleFunctional_apply {K : Modes l × Modes k → ℂ}
    (hK : MemLp K 2 ((dm l).prod (dm k))) :
    wickMiddleFunctional S m x y (hK.toLp K) =
      ∫ z : (Modes l × Modes k) × Modes m,
        K z.1 * conj (raw (S.wave (l+m) y) z.1.1 z.2) * raw (S.wave (k+m) x) z.1.2 z.2
          ∂((dm l).prod (dm k)).prod (dm m) :=
  responseCalibration_middleFunctional_apply _ _ hK

theorem responseCalibration_wickMiddleFunctional_rankOne
    (r : ℝ) (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) :
    wickMiddleFunctional S m x y (responseCalibrationWickKernel e he r P Q) =
      ⟪(responseCalibrationIndexedCreateWord S e he m r (List.ofFn Q)).adjoint y,
        (responseCalibrationIndexedCreateWord S e he m r (List.ofFn P)).adjoint x⟫_ℂ := by
  unfold responseCalibrationWickKernel
  rw [responseCalibration_wickMiddleFunctional_apply]
  simp only [RCLike.conj_conj]
  exact responseCalibration_middle_rankOne_wick e S he m r P Q x y

/-- A limit of divided rank-one coefficients gives the literal Wick
series, including when the limit is obtained by projection. -/
theorem responseCalibration_wickMiddleFunctional_hasSum (r : ℝ)
    (P : Fin k → J) (Q : Fin l → J)
    (coef : (∀ t, I (Q t)) × (∀ t, I (P t)) → ℂ)
    {K : Lp ℂ 2 ((dm l).prod (dm k))}
    (h : HasSum (fun w => coef w • responseCalibrationWickKernel e he r
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)) K) :
    HasSum (responseCalibrationIndexedWickTerm S e he P Q m r coef x y)
      (wickMiddleFunctional S m x y K) := by
  have hImage := (wickMiddleFunctional S m x y).hasSum h
  refine hImage.congr_fun (fun w => ?_)
  rw [map_smul, smul_eq_mul, responseCalibration_wickMiddleFunctional_rankOne]
  rfl

end QG.Scalar.Fields

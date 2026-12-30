import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRemoval
import QG.Boson.Removal.Linear

/-! Exact wave of each original indexed divided removal word. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private castModes castModes_preserving from QG.Boson.Removal.Pair.Lift
open private wickWave_cast from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPairProfile
open private dm_zero_probability from QG.Boson.Removal.Linear
open private countNumberSector countNumberSector_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)

/-- The ordered product of the literal divided one-mode probes. -/
def responseCalibrationIndexedProbe (r : ℝ) : (A : List (Σ j, I j)) → Modes A.length → ℂ
  | [] => fun _ => 1
  | a :: as =>
    responseCalibration_joinedProbe
      (fun z => ((r⁻¹ : ℝ) : ℂ) * relativeEntry_countProbe (e a.1 a.2) 0 z)
      (responseCalibrationIndexedProbe r as) ∘ castModes (Nat.add_comm as.length 1)

theorem responseCalibration_indexedProbe_memLp (he : ∀ j a, Amplitude (e j a)) (r : ℝ)
    (A : List (Σ j, I j)) : MemLp (responseCalibrationIndexedProbe e r A) 2 (dm A.length) := by
  induction A with
  | nil =>
    let _ := dm_zero_probability
    exact memLp_const 1
  | cons a as ih =>
    have h := responseCalibration_joinedProbe_memLp
      ((relativeEntry_countProbe_memLp (he a.1 a.2) 0).const_mul ((r⁻¹ : ℝ) : ℂ)) ih
    exact h.comp_measurePreserving (castModes_preserving (Nat.add_comm as.length 1))

private theorem middle_contract_cast {H : Hilbert} (S : Sectors H) {d k : ℕ} (h : d = k)
    (m : ℕ) (f : Modes k → ℂ) (u : H.E) :
    relativeEntry_countContract (f ∘ castModes h) (S.wave (d+m) u) =
      relativeEntry_countContract f (S.wave (k+m) u) := by
  subst k
  rfl

private theorem middle_contract_zero {H : Hilbert} (S : Sectors H) (m : ℕ) (u : H.E) :
    relativeEntry_countContract (fun _ : Modes 0 => 1) (S.wave (0+m) u) = S.wave m u := by
  let _ := dm_zero_probability
  funext q s
  have hraw (a : Modes 0) : raw (S.wave (0+m) u) a (q,s) = S.wave m u q s := by
    rw [raw, show ((0+m).factorial : ℝ) / m.factorial = 1 from by simp [Nat.factorial_ne_zero],
      Real.sqrt_one, Complex.ofReal_one, one_mul]
    simpa only [Removal.join, Fin.append_left_nil _ _ rfl] using
      wickWave_cast S (Nat.zero_add m) u q s
  simp [relativeEntry_countContract, hraw]

private theorem middle_annihilation_mul {H : Hilbert} (S : Sectors H) (n : ℕ)
    {f : Modes 1 → ℂ} (hf : MemLp f 2 (dm 1)) (z : ℂ) (u : H.E) :
    relativeEntry_countAnnihilation S n (hf.const_mul z) u =
      z • relativeEntry_countAnnihilation S n hf u := by
  apply S.ext
  intro m
  by_cases h : m = n
  · subst m
    filter_upwards [relativeEntry_countAnnihilation_wave S n (hf.const_mul z) u,
      relativeEntry_countAnnihilation_wave S n hf u,
      S.wave_smul n z (relativeEntry_countAnnihilation S n hf u)] with q h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    funext s
    simp only [relativeEntry_countContract, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  · filter_upwards [countAnnihilation_other S n m h (hf.const_mul z) u,
      countAnnihilation_other S n m h hf u,
      S.wave_smul m z (relativeEntry_countAnnihilation S n hf u)] with q h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp

set_option maxHeartbeats 600000 in
/-- The divided creator word's adjoint removes the ordered product
kernel and leaves precisely the original spectator sector. -/
theorem responseCalibration_indexedRemoval_wave {H : Hilbert} (S : Sectors H)
    (he : ∀ j a, Amplitude (e j a)) (r : ℝ) (A : List (Σ j, I j)) (m : ℕ) (u : H.E) :
    S.wave m ((responseCalibrationIndexedCreateWord S e he m r A).adjoint u) =ᵐ[volume]
      relativeEntry_countContract (responseCalibrationIndexedProbe e r A) (S.wave (A.length+m) u) := by
  induction A generalizing u with
  | nil =>
    rw [responseCalibrationIndexedCreateWord, countNumberSector_adjoint]
    change S.wave m (countNumberSector S m u) =ᵐ[volume]
      relativeEntry_countContract (fun _ : Modes 0 => 1) (S.wave (0+m) u)
    rw [middle_contract_zero]
    exact ((ShellObservable.number).spectral_event S {(m : ℝ)}
      (measurableSet_singleton _) m u).mono fun q hq => hq.trans (by simp [ShellObservable.number])
  | cons a as ih =>
    let f := relativeEntry_countProbe (e a.1 a.2) 0
    let hf : MemLp f 2 (dm 1) := relativeEntry_countProbe_memLp (he a.1 a.2) 0
    let z : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have hstep : ((responseCalibrationIndexedCreateWord S e he m r (a :: as)).adjoint) u =
        (responseCalibrationIndexedCreateWord S e he m r as).adjoint
          (relativeEntry_countAnnihilation S (as.length+m) (hf.const_mul z) u) := by
      simp only [responseCalibrationIndexedCreateWord, ContinuousLinearMap.adjoint_comp,
        map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply, smul_apply]
      rw [middle_annihilation_mul S _ hf z u]
      simp only [Nat.add_comm m as.length, z, map_smul, RingHom.id_apply]
    rw [hstep]
    refine (ih _).trans ?_
    have hAppend := responseCalibration_countContract_append S as.length m (hf.const_mul z)
      (responseCalibration_indexedProbe_memLp e he r as) u
    change _ =ᵐ[volume] relativeEntry_countContract
      (responseCalibration_joinedProbe (fun p => z * f p) (responseCalibrationIndexedProbe e r as) ∘
        castModes (Nat.add_comm as.length 1)) (S.wave ((as.length+1)+m) u)
    rw [middle_contract_cast]
    exact hAppend

end QG.Scalar.Fields

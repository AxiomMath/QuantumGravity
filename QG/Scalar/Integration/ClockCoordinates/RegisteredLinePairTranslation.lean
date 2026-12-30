import QG.Scalar.Geometry.CalibrationNative.NativeCountPairInstalled
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Translation covariance of the physical two-leg analysis on its original Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson Removal Recognition
open Fields (RegularCutPairAnalysis regularPairProbe)
open Geometry.NativeCountPair (CountPairRealizes spatialTranslation)
open private regularPairProbe_translate from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
open private regularPairContract_ae from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract

set_option autoImplicit false

private theorem spatial_character_sum {hbar : ℝ} (hh : 0 < hbar) (Y : Space3)
    {n : ℕ} (q : Shell n) :
    character hbar (0, Y) (freeTotal hbar q) = cis (-⟪∑ i, q i, Y⟫_ℝ) := by
  have hSpace : (freeTotal hbar q).2 = hbar • ∑ i, q i := by
    rw [freeTotal_space, Finset.smul_sum]
  simp only [character, cis, zero_mul, zero_sub, hSpace, real_inner_smul_right, neg_div,
    mul_div_cancel_left₀ _ hh.ne']
  rw [real_inner_comm Y]

private theorem probe_character {hbar : ℝ} (hh : 0 < hbar) (f g : Amp)
    (y Y : Space3) {n : ℕ} (a : Modes 2) (q : Shell n) (p : Spins n) :
    regularPairProbe (DS.translate (-y) f) (DS.translate (-y) g) a *
        character hbar (0, Y) (freeTotal hbar (Removal.join a (q, p)).1) =
      character hbar (0, Y) (freeTotal hbar q) *
        regularPairProbe (DS.translate (-(y + Y)) f) (DS.translate (-(y + Y)) g) a := by
  have hSum : (∑ i, (Removal.join a (q, p)).1 i) = a.1 0 + a.1 1 + ∑ i, q i := by
    simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_two]
  rw [regularPairProbe_translate f g a y, regularPairProbe_translate f g a (y + Y)]
  simp only [spatial_character_sum hh, hSum, inner_add_left,
    inner_add_right, neg_add, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Translating the input shifts the spatial argument of the transported
pair analysis. The two removed momenta shift the probes, and the surviving
momenta acquire the spatial translation on the output. -/
theorem linePair_translation {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : 0 < hbar)
    (T : Op H) {r : ℝ} {ι : Type*} {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes S T r probe A) (Y : Space3)
    (hT : ∀ v, T (spatialTranslation S hbar Y v) = spatialTranslation S hbar Y (T v))
    (i k : ι) (v : H.E) :
    ∀ᵐ y : Space3 ∂volume,
      spatialTranslation S hbar y (A i k (spatialTranslation S hbar Y v) y) =
        spatialTranslation S hbar (y + Y) (A i k v (y + Y)) := by
  have hWave (z : Space3) (w : H.E) (n : ℕ) :
      S.wave n (spatialTranslation S hbar z w) =ᵐ[volume]
        fun q => character hbar (0, z) (freeTotal hbar q) • S.wave n w q :=
    S.charge_bounded (charBB hbar (0, z)) n w
  have hShift := (measurePreserving_add_right (volume : Measure Space3) Y).quasiMeasurePreserving.ae
    (hA i k v)
  filter_upwards [hA i k (spatialTranslation S hbar Y v), hShift] with y hy hy'
  apply S.ext
  intro n
  have hIn : S.wave (2 + n) (T (spatialTranslation S hbar Y v)) =ᵐ[volume]
      fun q => character hbar (0, Y) (freeTotal hbar q) • S.wave (2 + n) (T v) q := by
    rw [hT]
    exact hWave Y (T v) (2 + n)
  have hRows := regularPairContract_ae (n := n) (P := fun a x =>
    raw (S.wave (2 + n) (T (spatialTranslation S hbar Y v))) a x =
      character hbar (0, Y) (freeTotal hbar (Removal.join a x).1) *
        raw (S.wave (2 + n) (T v)) a x) (by
    filter_upwards [ae_join (d := 2) (n := n) hIn] with z hz
    simp only [raw, hz, Pi.smul_apply, smul_eq_mul]
    ring)
  filter_upwards [hy n, hy' n, hRows, hWave y (A i k (spatialTranslation S hbar Y v) y) n,
    hWave (y + Y) (A i k v (y + Y)) n] with q hInPair hOutPair hRow hLeft hRight
  rw [hLeft, hRight, hInPair, hOutPair]
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  have hAdd := congrFun (charAdd hbar (0, y) (0, Y)) (freeTotal hbar q)
  rw [show ((0, y) : Four) + (0, Y) = (0, y + Y) from Prod.ext (zero_add _) rfl,
    Pi.mul_apply] at hAdd
  rw [← mul_div_assoc, ← mul_div_assoc, hAdd, mul_assoc]
  refine congrArg (fun z : ℂ => character hbar (0, y) (freeTotal hbar q) * z / (r : ℂ) ^ 2) ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hRow p] with a ha
  rw [ha, ← mul_assoc, probe_character hh, mul_assoc]

end QG.Scalar.Integration.RegisteredClockBlocks

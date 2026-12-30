import QG.Scalar.Geometry.CalibrationNative.NativeCountPairSpatial
import QG.Scalar.Geometry.CalibrationNative.NativePairCoherent
import QG.Boson.WhiteActions

/-! The original total-number cutoff shifts by two in the translated coherent pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.NativeCountPair

open ScalarModel BH Boson Recognition QG.Spectral Removal QG.Scalar.Fields
open NativePairCoherent
open private translate_eq_spaceAmp from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

variable {H : Hilbert} (S : Sectors H) (hbar : ℝ)

def countCap (b : ℝ) : Op H :=
  (S.fock hbar).number.P (Iic b)

theorem countCap_wave (b : ℝ) (v : H.E) (n : ℕ) :
    S.wave n (countCap S hbar b v) =ᵐ[volume]
      fun q => if (n : ℝ) ≤ b then S.wave n v q else 0 :=
  (S.fock hbar).count (Iic b) measurableSet_Iic n v

theorem countCap_supp (b : ℝ) (v : H.E) (n : ℕ) (hn : b < n) :
    S.wave n (countCap S hbar b v) =ᵐ[volume] 0 := by
  filter_upwards [countCap_wave S hbar b v n] with q hq
  simpa only [ite_eq_right (not_le.mpr hn), Pi.zero_apply] using hq

theorem countCap_norm (b : ℝ) : ‖countCap S hbar b‖ ≤ 1 := by
  rw [countCap, ← boundedInd (S.fock hbar).number measurableSet_Iic]
  exact boundedNorm (S.fock hbar).number (indBB measurableSet_Iic) zero_le_one
    (fun x => by by_cases h : x ∈ Iic b <;> simp [ind, h])

def spatialTranslation (y : Space3) : Unitary H H :=
  translations (S.fock hbar).charge hbar (0, y)

theorem spatialTranslation_cont (v : H.E) :
    Continuous (fun y => spatialTranslation S hbar y v) :=
  (translations_strong (hbar := hbar) (S.fock hbar).charge v).comp (by fun_prop)

theorem spatialTranslation_exp (hh : 0 < hbar) (y : Space3) {z : Amp}
    (hz : Amplitude z) :
    spatialTranslation S hbar y (S.expVec z) = S.expVec (DS.translate y z) := by
  rw [translate_eq_spaceAmp]
  exact S.onSpace hh y hz

theorem spatialTranslation_countCap (y : Space3) (b : ℝ) (v : H.E) :
    spatialTranslation S hbar y (countCap S hbar b v) =
      countCap S hbar b (spatialTranslation S hbar y v) := by
  apply S.ext
  intro n
  filter_upwards [S.charge_bounded (charBB hbar (0, y)) n (countCap S hbar b v),
    S.charge_bounded (charBB hbar (0, y)) n v,
    countCap_wave S hbar b v n,
    countCap_wave S hbar b (spatialTranslation S hbar y v) n]
    with q ha hb hc hd
  change S.wave n (spatialTranslation S hbar y (countCap S hbar b v)) q = _ at ha
  change S.wave n (spatialTranslation S hbar y v) q = _ at hb
  rw [ha, hd, hb, hc]
  split_ifs <;> simp

private theorem countCap_exp_wave (b : ℝ) (z : Amp) (n : ℕ) :
    S.wave n (countCap S hbar b (S.expVec z)) =ᵐ[volume]
      (if (n : ℝ) ≤ b then (1 : ℂ) else 0) • S.wave n (S.expVec z) := by
  filter_upwards [countCap_wave S hbar b (S.expVec z) n] with q hq
  rw [hq, Pi.smul_apply]
  split_ifs <;> simp

/-- The post-removal cap is exactly two occupations lower. The forward spatial
unitary moves the remaining coherent column before it meets the middle. -/
theorem countPair_translated_coherent {ι : Type*} {probe : ι → Amp}
    (hp : ∀ i, Amplitude (probe i)) {b r : ℝ} {A : RegularCutPairAnalysis H ι}
    (hA : CountPairRealizes S (countCap S hbar b) r probe A)
    (hh : 0 < hbar) (i k : ι) {z : Amp} (hz : Amplitude z) :
    ∀ᵐ y : Space3 ∂volume,
      spatialTranslation S hbar y (A i k (S.expVec z) y) =
        ((pairAmp (probe i) (DS.translate y z) * pairAmp (probe k) (DS.translate y z)) /
          ((r : ℂ) ^ 2)) • countCap S hbar (b - 2) (S.expVec (DS.translate y z)) := by
  filter_upwards [hA i k (S.expVec z)] with y hy
  let a := (pairAmp (probe i) (DS.translate y z) * pairAmp (probe k) (DS.translate y z)) /
    ((r : ℂ) ^ 2)
  have hPair : A i k (S.expVec z) y = a • countCap S hbar (b - 2) (S.expVec z) := by
    apply S.ext
    intro n
    let t (m : ℕ) := if (m : ℝ) ≤ b then (1 : ℂ) else 0
    have hShift : t (2+n) = if (n : ℝ) ≤ b - 2 then (1 : ℂ) else 0 := by
      have he : ((2 + n : ℕ) : ℝ) ≤ b ↔ (n : ℝ) ≤ b - 2 := by rw [Nat.cast_add, Nat.cast_ofNat, le_sub_iff_add_le, add_comm (2 : ℝ)]
      simp only [t, he]
    have hKernel := pairCutoff_coherent_wave S (translate_valid (-y) (hp i))
      (translate_valid (-y) (hp k)) hz (countCap S hbar b) t (countCap_exp_wave S hbar b z) n
    filter_upwards [hy n, hKernel, S.wave_smul n a (countCap S hbar (b - 2) (S.expVec z)),
      countCap_exp_wave S hbar (b - 2) z n, S.exponential hz n] with q hq hK hs hc he
    rw [hs, hq]
    funext p
    change (_ : ℂ) = a * S.wave n (countCap S hbar (b - 2) (S.expVec z)) q p
    have hc' : S.wave n (countCap S hbar (b - 2) (S.expVec z)) q p =
        (if (n : ℝ) ≤ b - 2 then (1 : ℂ) else 0) * S.wave n (S.expVec z) q p :=
      congrFun hc p
    rw [hc', congrFun he p, hK p, hShift, pairAmp_translate_probe, pairAmp_translate_probe]
    dsimp only [a]
    ring
  rw [hPair, map_smul, spatialTranslation_countCap, spatialTranslation_exp S hbar hh y hz]

end QG.Scalar.Geometry.NativeCountPair

import QG.Scalar.Measurements.Stations.Writing.StationWriterGap
import QG.Scalar.Measurements.Stations.Readout.StationReaderGap

/-! A common cubic axis count for the installed writer, reader and pilot groups. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Stations
open QG.Canonical.StationFlags
open QG.Canonical.StationRows (Layout)
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationBandCount (ρ d C : ℝ) (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) :
    ∃ B > (0:ℝ), ∀ {N : ℕ}, 0 < N →
      (∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
        (∀ i, (Fintype.card (AxisIndex ↥(groupAt k i none)):ℝ) ≤ B*(N:ℝ)^3) ∧
        ∀ (A : Layout k) i, (Fintype.card (AxisIndex ↥(A.group i)):ℝ) ≤ B*(N:ℝ)^3) ∧
      ∀ n : ℕ, (n:ℝ) ≤ C*(N:ℝ)^(3/4:ℝ) →
        (Fintype.card (AxisIndex (Fin n)):ℝ) ≤ B*(N:ℝ)^3 := by
  let B := max (10*ρ*d) (max (2*d) (2*C))
  have hWriter : 10*ρ*d ≤ B := le_max_left _ _
  have hReader : 2*d ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hPilot : 2*C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, (by positivity : 0 < 10*ρ*d).trans_le hWriter, ?_⟩
  intro N hN
  have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hCube : 0 ≤ (N:ℝ)^3 := pow_nonneg (Nat.cast_nonneg N) _
  constructor
  · intro k hRows hCols
    have hs : (1:ℝ) ≤ k.s := Nat.one_le_cast.mpr k.usable.1
    have hCol : (k.cols:ℝ) ≤ d*(N:ℝ)^2 :=
      (le_mul_of_one_le_right (Nat.cast_nonneg k.cols) hs).trans hCols
    constructor
    · intro i
      simp only [AxisIndex, Fintype.card_prod, stationWriterGroup_card, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_ofNat]
      calc
        _ = 10*(k.rows:ℝ)*k.cols := by ring
        _ ≤ 10*(ρ*N)*(d*(N:ℝ)^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRows (by norm_num)) hCol
            (Nat.cast_nonneg _) (by positivity)
        _ = (10*ρ*d)*(N:ℝ)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hWriter hCube
    · intro A i
      simp only [AxisIndex, Fintype.card_prod, stationReaderGroup_card, Fintype.card_bool,
        Nat.cast_mul, Nat.cast_ofNat]
      calc
        _ = 2*(k.cols:ℝ) := mul_comm _ _
        _ ≤ 2*(d*(N:ℝ)^2) := mul_le_mul_of_nonneg_left hCol (by norm_num)
        _ = (2*d)*(N:ℝ)^2 := by ring
        _ ≤ (2*d)*(N:ℝ)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOne (by decide : 2 ≤ (3:ℕ))) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hReader hCube
  · intro n hn
    have hPower : (N:ℝ)^(3/4:ℝ) ≤ (N:ℝ)^3 := by
      rw [← Real.rpow_natCast (N:ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
    simp only [AxisIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 2*(n:ℝ) := mul_comm _ _
      _ ≤ 2*(C*(N:ℝ)^(3/4:ℝ)) := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ ≤ 2*(C*(N:ℝ)^3) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPower hC.le) (by norm_num)
      _ = (2*C)*(N:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPilot hCube

end QG.Scalar.Measurements.Stations

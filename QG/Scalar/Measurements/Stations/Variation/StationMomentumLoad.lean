import QG.Scalar.Measurements.Stations.Variation.StationMomentumFree
import QG.Scalar.Measurements.Stations.Variation.StationMomentumWeight

/-! The weak free-data load of the linearized momentum constraint. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationMomentumLoad (c : Constants) (w : Label) (π : Function3)
    (D : Axis → Function3) (i : Axis) (f : Function3) : ℝ :=
  (∑ j : Axis, (∫ x : Space3, velocity (energyData c w) (tt i j) x * (D j x * f x)) / c.kappa) -
    (∫ x : Space3, partialD (position (energyData c w) sc) i x * (π x * f x)) / 2

theorem stationMomentum_load (c : Constants) :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 ≤ R → ∀ (w : Label) (π : Function3) (D : Axis → Function3),
      StationMomentumWeight π R → (∀ j, StationMomentumWeight (D j) R) →
      ∀ (i : Axis) (f : Test), HasCompactSupport ⇑f →
      |stationMomentumLoad c w π D i f| ≤
        C * R * normAmp (amplitude c.hbar w) * ∑ j, lpNorm (partialD f j) 2 volume := by
  obtain ⟨L, hL, hFree⟩ := stationMomentum_free c
  obtain ⟨L', hL', hScalar⟩ := stationMomentum_freeScalar c
  obtain ⟨K, hK, hWeight⟩ := stationMomentum_weight
  have hκ := QG.Geometry.kappa_pos c
  refine ⟨(3 * L / c.kappa + L' / 2) * K, by positivity, ?_⟩
  intro R hR w π D hπ hD i f hf
  let A := normAmp (amplitude c.hbar w)
  let G := ∑ j : Axis, lpNorm (partialD f j) 2 volume
  let T (j : Axis) := (∫ x : Space3, velocity (energyData c w) (tt i j) x * (D j x * f x)) / c.kappa
  let P := (∫ x : Space3, partialD (position (energyData c w) sc) i x * (π x * f x)) / 2
  have hF : ContDiff ℝ 1 (f : Function3) := f.smooth 1
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hTensor (j : Axis) : |T j| ≤ (L / c.kappa) * (A * (K * R * G)) := by
    have hPair := hFree w (tt i j) (D j * f) ((hD j).1.mul hF) hf.mul_left
    have hNorm := hWeight hR (D j) f (hD j) hF hf
    dsimp only [T]
    rw [abs_div, abs_of_pos hκ]
    calc
      _ ≤ (L * A * (K * R * G)) / c.kappa :=
        div_le_div_of_nonneg_right
          (hPair.trans (mul_le_mul_of_nonneg_left hNorm (mul_nonneg hL.le hA))) hκ.le
      _ = _ := by ring
  have hPi : |P| ≤ (L' / 2) * (A * (K * R * G)) := by
    have hPair := hScalar w i (π * f) (hπ.1.mul hF) hf.mul_left
    have hNorm := hWeight hR π f hπ hF hf
    dsimp only [P]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (L' * A * (K * R * G)) / 2 :=
        div_le_div_of_nonneg_right
          (hPair.trans (mul_le_mul_of_nonneg_left hNorm (mul_nonneg hL'.le hA))) (by norm_num)
      _ = _ := by ring
  change |(∑ j : Axis, T j) - P| ≤ (3 * L / c.kappa + L' / 2) * K * R * A * G
  calc
    _ ≤ |∑ j : Axis, T j| + |P| := abs_sub _ _
    _ ≤ (∑ j : Axis, |T j|) + |P| := add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ _ : Axis, (L / c.kappa) * (A * (K * R * G))) + (L' / 2) * (A * (K * R * G)) :=
      add_le_add (Finset.sum_le_sum fun j _ => hTensor j) hPi
    _ = _ := by
      simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

private theorem stationMomentumLoad_integral_sub {u m n : Function3}
    (hu : Continuous u) (hm : Continuous m) (hn : Continuous n)
    (f : Test) (hf : HasCompactSupport ⇑f) :
    (∫ x : Space3, u x * ((m - n) x * f x)) =
      (∫ x : Space3, u x * (m x * f x)) - ∫ x : Space3, u x * (n x * f x) := by
  have hInt {v : Function3} (hv : Continuous v) :
      Integrable (fun x => u x * (v x * f x)) :=
    (hu.mul (hv.mul f.continuous)).integrable_of_hasCompactSupport hf.mul_left.mul_left
  simp only [Pi.sub_apply, sub_mul, mul_sub, integral_sub (hInt hm) (hInt hn)]

theorem stationMomentum_load_sub (c : Constants) (w : Label) (π π' : Function3)
    (D D' : Axis → Function3) (hπ : Continuous π) (hπ' : Continuous π')
    (hD : ∀ j, Continuous (D j)) (hD' : ∀ j, Continuous (D' j))
    (i : Axis) (f : Test) (hf : HasCompactSupport ⇑f) :
    stationMomentumLoad c w (π-π') (D-D') i f =
      stationMomentumLoad c w π D i f - stationMomentumLoad c w π' D' i f := by
  let T (j : Axis) := velocity (energyData c w) (tt i j)
  let P := partialD (position (energyData c w) sc) i
  have hy := QG.Canonical.CarrierLabels.smoothLabels c w
  have hT (j : Axis) : Continuous (T j) := (QG.Canonical.Energy.velocity_smooth hy _).continuous
  have hP : Continuous P :=
    ((QG.Canonical.Energy.position_smooth hy sc).continuous_fderiv (by decide)).clm_apply continuous_const
  have hTensor (j : Axis) :
      (∫ x : Space3, T j x * ((D-D') j x * f x)) =
        (∫ x : Space3, T j x * (D j x * f x)) - ∫ x : Space3, T j x * (D' j x * f x) :=
    stationMomentumLoad_integral_sub (hT j) (hD j) (hD' j) f hf
  have hScalar := stationMomentumLoad_integral_sub hP hπ hπ' f hf
  unfold stationMomentumLoad
  change (∑ j : Axis, (∫ x : Space3, T j x * ((D-D') j x * f x)) / c.kappa) -
      (∫ x : Space3, P x * ((π-π') x * f x)) / 2 =
    ((∑ j : Axis, (∫ x : Space3, T j x * (D j x * f x)) / c.kappa) -
      (∫ x : Space3, P x * (π x * f x)) / 2) -
    ((∑ j : Axis, (∫ x : Space3, T j x * (D' j x * f x)) / c.kappa) -
      (∫ x : Space3, P x * (π' x * f x)) / 2)
  simp_rw [hTensor, hScalar, sub_div, Finset.sum_sub_distrib]
  ring

end QG.Scalar.Measurements.Stations

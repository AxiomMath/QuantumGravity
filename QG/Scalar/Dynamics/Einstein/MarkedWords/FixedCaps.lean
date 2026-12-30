import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedSum
import QG.Scalar.Dynamics.Einstein.MarkedWords.HighRows
import QG.Scalar.Dynamics.Einstein.MarkedWords.SquareCut
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockPrice
import QG.Scalar.Dynamics.Einstein.MarkedWords.DyadTail

/-! `sp:II:letters`. Apply the two approximations of the same physical word to the whole
sum of high rows, before projecting onto the clipped square. Lengths up to any power of the
original price are allowed. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {K N q : ℝ}
    {U : ProbeFamily}

/-- A high part at price r j, with arbitrary Hilbert accuracy.
The retained test is on the entire high part for each j. -/
def HighFamily (R : ShiftRows c) (U : ProbeFamily)
    (K N q : ℝ) : Prop :=
  ∃ D ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ a : ProbePoint, ∀ j v, R.Under (K*r j) v →
    R.Retained (K*r j) v → (∀ i, R.col v i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) →
    (v ≠ 0 → a.L ≤ r j^q) →
    ∃ z, R.Clear (D*r j) z ∧ ClippedCaps c D (r j) z ∧ ‖z‖ ≤ 2*‖v‖ ∧
      ‖U a v-z‖ ≤ B*r j^(-N)*‖v‖

theorem Enclosed.family_caps (hr : R.Enclosed) (h : R.PricedFamily U)
    (hK : 1 ≤ K) (hN : 0 ≤ N) (hq : 0 ≤ q) : R.HighFamily U K N q := by
  obtain ⟨W,V,hW,hV,near⟩ := h
  obtain ⟨hUW,hWV⟩ := near (fun _ => LinearIsometryEquiv.refl ℂ _) (ShellFamily.refl c)
  simp only [LinearIsometryEquiv.refl_trans] at hUW hWV
  have hN₁ : 0 ≤ N+1 := by positivity
  obtain ⟨M,hM,init⟩ := R.under_clipped_caps hK
  obtain ⟨F,_,sq⟩ := hV.dyad_tail hM hN₁
  obtain ⟨A,hA,move⟩ := hr.fixed_sum hW hK hN₁
  let D := max A F
  have hD : 1 ≤ D := hA.trans (le_max_left ..)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (((move.and sq).and
    ((hUW q hq _ hN₁).and ((hUW.trans hWV) q hq _ hN₁))).and (eventually_ge_atTop 2))
  let B := r J ^ N
  have hB : 1 ≤ B := Real.one_le_rpow (r_one_le J) hN
  refine ⟨D,hD,B,zero_le_one.trans hB,?_⟩
  intro a j v hv hvR hRow hLen
  have hj := r_one_le j
  have hj₀ := zero_le_one.trans hj
  by_cases h : J ≤ j ∧ v ≠ 0
  · obtain ⟨⟨⟨move,sq⟩,h₁,h₂⟩,hj₂⟩ := hJ j h.1
    obtain ⟨u,hu,hcap,he⟩ := move a v hvR hRow
    let b := F*r j^(17/12 : ℝ)
    let E := clippedSquareSpectrum completedSectors c.hbar
    let P := E.P (Ioi b)
    obtain ⟨z,hz,hzE,hzS,he'⟩ := hu.square_cut hcap b (U a v)
    have h4 : 4 ≤ r j := (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hj₂)
    have hDiff : ‖P (U a v) - P (V a v)‖ ≤ r j^(-(N+1))*‖v‖ := by
      rw [← map_sub]
      exact ((fromSpectral E).contract measurableSet_Ioi _).trans (h₂ a (hLen h.2) _ v hvR hRow)
    have hErr : ‖U a v-z‖ ≤ r j^(-N)*‖v‖ := by
      refine he'.trans ?_
      have hFirst := (norm_sub_le_norm_sub_add_norm_sub (U a v) (W a v) u).trans
        (add_le_add (h₁ a (hLen h.2) _ v hvR hRow) he)
      have hLast := (norm_le_norm_sub_add (P (U a v)) (P (V a v))).trans
        (add_le_add hDiff (sq a v (init j v hv)))
      refine (add_le_add hFirst hLast).trans ?_
      rw [← add_mul, ← add_mul, show ∀ t : ℝ, t+t+(t+t) = 4*t by intro t; ring]
      exact mul_le_mul_of_nonneg_right (shift_absorb_dyad hj h4) (norm_nonneg _)
    have hZ : ‖z‖ ≤ 2*‖v‖ := by
      refine (norm_le_norm_sub_add z (U a v)).trans ?_
      rw [norm_sub_rev, (U a).norm_map, two_mul]
      exact add_le_add (hErr.trans (mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hN)))) le_rfl
    refine ⟨z,hz.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hj₀),
      ⟨hzE.mono (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)),?_⟩,hZ,
      hErr.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hB) (norm_nonneg _))⟩
    exact square_cap_mono hzS (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · refine ⟨0,⟨?_,?_⟩,⟨map_zero _,map_zero _⟩,by simp,?_⟩
    · intro n
      filter_upwards [wave_zero completedSectors n] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
    · intro i hi
      exact (hi (map_zero _)).elim
    · rw [sub_zero,(U a).norm_map]
      by_cases hz : v = 0
      · rw [hz,norm_zero,mul_zero]
      have hRate : 1 ≤ B*r j^(-N) := by
        rw [Real.rpow_neg hj₀, ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le hj) _)).mpr
          (Real.rpow_le_rpow hj₀ (pow_le_pow_right₀ (by norm_num)
            (le_of_not_ge (fun hj' => h ⟨hj',hz⟩))) hN)
      exact le_mul_of_one_le_left (norm_nonneg _) hRate

def HighPass (R : ShiftRows c) (U : ℝ → Unitary completedHilbert completedHilbert)
    (K N q : ℝ) : Prop :=
  ∃ D ≥ (1:ℝ), ∃ B ≥ (0:ℝ), ∀ L ≥ (1:ℝ), ∀ j v, R.Under (K*r j) v →
    R.Retained (K*r j) v → (∀ i, R.col v i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) →
    (v ≠ 0 → L ≤ r j^q) →
    ∃ z, R.Clear (D*r j) z ∧ ClippedCaps c D (r j) z ∧ ‖z‖ ≤ 2*‖v‖ ∧
      ‖U L v-z‖ ≤ B*r j^(-N)*‖v‖

theorem Enclosed.fixed_caps {U : ℝ → Unitary completedHilbert completedHilbert} (hr : R.Enclosed) (h : R.PricedBlock U)
    (hK : 1 ≤ K) (hN : 0 ≤ N) (hq : 0 ≤ q) : R.HighPass U K N q := by
  obtain ⟨D,hD,B,hB,g⟩ := hr.family_caps h hK hN hq
  refine ⟨D,hD,B,hB,fun L hL => ?_⟩
  exact g ⟨L,L⁻¹,hL,abs_of_nonneg (by positivity) |>.le⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows

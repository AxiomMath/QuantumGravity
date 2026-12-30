import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthBasis
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRaw
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthOutside
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthMix
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMenu

/-! Decay of the rotated coefficients of the corrected columns in the
range where the angular multiplier can be paid for by powers of N. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Entries in the assigned block use the gap of both carrier signs.
All other entries use the decay of the actual Gram correction. -/
theorem stationAzimuth_low {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p)
    {a D δ K : ℝ} (ha : 0 < a) (hD : 0 < D) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    {ε : ℕ → ℝ} (hε : ∀ N, 0 < ε N) (hr : rapid atTop (fun n : ℕ => (n:ℝ)) ε)
    (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {W : ℕ → ℝ}
      (M : StationAngularMenu T a a a a K W (ε N) k),
      (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
      ∀ (B : StationAzimuthBasis modes) (j : Fin k.cols × Fin k.s × Fin 5) (m : ModeIndex),
        (m.degree:ℝ) ≤ D*N → ∀ i, B.w m.degree i ∉ stationAzimuthWindow N a j.2.1 →
          let z := fun l => M.menu.column j {m with component := l}
          ((N:ℝ)+m.degree)^r * |(B.R m.degree).mulVec z i| ≤ C := by
  choose L hL hGap using fun d =>
    stationAzimuth_outside (T d).bump_smooth (T d).bump_nonzero_first ha ha (r+2)
  choose U hU hAll using fun d =>
    stationAzimuth_decay (T d).bump_smooth (T d).bump_nonzero_first 0
  obtain ⟨E,hE,hError⟩ := hr ((r+2:ℕ):ℝ) (by positivity)
  let A := (1+D)^(r+2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hLs : 0 ≤ ∑ d, L d := Finset.sum_nonneg fun d _ => hL d
  have hUs : 0 ≤ ∑ d, U d := Finset.sum_nonneg fun d _ => hU d
  refine ⟨δ * (K * (A * ∑ d, L d) + A*E*(∑ d, U d)),by positivity,?_⟩
  filter_upwards [hError,eventually_ge_atTop (2:ℕ)] with N he hN
  intro k W M hc B j m hm i hi z
  let d := j.2.2
  let G := M.grid
  let Y := stationAzimuthMode modes m.degree (B.R m.degree) i
  let μ := B.w m.degree i
  let X := (N:ℝ)+m.degree
  let g := fun t => (T d).raw N (G.m t)
  let Z := fun t l => stationOddColumn modes (g t) {m with component := l}
  let I := fun t => |∫ n : Angle, ((T d).bump n.val *
    stationAngularOsc ((p:ℝ)*(G.m t).1) ((p:ℝ)*(G.m t).2) 0 n.val) * Y n.val ∂solid|
  have hN₀ : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr G.scale
  have hn := zero_lt_one.trans_le hN₀
  have hX : 0 ≤ X := by unfold X; positivity
  have hX' : X ≤ (1+D)*N := by unfold X; linarith only [hm]
  have hE' : ε N * (N:ℝ)^(r+2) ≤ E := by
    rw [Real.rpow_neg hn.le,Real.rpow_natCast,abs_of_pos (hε N),
      abs_of_pos (by positivity : 0 < ((N:ℝ)^(r+2))⁻¹),← div_eq_mul_inv] at he
    exact (le_div_iff₀ (by positivity)).mp he
  obtain ⟨hY,hEig,hMass⟩ := stationAzimuth_mode modes m.degree (B.R m.degree) (B.w m.degree)
    (B.rows m.degree) (B.square m.degree) i
  have hRaw (t) : (N:ℝ)^2 * X^r * |(B.R m.degree).mulVec (Z t) i| ≤
      A * (N:ℝ)^(r+2) * I t := by
    calc
      _ = X^r * ((N:ℝ)^2 * |(B.R m.degree).mulVec (Z t) i|) := by ring
      _ ≤ X^r * (X^2 * I t) := mul_le_mul_of_nonneg_left
        ((T d).azimuth_raw hN₀ (G.m t) m (B.R m.degree) i) (pow_nonneg hX _)
      _ = X^(r+2) * I t := by rw [pow_add, mul_assoc]
      _ ≤ ((1+D)*N)^(r+2) * I t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX hX' _) (abs_nonneg _)
      _ = _ := by rw [mul_pow]
  have hDiag (t : Fin k.cols × Fin k.s) (ht : t.2 = j.2.1) :
      (N:ℝ)^(r+2) * I t ≤ ∑ e, L e := by
    refine le_trans ?_ (Finset.single_le_sum (f := L) (fun e _ => hL e) (Finset.mem_univ d))
    exact hGap d hN k t.2 ((p:ℝ)*(G.m t).1) a ((p:ℝ)*(G.m t).2) μ (G.lower t).le
      (B.nonneg _ _) (G.freq t).2.2 (by rw [ht]; exact hi) Y hY hEig hMass
  have hUniform (t) : I t ≤ ∑ e, U e := by
    refine le_trans ?_ (Finset.single_le_sum (f := U) (fun e _ => hU e) (Finset.mem_univ d))
    simpa only [pow_zero,one_mul,mul_one] using
      hAll d ((p:ℝ)*(G.m t).1) ((p:ℝ)*(G.m t).2) 0 μ Y hY hEig hMass
  dsimp only [z,StationOddMenu.column]
  rw [M.test]
  apply stationAzimuth_mix g (fun t => ((T d).raw_supported N (G.m t)).1.continuous)
    (M.mix d) modes m (B.R m.degree) i (j.1,j.2.1) (pow_nonneg hX _) hn
    (mul_nonneg hA hLs) (mul_nonneg (mul_nonneg hA hE.le) hUs)
    (M.norm d) (fun t ht => M.outside d t _ ht) hc
  · intro t ht
    refine (hRaw t).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDiag t ht) hA
  · intro t
    calc
      _ ≤ ε N * (A * (N:ℝ)^(r+2) * I t) := mul_le_mul_of_nonneg_left (hRaw t) (hε N).le
      _ = A * (ε N * (N:ℝ)^(r+2)) * I t := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hE' hA) (hUniform t)
        (abs_nonneg _) (mul_nonneg hA hE.le)

end QG.Scalar.Measurements.Stations

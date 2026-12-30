import QG.Scalar.Measurements.Stations.Variation.StationLiftTrace
import QG.Scalar.Measurements.Stations.Variation.StationLiftSlots
import QG.Scalar.Measurements.Stations.Variation.StationLiftFinite
import QG.Scalar.Measurements.Stations.Variation.StationLiftSum

/-! Ordinary amplitude estimate for the two changing Cauchy slots at a fixed probe. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Take the annular limit inside each finite harmonic sum. The inverse
bound is applied to the whole list before passing to the limit. The constant
M is independent of all marks, scales, coefficients and label tests. -/
theorem stationLift_fixed {B : ℝ} (hB : 1 ≤ B) :
    ∃ M > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C) {T : Set Param}
      {W : T → Label → ModeIndex → ℝ × ℝ → ℝ} (θ φ : T)
      {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {K : ℝ},
      0 < b → StationWaveControl b 0 B 0 u v →
      StationWaveCone 0 b D.B X u v → StationWaveWard b 0 u v (W θ) →
      StationWaveReading V (stationWaveFace b X (W θ)) →
      0 < K → (∀ s ∈ Ioo 0 D.B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K) →
      ∀ {N : ℕ} {L Q : ℝ} {a : T → Amp} {J : T → ModeIndex → ℝ × ℝ → ℝ},
      0 < N → 0 ≤ L → 0 ≤ Q → StationVarySynthesis c b W N L Q a J →
      ∀ w, ∀ S : Finset ModeIndex,
        |∑ m ∈ S, stationVaryPair b (W θ) (J θ-J φ) w m| ≤
          4*C*Real.sqrt (K*M*L) * N * ‖θ.val-φ.val‖ * Real.sqrt Q *
            normAmp (amplitude c.hbar w) := by
  obtain ⟨M,hM,hTrace⟩ := stationLift_trace hB
  refine ⟨M,hM,?_⟩
  intro c x e b C z D H V T W θ φ X u v K hb hControl hCone hWard hRead hK hJac
    N L Q a J hN hL hQ h w S
  let F := stationVaryPair b (W θ) (J θ-J φ) w
  let E (m : ModeIndex) := stationWaveCut b 0 0 m ((J θ-J φ) m) 0
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  let cost (s : ℝ) (m : ModeIndex) :=
    K * ((N:ℝ) * (M * (2 * E m + s) / (1+(m.degree:ℝ))^2) +
      (N:ℝ)⁻¹ * (M * (2 * E m + s)))
  let pairing (m : ModeIndex) (k : ℝ → ℝ) :=
    2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B k))).im
  let S₀ := S.filter fun m => m.type = .odd
  have hOdd (m : ModeIndex) (hm : m ∈ S₀) : m.type = .odd := (Finset.mem_filter.mp hm).2
  have hEq : (∑ m ∈ S₀, F m) = ∑ m ∈ S, F m := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm ho
    have ht : m.type ≠ .odd := fun h => ho (Finset.mem_filter.mpr ⟨hm,h⟩)
    exact ite_eq_right ht
  have hApprox (m : ModeIndex) (hm : m ∈ S₀) :
      ∃ k : ℕ → ℝ → ℝ, Tendsto (fun i => pairing m (k i)) atTop (𝓝 (F m)) ∧
        (∀ i, StationWaveEdge D.B (k i)) ∧
        ∀ i, let g := (Ioo 0 D.B).indicator (k i)
          ENNReal.ofReal (1/(2*Real.pi)) *
            (∫⁻ t : ℝ × ℝ, ENNReal.ofReal (((g t.1-g t.2)/(t.1-t.2))^2)) ≤
          ENNReal.ofReal (cost (ε i) m) := by
    obtain ⟨g,q,hSmooth,hLimit,hEnergy⟩ := h.annular hb θ φ hWard w m (hOdd m hm)
    choose k hk hPair hHalf using fun i => hTrace V hb hControl hCone hWard hRead hK
      (show 0 < (N:ℝ) by exact_mod_cast hN) hJac m (hOdd m hm)
      (hSmooth i).1.1 (hSmooth i).1.2 (hSmooth i).2.1 (hSmooth i).2.2 (hEnergy i)
    exact ⟨k,hLimit.congr (fun i => hPair i w),hk,hHalf⟩
  choose! k hk hEdge hHalf using hApprox
  have hPos (i : ℕ) (m : ModeIndex) : 0 ≤ cost (ε i) m := by
    have he : 0 ≤ E m := ((h.difference θ φ 0 (by decide)).1 m).2
    dsimp only [cost,ε]
    positivity
  let P := normAmp (amplitude c.hbar w)
  let Bnd (s : ℝ) := 2*C * Real.sqrt (∑ m ∈ S₀, cost s m) * P
  have hLimit : Tendsto (fun i => Bnd (ε i)) atTop (𝓝 (Bnd 0)) := by
    have hCont : Continuous Bnd := by unfold Bnd cost; fun_prop
    exact (hCont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hBound : |∑ m ∈ S₀, F m| ≤ Bnd 0 := by
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum S₀ hk).abs hLimit fun i => ?_
    exact stationLift_finite V S₀ (fun m => k m i) (fun m hm => hEdge m hm i)
      _ (fun m _ => hPos i m) (fun m hm => hHalf m hm i) w
  rw [hEq] at hBound
  have hCost : Real.sqrt (∑ m ∈ S₀, cost 0 m) ≤
      2 * Real.sqrt (K*M*L) * N * ‖θ.val-φ.val‖ * Real.sqrt Q := by
    simpa only [cost,add_zero] using h.lift_sum hN hL hQ θ φ hK hM S₀
  have hC := zero_le_one.trans V.strict.1
  exact hBound.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hCost (mul_nonneg zero_le_two hC))
    (show 0 ≤ P from Real.sqrt_nonneg _)).trans_eq (by unfold P; ring))

end QG.Scalar.Measurements.Stations

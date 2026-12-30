import QG.Scalar.Measurements.Stations.Waves.StationWaveInterior
import QG.Scalar.Measurements.Stations.Waves.StationWaveWeightSum
import QG.Scalar.Measurements.Stations.Cells.StationTraceJets

/-! Angular summation of the interior energy for both physical lists. -/

open Set MeasureTheory QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
  {d e N : ℕ} {H B : ℝ} {A : Fin (e+1) → ℕ → ℝ} {Y : Profile} {F : ℕ → Profile}

theorem StationTraceJets.wave_data {mass : ModeIndex → ℝ}
    (h : StationTraceJets I X Z p e N H A mass Y F) (hX : B⁻¹ ≤ X I.A)
    (m : ModeIndex) (i : ℕ) (hi : i ≤ e) :
    ContDiff ℝ ∞ (F i m) ∧ HasCompactSupport (F i m) ∧ tsupport (F i m) ⊆ Ici B⁻¹ := by
  obtain ⟨hs,ht⟩ := (h.face m).regular i hi
  exact ⟨hs,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (ht.trans Ioo_subset_Icc_self),fun _ hx => hX.trans (ht hx).1.le⟩

theorem stationCellTraceEnergy_nonneg (F : Profile) (m : ModeIndex) :
    0 ≤ stationCellTraceEnergy F m :=
  integral_nonneg fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A common constant precedes the physical array, scale, mark, coefficients
and time. All harmonic columns of the same synthesis are included. -/
theorem stationWaveEnergy (hB : 1 ≤ B) (hH : 0 ≤ H) (A : Fin (e+1) → ℕ → ℝ)
    (W : ℕ → ℝ) (hde : d ≤ e) {j : ℕ} (hj : j ≤ d) (q : ℕ) :
    ∃ C > (0:ℝ), ∀ {O : Fin 5 → Disk} {r : ℕ} {T : ∀ i, StationAngularCutoff (O i) r}
        {l L w Δ K ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L w Δ K W ε k),
      Pairwise (fun i j => Disjoint (O i).region (O j).region) →
      ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
        {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
        {Y : Profile} {F : ℕ → Profile}, StationTraceJets I X Z p e N H A (M.menu.modeMass P z) Y F →
      B⁻¹ ≤ X I.A → ∀ {a b : ℝ} {u v : ℝ × ℝ → ℝ}, StationWaveControl b a B d u v →
      ∀ (U : ModeIndex → ℝ × ℝ → ℝ),
        (∀ m, StationWaveField b a d (stationWavePotential id u v m) (U m) (fun i => F i m)) →
      ∀ t ∈ Ico a b,
        let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * stationWaveCut b t u m (U m) j
        Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*(j+q)+1) * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨L,hL,hWave⟩ := stationWaveInterior hB d
  let J (i : ℕ) : Fin (e+1) := ⟨min i e,Nat.lt_succ_of_le (min_le_right _ _)⟩
  let R (i r : ℕ) :=
    |stationTraceConstant H A W (J i) 0 (r+1) + stationTraceConstant H A W (J i) 1 r|
  obtain ⟨C,hC,hSum⟩ := stationWaveWeight_sum R (fun _ _ => abs_nonneg _) hL.le j q
  refine ⟨C,hC,?_⟩
  intro O r T l L' w Δ K ε N k M hO P z I X Z p Y F hF hX a b u v hBox U hU t ht
  have hb (m : ModeIndex) := hWave hBox m (U m) F (hU m)
    (fun i hi => hF.wave_data hX m i (hi.trans hde)) t ht j hj
  have hQ : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hSum (Nat.one_le_cast.mpr M.grid.scale) hQ (fun i => stationCellTraceEnergy (F i))
    (fun m => stationWaveCut b t u m (U m) j) (fun _ _ => stationCellTraceEnergy_nonneg _)
    (fun m => (hb m).2.1) (fun m => (hb m).2.2) ?_
  intro i hi r'
  have he := hF.energy (M := M) hO hH (J i) r'
  have hi' : (J i).val = i := min_eq_left ((hi.trans hj).trans hde)
  rw [hi'] at he
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hQ)⟩

end QG.Scalar.Measurements.Stations

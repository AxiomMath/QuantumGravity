import QG.Scalar.Measurements.Stations.Waves.StationWaveAngularGain
import QG.Scalar.Measurements.Stations.Waves.StationWaveTail

/-! Weighted interior energy estimates for the reference field. -/

open Set QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_reference {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {H R : ℝ} (A : Fin (9+1) → ℕ → ℝ), 0 ≤ H → 1 ≤ R →
      ∀ W : ℕ → ℝ, ∃ C > (0:ℝ),
      ∀ {l L w Δ ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L w Δ K W ε k),
        Pairwise (fun i j => Disjoint (O i).region (O j).region) →
        l+L ≤ a → w+Δ ≤ a → v ≤ w → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
          {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
          {Y : Profile} {F : ℕ → Profile},
          StationTraceJets I X Z p 9 N H A (M.menu.modeMass P z) Y F →
          R⁻¹ ≤ X I.A → ∀ {s b : ℝ} {u V : ℝ × ℝ → ℝ}, StationWaveControl b s R 9 u V →
          ∀ (U : ModeIndex → ℝ × ℝ → ℝ),
            (∀ m, StationWaveField b s 9 (stationWavePotential id u V m) (U m) (fun i => F i m)) →
          ∀ t ∈ Ico s b, ∀ j : ℕ, j ≤ 1 → ∀ q : ℕ, q ≤ 2*j →
            let f := fun m : ModeIndex => stationWaveCut b t u m (U m) j / (1+(m.degree:ℝ))^q
            Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*j+1-q) * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B, hB, hTail⟩ := stationWaveTail T
  refine ⟨B, hB, ?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK H R A hH hR W
  have hJet (i : Fin 2) : i.val ≤ 9 := by
    have hi := i.isLt
    omega
  choose fullConstant hFullPos hFull using fun i : Fin 2 =>
    stationWaveEnergy (d := 9) hR hH A W (by decide) (j := i.val) (hJet i) 0
  choose tailConstant _ hLow using fun i : Fin 2 =>
    hTail ha hv hd hD hlo hhi hδ hK (n := 9) A hH hR (by decide) (j := i.val) (hJet i) 0 0
  obtain ⟨_, _, hInterior⟩ := stationWaveInterior hR 9
  have hMax (c : Fin 2 → ℝ) (i : Fin 2) : c i ≤ max (c 0) (c 1) := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  let E := max (fullConstant 0) (fullConstant 1)
  let G := max ((tailConstant 0)^2) ((tailConstant 1)^2)
  have hE : 0 < E := (hFullPos 0).trans_le (le_max_left _ _)
  have hG : 0 ≤ G := (sq_nonneg (tailConstant 0)).trans (le_max_left _ _)
  let coefficient (q : ℕ) := E/d^q + G
  let C := max (coefficient 0) (max (coefficient 1) (coefficient 2))
  have hPositive : 0 < coefficient 0 := add_pos_of_pos_of_nonneg (div_pos hE (pow_pos hd _)) hG
  refine ⟨C, hPositive.trans_le (le_max_left _ _), ?_⟩
  intro l L w Δ ε N k M hO hl hw hvw hk P z I X Z p₀ Y F hF hX s b u V hBox U hU t ht j hj q hq f
  let J : Fin 2 := ⟨j, Nat.lt_succ_of_le hj⟩
  let S := Finset.Icc ⌈d*N⌉₊ ⌊D*N⌋₊
  have hS (i : ℕ) (hi : d*N ≤ (i:ℝ)) (hu : (i:ℝ) ≤ D*N) : i ∈ S :=
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hi, Nat.le_floor hu⟩
  let cost (m : ModeIndex) := stationWaveCut b t u m (U m) j
  let low (m : ModeIndex) := if m.degree ∈ S then 0 else cost m
  have hCost (m : ModeIndex) : 0 ≤ cost m :=
    (hInterior hBox m (U m) F (hU m) (fun i hi => hF.wave_data hX m i hi) t ht j (hJet J)).2.1
  have he (m : ModeIndex) (hm : (m.degree:ℝ) < d*N) : cost m ≤ low m := by
    have hm' : m.degree ∉ S := fun hmem => hm.not_ge (Nat.ceil_le.mp (Finset.mem_Icc.mp hmem).1)
    exact (ite_eq_right hm').symm.le
  let Q := ∑ i, ∑ l, (z i l)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : (1:ℝ) ≤ N := Nat.one_le_cast.mpr M.grid.scale
  have hFullRaw : Summable cost ∧ (∑' m, cost m) ≤ fullConstant J*(N:ℝ)^(2*j+1)*Q := by
    simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul] using hFull J M hO hF hX hBox U hU t ht
  have hFull' : Summable cost ∧ (∑' m, cost m) ≤ E*(N:ℝ)^(2*j+1)*Q :=
    ⟨hFullRaw.1, hFullRaw.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hMax fullConstant J) (pow_nonneg (zero_le_one.trans hN) _)) hQ)⟩
  have hLowRaw : Summable low ∧ (∑' m, low m) ≤ (tailConstant J)^2*Q := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, div_one] using
      hLow J M hl hw hvw hk S hS hF hX hBox U hU t ht
  have hLow' : Summable low ∧ (∑' m, low m) ≤ G*Q :=
    ⟨hLowRaw.1, hLowRaw.2.trans (mul_le_mul_of_nonneg_right (hMax (fun i => (tailConstant i)^2) J) hQ)⟩
  have hGain := stationWaveAngularGain (j := j) (fun m : ModeIndex => Nat.cast_nonneg (α := ℝ) m.degree)
    hd hN hQ hG cost hCost hFull' low (fun m => ite_nonneg le_rfl (hCost m)) he hLow' q (by omega)
  have hq₂ : q ≤ 2 := by omega
  have hCoefficient : coefficient q ≤ C := by
    interval_cases q
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hGain.1, hGain.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoefficient (pow_nonneg (zero_le_one.trans hN) _)) hQ)⟩

end QG.Scalar.Measurements.Stations

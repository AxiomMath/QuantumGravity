import QG.Scalar.Measurements.Stations.Waves.StationTraceTail
import QG.Scalar.Measurements.Stations.Waves.StationWaveEnergy

/-! Propagation of the omitted angular list without loss of rapid order. -/

open Set QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem stationWaveTail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {e n : ℕ} {H R : ℝ} (A : Fin (e+1) → ℕ → ℝ), 0 ≤ H → 1 ≤ R → n ≤ e →
      ∀ {j : ℕ}, j ≤ n → ∀ q r : ℕ, ∃ C ≥ (0:ℝ),
      ∀ {l L w Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l L w Δ K W ε k),
        l+L ≤ a → w+Δ ≤ a → v ≤ w → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ i : ℕ, d*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ S) →
        ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
          {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
          {Y : Profile} {F : ℕ → Profile},
          StationTraceJets I X Z p e N H A (M.menu.modeMass P z) Y F →
          R⁻¹ ≤ X I.A → ∀ {s b : ℝ} {u V : ℝ × ℝ → ℝ}, StationWaveControl b s R n u V →
          ∀ (U : ModeIndex → ℝ × ℝ → ℝ),
            (∀ m, StationWaveField b s n (stationWavePotential id u V m) (U m) (fun i => F i m)) →
          ∀ t ∈ Ico s b,
            let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
              (if m.degree ∈ S then 0 else stationWaveCut b t u m (U m) j)
            Summable f ∧ (∑' m, f m) ≤ (C/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B,hB,hTail⟩ := stationTraceTail T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK e n H R A hH hR hn j hj q r
  let J (i : ℕ) : Fin (e+1) := ⟨min i e,Nat.lt_succ_of_le (min_le_right _ _)⟩
  choose G _ hg using fun i l => hTail ha hv hd hD hlo hhi hδ hK A hH (J i) l r
  obtain ⟨L,hL,hWave⟩ := stationWaveInterior hR n
  obtain ⟨C,hC,hSum⟩ := stationWaveWeight_sum (fun i l => (G i l)^2)
    (fun _ _ => sq_nonneg _) hL.le j q
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro l L' w Δ ε W N k M hl hw hvw hc S hS P z I X Z p Y F hF hX s b u V hBox U hU t ht
  have hb (m : ModeIndex) := hWave hBox m (U m) F (hU m)
    (fun i hi => hF.wave_data hX m i (hi.trans hn)) t ht j hj
  let Q := ∑ i, ∑ s, (z i s)^2
  let cost (i : ℕ) (m : ModeIndex) :=
    if m.degree ∈ S then 0 else stationCellTraceEnergy (F i) m
  let E (m : ModeIndex) := if m.degree ∈ S then 0 else stationWaveCut b t u m (U m) j
  have hCost (i) (_ : i ≤ j) (m) : 0 ≤ cost i m :=
    ite_nonneg le_rfl (stationCellTraceEnergy_nonneg _ _)
  have hE (m) : 0 ≤ E m := ite_nonneg le_rfl (hb m).2.1
  have hPoint (m : ModeIndex) : E m ≤ L * stationWaveWeight (1+(m.degree:ℝ)) j (fun i => cost i m) := by
    by_cases hm : m.degree ∈ S
    · simp [E,cost,hm,stationWaveWeight]
    · simpa only [E,cost,ite_eq_right hm] using (hb m).2.2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hSum (N := 1) le_rfl (show 0 ≤ Q / ((N:ℝ)^r)^2 by positivity) cost E hCost hE hPoint
  have he : (Real.sqrt C/(N:ℝ)^r)^2 * Q = C * 1^(2*(j+q)+1) * (Q / ((N:ℝ)^r)^2) := by
    rw [div_pow,Real.sq_sqrt hC.le,one_pow]
    ring
  rw [he]
  refine h ?_
  intro i hi l'
  have ht := hg i l' M hl hw hvw hc S hS hF
  have hi' : (J i).val = i := min_eq_left ((hi.trans hj).trans hn)
  rw [hi'] at ht
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  rw [div_pow,one_pow]
  unfold Q
  ring

end QG.Scalar.Measurements.Stations

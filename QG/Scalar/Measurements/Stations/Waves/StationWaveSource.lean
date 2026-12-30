import QG.Scalar.Measurements.Stations.Waves.StationWaveAngularGain
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchFull
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchTail

/-! Angularly weighted time graph of the actual switch source. -/

open Set MeasureTheory QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The squared source cost with one angular denominator. The low-degree
terms are paid by the omitted list, including at order zero. -/
theorem stationWaveSource {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {e n : ℕ} {H R : ℝ} (A : Fin (e+1) → ℕ → ℝ), 0 ≤ H → 1 ≤ R → n ≤ e →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ W : ℕ → ℝ, ∃ C > (0:ℝ),
      ∀ {l L w Δ ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L w Δ K W ε k),
        Pairwise (fun i j => Disjoint (O i).region (O j).region) →
        l+L ≤ a → w+Δ ≤ a → v ≤ w → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
          {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
          {Y : Profile} {F : ℕ → Profile},
          StationTraceJets I X Z p e N H A (M.menu.modeMass P z) Y F →
          R⁻¹ ≤ X I.A → ∀ {s b ρ : ℝ} {u V : ℝ × ℝ → ℝ}, StationWaveControl b s R n u V →
          0 ≤ ρ → tsupport g ⊆ Ioo s (b-ρ) →
          ∀ (J : ModeIndex → ℝ × ℝ → ℝ) (U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
            (∀ m, StationWavePaths b s ρ n u V m (J m) (fun i => F i m) (U m)) →
          ∀ j ≤ n, let f := fun m : ModeIndex =>
              (∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) t‖^2) / (1+(m.degree:ℝ))
            Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*j) * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B,hB,hTail⟩ := stationWaveSwitch_tail T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK e n H R A hH hR hn g hg hc W
  obtain ⟨L,hL,hLow⟩ := hTail ha hv hd hD hlo hhi hδ hK A hH hR hn hg hc 0 0
  obtain ⟨E,hE,hFull⟩ := stationWaveSwitch_full hg hc hR hH A W hn 0
  refine ⟨E/d + L^2,by positivity,?_⟩
  intro l M₀ w Δ ε N k M hO hl hw hvw hk P z I X Z p₀ Y F hF hX s b ρ u V hBox hρ hs J U hU j hj f
  let S := Finset.Icc ⌈d*N⌉₊ ⌊D*N⌋₊
  have hS (i : ℕ) (hi : d*N ≤ (i:ℝ)) (hu : (i:ℝ) ≤ D*N) : i ∈ S :=
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hi,Nat.le_floor hu⟩
  let cost := fun m : ModeIndex => ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) t‖^2
  have hCost (m) : 0 ≤ cost m := integral_nonneg fun _ => sq_nonneg _
  let low := fun m : ModeIndex => if m.degree ∈ S then 0 else cost m
  have he (m : ModeIndex) (hm : (m.degree:ℝ) < d*N) : cost m ≤ low m := by
    have hm' : m.degree ∉ S := fun h => hm.not_ge (Nat.ceil_le.mp (Finset.mem_Icc.mp h).1)
    exact (ite_eq_right hm').symm.le
  have hHigh := hFull M hO hF hX hBox hρ hs J U hU j hj
  have hSmall := hLow M hl hw hvw hk S hS hF hX hBox hρ hs J U hU j hj
  simp only [Nat.add_zero,Nat.mul_zero,pow_zero,one_mul,div_one] at hHigh hSmall
  have hQ : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := stationWaveAngularGain (fun m : ModeIndex => Nat.cast_nonneg (α := ℝ) m.degree)
    hd (Nat.one_le_cast.mpr M.grid.scale) hQ (sq_nonneg L) cost hCost hHigh low
    (fun m => ite_nonneg le_rfl (hCost m)) he hSmall 1 (by omega)
  simpa only [pow_one,Nat.add_sub_cancel] using h

end QG.Scalar.Measurements.Stations

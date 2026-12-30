import QG.Scalar.Measurements.Stations.Waves.StationWavePaths
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchEnergy

/-! Integrated switching estimate for the full physical list. -/

open Set MeasureTheory QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- One constant controls all switched jets through order `d` across the
full physical synthesis. -/
theorem stationWaveSwitch_full {d e : ℕ} {B H : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (A : Fin (e+1) → ℕ → ℝ)
    (W : ℕ → ℝ) (hde : d ≤ e) (q : ℕ) :
    ∃ C > (0:ℝ), ∀ {O : Fin 5 → Disk} {p : ℕ} {T : ∀ i, StationAngularCutoff (O i) p}
        {l L w Δ K ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L w Δ K W ε k),
      Pairwise (fun i j => Disjoint (O i).region (O j).region) →
      ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
        {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
        {Y : Profile} {F : ℕ → Profile}, StationTraceJets I X Z p e N H A (M.menu.modeMass P z) Y F →
      B⁻¹ ≤ X I.A → ∀ {a b r : ℝ} {u v : ℝ × ℝ → ℝ}, StationWaveControl b a B d u v →
      0 ≤ r → tsupport g ⊆ Ioo a (b-r) →
      ∀ (V : ModeIndex → ℝ × ℝ → ℝ) (U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
        (∀ m, StationWavePaths b a r d u v m (V m) (fun i => F i m) (U m)) →
      ∀ j ≤ d, let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
          ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) t‖^2
        Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*(j+q)+1) * ∑ i, ∑ s, (z i s)^2 := by
  have hConstants := fun i : ℕ =>
    stationWaveEnergy hB hH A W hde (min_le_right i d) q
  choose D hD hEnergy using hConstants
  obtain ⟨C, hC, hSwitch⟩ := stationWaveSwitch_energy (d := d) hg hc D (fun i => (hD i).le)
  refine ⟨C, hC, ?_⟩
  intro O p T l L w Δ K ε N k M hO P z I X Z p' Y F hF hX a b r u v hBox hr hgStrip
    V U hPaths j hj
  let Q₀ : ℝ := ∑ i, ∑ s, (z i s)^2
  have hQ₀ : 0 ≤ Q₀ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have hPower (c : ℝ) (i : ℕ) :
      c * (N:ℝ)^(2*i) * ((N:ℝ)^(2*q+1) * Q₀) =
        c * (N:ℝ)^(2*(i+q)+1) * Q₀ := by
    rw [← mul_assoc, mul_assoc c, ← pow_add, show 2*i + (2*q+1) = 2*(i+q)+1 by omega]
  have hIntegrated := hSwitch isOpen_Ioo hgStrip U (fun m => (1+(m.degree:ℝ))^(2*q))
    (fun m => by positivity) (fun m => (hPaths m).continuous) (fun m => (hPaths m).derivative)
    (fun m i t => stationWaveCut b t u m (V m) i) (fun m => (hPaths m).energy)
    (Q := (N:ℝ)^(2*q+1) * Q₀) hN (mul_nonneg (pow_nonneg (zero_le_one.trans hN) _) hQ₀)
    (fun i hi t ht => by
      have ht' : t ∈ Ico a b := ⟨ht.1.le, ht.2.trans_le (sub_le_self b hr)⟩
      simpa only [hPower, min_eq_left hi] using
        hEnergy i M hO hF hX hBox V (fun m => (hPaths m).field) t ht') j hj
  simpa only [hPower] using hIntegrated

end QG.Scalar.Measurements.Stations

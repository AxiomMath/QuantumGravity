import QG.Scalar.Measurements.Stations.Waves.StationWavePaths
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchEnergy
import QG.Scalar.Measurements.Stations.Waves.StationWaveTail

/-! Rapid estimates on the same time switch after a degree cut. -/

open Set MeasureTheory QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The same annulus works through the highest switch derivative, with
arbitrary polynomial degree weights and arbitrary rapid order. -/
theorem stationWaveSwitch_tail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {e n : ℕ} {H R : ℝ} (A : Fin (e+1) → ℕ → ℝ), 0 ≤ H → 1 ≤ R → n ≤ e →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ q r : ℕ, ∃ C > (0:ℝ),
      ∀ {l L w Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l L w Δ K W ε k),
        l+L ≤ a → w+Δ ≤ a → v ≤ w → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ i : ℕ, d*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ S) →
        ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
          {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
          {Y : Profile} {F : ℕ → Profile},
          StationTraceJets I X Z p e N H A (M.menu.modeMass P z) Y F →
          R⁻¹ ≤ X I.A → ∀ {s b ρ : ℝ} {u V : ℝ × ℝ → ℝ}, StationWaveControl b s R n u V →
          0 ≤ ρ → tsupport g ⊆ Ioo s (b-ρ) →
          ∀ (J : ModeIndex → ℝ × ℝ → ℝ) (U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
            (∀ m, StationWavePaths b s ρ n u V m (J m) (fun i => F i m) (U m)) →
          ∀ j ≤ n, let f := fun m : ModeIndex => if m.degree ∈ S then 0 else
              (1+(m.degree:ℝ))^(2*q) * ∫ t : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) t‖^2
            Summable f ∧ (∑' m, f m) ≤ (C/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B,hB,hTail⟩ := stationWaveTail T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK e n H R A hH hR hn g hg hc q r
  choose G _ hG using fun i => hTail ha hv hd hD hlo hhi hδ hK A hH hR hn (min_le_right i n) q r
  obtain ⟨C,hC,hSwitch⟩ := stationWaveSwitch_energy (d := n) hg hc (fun i => (G i)^2)
    (fun i => sq_nonneg _)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro l L w Δ ε W N k M hl hw hvw hk S hS P z I X Z p₀ Y F hF hX s b ρ u V hBox hρ hs J U hU j hj f
  let a₀ (m : ModeIndex) := if m.degree ∈ S then 0 else (1+(m.degree:ℝ))^(2*q)
  let E := fun m i t => stationWaveCut b t u m (J m) i
  let Q := ∑ i, ∑ s, (z i s)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Ioo s (b-ρ)) :
      Summable (fun m => a₀ m * E m i t) ∧
        (∑' m, a₀ m * E m i t) ≤ (G i)^2 * 1^(2*i) * (Q / ((N:ℝ)^r)^2) := by
    have he := hG i M hl hw hvw hk S hS hF hX hBox J (fun m => (hU m).field) t
      ⟨ht.1.le,ht.2.trans_le (sub_le_self _ hρ)⟩
    rw [min_eq_left hi] at he
    have hcost : (G i)^2 * 1^(2*i) * (Q / ((N:ℝ)^r)^2) = (G i/(N:ℝ)^r)^2 * Q := by
      rw [one_pow,div_pow]
      ring
    rw [hcost]
    simpa only [a₀,E,Q,ite_mul,mul_ite,zero_mul,mul_zero] using he
  have h := hSwitch isOpen_Ioo hs U a₀ (fun m => ite_nonneg le_rfl (by positivity))
    (fun m => (hU m).continuous) (fun m => (hU m).derivative) E (fun m => (hU m).energy)
    le_rfl (show 0 ≤ Q / ((N:ℝ)^r)^2 by positivity) hE j hj
  have he : (Real.sqrt C / (N:ℝ)^r)^2 * Q = C * 1^(2*j) * (Q / ((N:ℝ)^r)^2) := by
    rw [div_pow,Real.sq_sqrt hC.le,one_pow]
    ring
  rw [he]
  simpa only [a₀,f,ite_mul,zero_mul] using h

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.Stations.Variation.StationVarySum
import QG.Scalar.Measurements.Stations.Waves.StationWaveAngularGain

/-! Angularly weighted energy bounds for differences of station traces. -/

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_energy {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {C : ℝ}, 0 ≤ C → ∀ W : ℕ → ℝ, ∃ L > (0:ℝ),
      ∀ {l L₀ w Δ ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L₀ w Δ K W ε k),
        Pairwise (fun i j => Disjoint (O i).region (O j).region) →
        l+L₀ ≤ a → w+Δ ≤ a → v ≤ w → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ) (t : ℝ) (E : ModeIndex → ℝ),
        (∀ m, 0 ≤ E m) →
        (∀ m, E m ≤ C * (N:ℝ)^3 * t^2 * (1+(m.degree:ℝ)/N)^4 * M.menu.modeMass P z m) →
        ∀ j : ℕ, j ≤ 2 → let f := fun m : ModeIndex => E m / (1+(m.degree:ℝ))^j
          Summable f ∧ (∑' m, f m) ≤ L * (N:ℝ)^(3-j) * t^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B, hB, hTail⟩ := stationVary_tail T
  refine ⟨B, hB, ?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK C hC W
  obtain ⟨U, _, hLow⟩ := hTail ha hv hd hD hlo hhi hδ hK 0 0 hC
  obtain ⟨A, hA, hFull⟩ := stationVary_sum hC W 0
  let coefficient (j : ℕ) := A/d^j + U^2
  let L := max (coefficient 0) (max (coefficient 1) (coefficient 2))
  have hPositive : 0 < coefficient 0 := by
    dsimp [coefficient]
    positivity
  refine ⟨L, hPositive.trans_le (le_max_left _ _), ?_⟩
  intro l L₀ w Δ ε N k M hO hl hw hvw hk P z t E hE h j hj f
  let S := Finset.Icc ⌈d*N⌉₊ ⌊D*N⌋₊
  have hS (i : ℕ) (hi : d*N ≤ (i:ℝ)) (hu : (i:ℝ) ≤ D*N) : i ∈ S :=
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hi, Nat.le_floor hu⟩
  let low (m : ModeIndex) := if m.degree ∈ S then 0 else E m
  have he (m : ModeIndex) (hm : (m.degree:ℝ) < d*N) : E m ≤ low m := by
    have hm' : m.degree ∉ S := fun hmem => hm.not_ge (Nat.ceil_le.mp (Finset.mem_Icc.mp hmem).1)
    exact (ite_eq_right hm').symm.le
  let Q := t^2 * ∑ i, ∑ s, (z i s)^2
  have hQ : 0 ≤ Q :=
    mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFullRaw : Summable E ∧ (∑' m, E m) ≤ A*(N:ℝ)^3*t^2 * ∑ i, ∑ s, (z i s)^2 := by
    simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul] using hFull M hO P z t E hE h
  have hFull' : Summable E ∧ (∑' m, E m) ≤ A*(N:ℝ)^3*Q :=
    ⟨hFullRaw.1, hFullRaw.2.trans_eq (by dsimp only [Q]; ring)⟩
  have hLowRaw : Summable low ∧ (∑' m, low m) ≤ U^2*t^2 * ∑ i, ∑ s, (z i s)^2 := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, div_one] using
      hLow M hl hw hvw hk S hS P z t E hE h
  have hLow' : Summable low ∧ (∑' m, low m) ≤ U^2*Q :=
    ⟨hLowRaw.1, hLowRaw.2.trans_eq (by dsimp only [Q]; ring)⟩
  have hN : (1:ℝ) ≤ N := Nat.one_le_cast.mpr M.grid.scale
  have hGain := stationWaveAngularGain (j := 1) (fun m : ModeIndex => Nat.cast_nonneg (α := ℝ) m.degree)
    hd hN hQ (sq_nonneg U) E hE hFull' low (fun m => ite_nonneg le_rfl (hE m)) he hLow' j
    (by omega)
  have hCoefficient : coefficient j ≤ L := by
    interval_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hGain.1, hGain.2.trans ?_⟩
  calc
    _ ≤ L*(N:ℝ)^(3-j)*Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoefficient
        (pow_nonneg (zero_le_one.trans hN) _)) hQ
    _ = _ := by dsimp only [Q]; ring

end QG.Scalar.Measurements.Stations

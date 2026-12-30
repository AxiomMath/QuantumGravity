import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJetGraph
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJetTail

/-! Angular energy sums for variations with a squared parameter factor. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationVary_envelope (C x M : ℝ) {N : ℝ} (hN : N ≠ 0) :
    C / N * (1 * N^(1+1) * x^(2*1))^2 * M = C * N^3 * x^4 * M := by
  field_simp
  ring

private theorem stationVary_tsum {α : Type} {f g : α → ℝ} (t : ℝ)
    (hf : ∀ m, 0 ≤ f m) (hg : Summable g) (h : ∀ m, f m ≤ t^2 * g m) :
    Summable f ∧ (∑' m, f m) ≤ t^2 * ∑' m, g m := by
  have hMajorant := hg.mul_left (t^2)
  have hSum := Summable.of_nonneg_of_le hf h hMajorant
  refine ⟨hSum, (hSum.tsum_le_tsum h hMajorant).trans_eq ?_⟩
  rw [tsum_mul_left]

theorem stationVary_sum {C : ℝ} (hC : 0 ≤ C) (W : ℕ → ℝ) (q : ℕ) :
    ∃ B > (0:ℝ), ∀ {O : Fin 5 → Disk} {p : ℕ} {T : ∀ i, StationAngularCutoff (O i) p}
      {l L u Δ K ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu T l L u Δ K W ε k),
      Pairwise (fun i j => Disjoint (O i).region (O j).region) →
      ∀ (P : Layout k) (z : P.Ports → Bool → ℝ) (D : ℝ) (E : ModeIndex → ℝ),
      (∀ m, 0 ≤ E m) →
      (∀ m, E m ≤ C * (N:ℝ)^3 * D^2 * (1+(m.degree:ℝ)/N)^4 * M.menu.modeMass P z m) →
        let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * E m
        Summable f ∧ (∑' m, f m) ≤ B * (N:ℝ)^(2*q+3) * D^2 * ∑ i, ∑ s, (z i s)^2 := by
  let A := C * ((2:ℝ)^(2*(2+q)) * (1+W (2+q)))
  let B := max 1 A
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro O p T l L u Δ K ε N k M hO P z D E hE h f
  let G (m : ModeIndex) := C * (N:ℝ)^3 * (1+(m.degree:ℝ)/N)^4 * M.menu.modeMass P z m
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr M.grid.scale
  have hG (m : ModeIndex) : 0 ≤ G m :=
    mul_nonneg (by positivity) (M.menu.modeMass_nonneg P z m)
  obtain ⟨hSummable, hBound⟩ := M.jet_graph hO P z 1 1 q (X := C) (B := 1) hC hG
    (fun m => (stationVary_envelope C _ _ hN.ne').ge)
  have hPower : (N:ℝ)^(2*(1+1+q)) / N = (N:ℝ)^(2*q+3) := by
    rw [show 2*(1+1+q) = (2*q+3)+1 by omega, pow_succ, mul_div_cancel_right₀ _ hN.ne']
  have hBound' : (∑' m : ModeIndex, (1+(m.degree:ℝ))^(2*q) * G m) ≤
      A * (N:ℝ)^(2*q+3) * ∑ i, ∑ s, (z i s)^2 := by
    simpa only [hPower, one_pow, mul_one, A] using hBound
  have hBoundB := hBound'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 A) (by positivity : 0 ≤ (N:ℝ)^(2*q+3)))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg (z i s)))
  have hMajor (m : ModeIndex) : f m ≤ D^2 * ((1+(m.degree:ℝ))^(2*q) * G m) := by
    have hm : E m ≤ D^2 * G m := (h m).trans_eq (by dsimp only [G]; ring)
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1+(m.degree:ℝ))^(2*q))).trans_eq
      (mul_left_comm _ _ _)
  obtain ⟨hf, hSum⟩ := stationVary_tsum D (fun m => mul_nonneg (by positivity) (hE m))
    hSummable hMajor
  refine ⟨hf, hSum.trans ?_⟩
  calc
    _ ≤ D^2 * (B * (N:ℝ)^(2*q+3) * ∑ i, ∑ s, (z i s)^2) :=
      mul_le_mul_of_nonneg_left hBoundB (sq_nonneg D)
    _ = _ := by ring

theorem stationVary_tail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ (q r : ℕ) {C : ℝ}, 0 ≤ C → ∃ A ≥ (0:ℝ),
      ∀ {l L u Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l L u Δ K W ε k),
        l+L ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ i : ℕ, d*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ S) →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ) (t : ℝ) (E : ModeIndex → ℝ),
        (∀ m, 0 ≤ E m) →
        (∀ m, E m ≤ C * (N:ℝ)^3 * t^2 * (1+(m.degree:ℝ)/N)^4 * M.menu.modeMass P z m) →
          let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * (if m.degree ∈ S then 0 else E m)
          Summable f ∧ (∑' m, f m) ≤ (A/(N:ℝ)^r)^2 * t^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B, hB, hTail⟩ := stationAngularJetTail T
  refine ⟨B, hB, ?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK q r C hC
  obtain ⟨A, hA, hEstimate⟩ := hTail ha hv hd hD hlo hhi hδ hK 1 1 q r (X := C) (A := 1) hC
  refine ⟨A, hA, ?_⟩
  intro l L u Δ ε W N k M hl hu hvu hCount S hS P z t E hE h f
  let G (m : ModeIndex) := C * (N:ℝ)^3 * (1+(m.degree:ℝ)/N)^4 * M.menu.modeMass P z m
  let g (m : ModeIndex) := (1+(m.degree:ℝ))^(2*q) * (if m.degree ∈ S then 0 else G m)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr M.grid.scale
  have hG (m : ModeIndex) : 0 ≤ G m :=
    mul_nonneg (by positivity) (M.menu.modeMass_nonneg P z m)
  obtain ⟨hSummable, hBound⟩ := hEstimate M hl hu hvu hCount S hS P z G hG
    (fun m => (stationVary_envelope C _ _ hN.ne').ge)
  have hNonneg (m : ModeIndex) : 0 ≤ f m := by
    by_cases hm : m.degree ∈ S
    · simp [f, hm]
    · exact mul_nonneg (by positivity) (by simpa only [ite_eq_right hm] using hE m)
  have hMajor (m : ModeIndex) : f m ≤ t^2 * g m := by
    by_cases hm : m.degree ∈ S
    · simp [f, g, hm]
    · have hScaled : E m ≤ t^2 * G m := (h m).trans_eq (by dsimp only [G]; ring)
      simp only [f, g, ite_eq_right hm]
      exact (mul_le_mul_of_nonneg_left hScaled (by positivity : 0 ≤ (1+(m.degree:ℝ))^(2*q))).trans_eq
        (mul_left_comm _ _ _)
  obtain ⟨hf, hSum⟩ := stationVary_tsum t hNonneg (show Summable g from hSummable) hMajor
  refine ⟨hf, hSum.trans ?_⟩
  calc
    _ ≤ t^2 * ((A/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg t)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations

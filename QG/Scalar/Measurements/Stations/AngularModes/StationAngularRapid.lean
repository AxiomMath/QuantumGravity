import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTail

/-! One error bound with a spare power of N for the radial energy. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The second degree moment controls both terms in the affine energy
and the half-order form. The same error applies on arbitrary sublists. -/
theorem stationAngularRapid {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) η ∧
      ∀ᶠ N : ℕ in atTop, ∀ {l A u Δ ε : ℝ} {W : ℕ → ℝ} {k : Scale N}
        (M : StationAngularMenu T l A u Δ K W ε k),
        l+A ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ j : ℕ, d*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ S) →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ),
          let f := fun m : ModeIndex => if m.degree ∈ S then 0 else M.menu.modeMass P z m
          let E := (η N/(N:ℝ))^2 * ∑ i, ∑ s, (z i s)^2
          Summable f ∧ (∑' m, f m) ≤ E ∧
            Summable (fun m => angular m * f m) ∧ (∑' m, angular m * f m) ≤ E := by
  obtain ⟨B,hB,hTail⟩ := stationAngularTail T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK
  let good (N : ℕ) (y : ℝ) : Prop := 0 ≤ y ∧
    ∀ {l A u Δ ε : ℝ} {W : ℕ → ℝ} {k : Scale N}
      (M : StationAngularMenu T l A u Δ K W ε k),
      l+A ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
      ∀ (S : Finset ℕ), (∀ j : ℕ, d*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ S) →
      ∀ (P : Layout k) (z : P.Ports → Bool → ℝ),
        let f := fun m : ModeIndex => ((m.degree:ℝ)+1)^2 *
          (if m.degree ∈ S then 0 else M.menu.modeMass P z m)
        Summable f ∧ (∑' m, f m) ≤ (y/N)^2 * ∑ i, ∑ s, (z i s)^2
  have hMono {N y y'} (h : good N y) (hy : y ≤ y') : good N y' := by
    refine ⟨h.1.trans hy,?_⟩
    intro l A u Δ ε W k M hl hu hvu hc S hS P z f
    obtain ⟨hs,he⟩ := h.2 M hl hu hvu hc S hS P z
    exact ⟨hs,he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg h.1 (Nat.cast_nonneg N)) (div_le_div_of_nonneg_right hy (Nat.cast_nonneg N)) _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hRates (m : ℕ) : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, good n (C/(n:ℝ)^m) := by
    obtain ⟨C,hC,h⟩ := hTail ha hv hd hD hlo hhi hδ hK 2 (m+1)
    refine ⟨C,hC,Eventually.of_forall fun N => ⟨by positivity,?_⟩⟩
    intro l A u Δ ε W k M hl hu hvu hc S hS P z
    simpa only [div_div,← pow_succ] using h M hl hu hvu hc S hS P z
  obtain ⟨η,hη,hr,h⟩ := pilotRim_choose_rapid_bound good hMono hRates
  refine ⟨η,hη,hr,?_⟩
  filter_upwards [h] with N hN
  intro l A u Δ ε W k M hl hu hvu hc S hS P z f E
  let g := fun m : ModeIndex => ((m.degree:ℝ)+1)^2 * f m
  have hf (m) : 0 ≤ f m := by
    unfold f
    split
    · exact le_rfl
    · exact M.menu.modeMass_nonneg P z _
  have hs : Summable g ∧ (∑' m, g m) ≤ E := hN.2 M hl hu hvu hc S hS P z
  have hBound {b : ModeIndex → ℝ} (hb : ∀ m, 0 ≤ b m) (hle : ∀ m, b m ≤ g m) :
      Summable b ∧ (∑' m, b m) ≤ E := by
    have hb' := Summable.of_nonneg_of_le hb hle hs.1
    exact ⟨hb',(hb'.tsum_le_tsum hle hs.1).trans hs.2⟩
  obtain ⟨h₁,h₂⟩ := hBound hf fun m => le_mul_of_one_le_left (hf m)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m.degree)))
  refine ⟨h₁,h₂,hBound (fun m => mul_nonneg (by unfold angular; positivity) (hf m)) ?_⟩
  intro m
  exact mul_le_mul_of_nonneg_right (by unfold angular; nlinarith [Nat.cast_nonneg (α := ℝ) m.degree])
    (hf m)

end QG.Scalar.Measurements.Stations

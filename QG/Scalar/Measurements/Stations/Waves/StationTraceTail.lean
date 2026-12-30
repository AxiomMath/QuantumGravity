import QG.Scalar.Measurements.Stations.AngularModes.StationAngularJetTail
import QG.Scalar.Measurements.Stations.Cells.StationTraceJets

/-! The omitted list has rapidly small differentiated trace energy. -/

open MeasureTheory QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem stationTraceTail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ i, StationAngularCutoff (O i) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {e : ℕ} {H : ℝ} (A : Fin (e+1) → ℕ → ℝ), 0 ≤ H →
      ∀ (j : Fin (e+1)) (q r : ℕ), ∃ C ≥ (0:ℝ),
      ∀ {l L u Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l L u Δ K W ε k),
        l+L ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ i : ℕ, d*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ S) →
        ∀ {P : Layout k} {z : P.Ports → Bool → ℝ}
          {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {t : StationCellPoint}
          {Y : Profile} {F : ℕ → Profile},
          StationTraceJets I X Z t e N H A (M.menu.modeMass P z) Y F →
          let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) *
            (if m.degree ∈ S then 0 else stationCellTraceEnergy (F j.val) m)
          Summable f ∧ (∑' m, f m) ≤ (C/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B,hB,hTail⟩ := stationAngularJetTail T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK e H A hH j q r
  have h := hTail ha hv hd hD hlo hhi hδ hK
  obtain ⟨C₀,_,h₀⟩ := h j.val 0 (q+1) r (A := A j 0) hH
  obtain ⟨C₁,_,h₁⟩ := h j.val 1 q r (A := A j 1) hH
  refine ⟨Real.sqrt (C₀^2+C₁^2),Real.sqrt_nonneg _,?_⟩
  intro l L u Δ ε W N k M hl hu hvu hCount S hS P z I X Z t Y F hF f
  let E (n : ℕ) (m : ModeIndex) := ∫ x, (iteratedDeriv n (F j.val m) x)^2
  have hp (n m) : 0 ≤ E n m := integral_nonneg fun _ => sq_nonneg _
  let g (n b : ℕ) (m : ModeIndex) := (1+(m.degree:ℝ))^(2*b) *
    (if m.degree ∈ S then 0 else E n m)
  obtain ⟨hs₀,hb₀⟩ := h₀ M hl hu hvu hCount S hS P z (E 0) (hp 0)
    (fun m => (hF.integral m j 0).2)
  obtain ⟨hs₁,hb₁⟩ := h₁ M hl hu hvu hCount S hS P z (E 1) (hp 1)
    (fun m => (hF.integral m j 1).2)
  have he : f = fun m => g 0 (q+1) m + g 1 q m := by
    funext m
    by_cases hm : m.degree ∈ S
    · simp [f,g,hm]
    simp only [f,g,ite_eq_right hm]
    exact stationCellTraceEnergy_eq (F j.val) m q (fun l => (hF.integral m j l).1)
  change Summable (g 0 (q+1)) at hs₀
  change Summable (g 1 q) at hs₁
  rw [he]
  refine ⟨hs₀.add hs₁,?_⟩
  rw [hs₀.tsum_add hs₁]
  refine (add_le_add hb₀ hb₁).trans_eq ?_
  rw [div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  ring

end QG.Scalar.Measurements.Stations

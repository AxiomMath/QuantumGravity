import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthColumn
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthMass

/-! A single rapid majorant for both radial masses of the angular error. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The two weighted errors reserve a factor 1/N for the thin radial cells. -/
theorem stationAzimuth_rapid {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ X ≥ (1:ℝ), ∀ {a D δ K : ℝ}, 0 < a → 0 < D → X*(a+a)^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {ε : ℕ → ℝ}, (∀ N, 0 < ε N) → rapid atTop (fun n : ℕ => (n:ℝ)) ε →
      ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ rapid atTop (fun n : ℕ => (n:ℝ)) η ∧
      ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {W : ℕ → ℝ}
        (M : StationAngularMenu T a a a a K W (ε N) k),
        (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (q : Finset ℕ), (∀ l : ℕ, a/2*N ≤ (l:ℝ) → (l:ℝ) ≤ D*N → l ∈ q) →
        ∀ (B : StationAzimuthBasis modes) (P : Layout k) (z : P.Ports → Bool → ℝ),
          let d := fun j => M.menu.column j -
            B.cut (stationAzimuthWindow N a j.2.1) q (M.menu.column j)
          let b := stationAzimuthCoeff P z d
          let f := fun m => ∑ i, ((b m i false)^2 + (b m i true)^2)
          let E := (η N/N)^2 * ∑ j, ∑ s, (z j s)^2
          Summable f ∧ (∑' m, f m) ≤ E ∧
            Summable (fun m => angular m * f m) ∧ (∑' m, angular m * f m) ≤ E := by
  obtain ⟨X,hX,hColumn⟩ := stationAzimuth_column T
  refine ⟨X,hX,?_⟩
  intro a D δ K ha hD hHi hδ hK ε hε hr
  let good (N : ℕ) (y : ℝ) := 0 ≤ y ∧
    ∀ {k : Scale N} {W : ℕ → ℝ} (M : StationAngularMenu T a a a a K W (ε N) k),
    (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
    ∀ (q : Finset ℕ), (∀ l : ℕ, a/2*N ≤ (l:ℝ) → (l:ℝ) ≤ D*N → l ∈ q) →
    ∀ (B : StationAzimuthBasis modes) (P : Layout k) (z : P.Ports → Bool → ℝ),
      let d := fun j => M.menu.column j -
        B.cut (stationAzimuthWindow N a j.2.1) q (M.menu.column j)
      let b := stationAzimuthCoeff P z d
      let f := fun m => ∑ i, ((b m i false)^2 + (b m i true)^2)
      let E := (y/N)^2 * ∑ j, ∑ s, (z j s)^2
      Summable f ∧ (∑' m, f m) ≤ E ∧
        Summable (fun m => angular m * f m) ∧ (∑' m, angular m * f m) ≤ E
  have hMono {N y y'} (h : good N y) (hy : y ≤ y') : good N y' := by
    refine ⟨h.1.trans hy,?_⟩
    intro k W M hc q hq B P z d b f E
    obtain ⟨hs,hf,hs',hg⟩ := h.2 M hc q hq B P z
    have he : (y/N)^2 * (∑ j, ∑ s, (z j s)^2) ≤ E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg h.1 (Nat.cast_nonneg N))
        (div_le_div_of_nonneg_right hy (Nat.cast_nonneg N)) _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact ⟨hs,hf.trans he,hs',hg.trans he⟩
  have hRates (r : ℕ) : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, good n (C/(n:ℝ)^r) := by
    obtain ⟨C,hC,h⟩ := hColumn ha hD hHi hδ hK hε hr (2+(r+2)+2)
    obtain ⟨L,hL,hMass⟩ := stationAzimuth_mass hδ r
    refine ⟨L*C,mul_nonneg hL hC,?_⟩
    filter_upwards [h] with N hN
    refine ⟨by positivity,?_⟩
    intro k W M hc q hq B P z d
    have hd : ∀ j m, ((N:ℝ)+m.degree)^(2+(r+2)+2) * |d j m| ≤ C :=
      hN M hc q hq B
    simpa only [div_div,← pow_succ] using hMass M.grid.scale hC hc d hd P z
  obtain ⟨η,hη,hR,h⟩ := pilotRim_choose_rapid_bound good hMono hRates
  exact ⟨η,hη,hR,h.mono fun _ hn => hn.2⟩

end QG.Scalar.Measurements.Stations

import QG.Scalar.Laboratory.NewtonMomentumWick

/-! A uniform Wick-centre test on a bounded family of amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open QG.Scalar.Laboratory (NewtonWickCentre)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀)

/-- An eventual Wick-centre test along every convergent admissible family
is uniform in a fixed `X 2` neighborhood under a fixed weight-17 bound. -/
theorem newton_wick_uniform {target : Amp} {q η R : ℝ}
    (h : ∀ f : ℝ → Amp,
      (∀ᶠ L in atTop, Amplitude (f L) ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) (f L))) ∧ X 2 (toEnergy c (f L)) ∧
        normAmp (weightAmp (labelWeight 17) (f L)) ≤ L^(1/4:ℝ)) →
      Tendsto (fun L => xNorm 2 (toEnergy c (f L) - target)) atTop (𝓝 0) →
      ∀ᶠ L in atTop, NewtonWickCentre d P (f L) L q η) :
    ∃ ρ > (0:ℝ), ∀ᶠ L in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → X 2 (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ R →
      xNorm 2 (toEnergy c f - target) ≤ ρ → NewtonWickCentre d P f L q η := by
  classical
  by_contra hNo
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hBad (n : ℕ) (s : ℝ) : ∃ L > s, ∃ f : Amp,
      Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧ X 2 (toEnergy c f) ∧
      normAmp (weightAmp (labelWeight 17) f) ≤ R ∧
      xNorm 2 (toEnergy c f - target) ≤ δ n ∧ ¬ NewtonWickCentre d P f L q η := by
    have hNoRadius : ¬ ∀ᶠ L in atTop, ∀ {f : Amp}, Amplitude f →
        (∀ j, Amplitude (weightAmp (labelWeight j) f)) → X 2 (toEnergy c f) →
        normAmp (weightAmp (labelWeight 17) f) ≤ R →
        xNorm 2 (toEnergy c f - target) ≤ δ n → NewtonWickCentre d P f L q η :=
      fun hEvent => hNo ⟨δ n, by dsimp [δ]; positivity, hEvent⟩
    obtain ⟨L, hL, hFailure⟩ := frequently_atTop'.mp (not_eventually.mp hNoRadius) s
    simp only [not_forall] at hFailure
    obtain ⟨f, hf, hw, hX, hR, hδ, hFail⟩ := hFailure
    exact ⟨L, hL, f, hf, hw, hX, hR, hδ, hFail⟩
  choose pick hPick bad hAmp hWeighted hX hBound hClose hFail using hBad
  let stages : ℕ → ℝ := Nat.rec 0 fun n s => pick n (max (n : ℝ) s)
  let L (n : ℕ) := stages (n + 1)
  let threshold (n : ℕ) := max (n : ℝ) (stages n)
  have hStage (n : ℕ) : threshold n < L n := hPick n (threshold n)
  have hStrict : StrictMono L := strictMono_nat_of_lt_succ fun n =>
    (show L n ≤ threshold (n + 1) from le_max_right _ _).trans_lt (hStage (n + 1))
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left (n : ℝ) (stages n)).trans (hStage n).le)
      tendsto_natCast_atTop_atTop
  let index (s : ℝ) : ℕ := if hs : s ∈ Set.range L then hs.choose else ⌊s⌋₊
  have hIndex (n : ℕ) : index (L n) = n := by
    have hn : L n ∈ Set.range L := ⟨n, rfl⟩
    simp only [index, dite_eq_left hn, show hn.choose = n from hStrict.injective hn.choose_spec]
  have hIndexLimit : Tendsto index atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (L n),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop n] with s hs hFloor
    by_cases hRange : s ∈ Set.range L
    · obtain ⟨k, rfl⟩ := hRange
      rw [hIndex]
      exact hStrict.le_iff_le.mp hs
    · simpa only [index, dite_eq_right hRange] using hFloor
  let f (s : ℝ) := bad (index s) (threshold (index s))
  have hFamily : ∀ᶠ s : ℝ in atTop, Amplitude (f s) ∧
      (∀ j, Amplitude (weightAmp (labelWeight j) (f s))) ∧ X 2 (toEnergy c (f s)) ∧
      normAmp (weightAmp (labelWeight 17) (f s)) ≤ s^(1/4:ℝ) := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop R]
      with s hs
    exact ⟨hAmp _ _, hWeighted _ _, hX _ _, (hBound _ _).trans hs⟩
  have hLimit : Tendsto (fun s => xNorm 2 (toEnergy c (f s) - target)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => hClose (index s) (threshold (index s)))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hIndexLimit)
  obtain ⟨n, hn⟩ := (hL.eventually (h f hFamily hLimit)).exists
  exact hFail n (threshold n) (by simpa only [f, hIndex] using hn)

end QG.Scalar.Fields

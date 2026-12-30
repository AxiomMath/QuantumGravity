import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierCover
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierSupport
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierDensity
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands

/-! Simultaneously avoiding the two exceptional windows of the physical activation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay
open private window_weight_bounds from QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands

set_option autoImplicit false

private theorem carrier_rate {b κ C N : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hN : 0 ≤ N) :
    ∀ᶠ L : ℝ in atTop, ∀ X ≥ (0:ℝ), X ≤ L^(1/4:ℝ) → ∀ Z ≥ (0:ℝ),
      N * (((L*b)^16)⁻¹ * ((κ + C*X)^16 * Z)) ≤ (L^10)⁻¹ * Z := by
  let K := N * (b^16)⁻¹ * (κ+C)^16
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop K] with L hL hK
  intro X hX hX' Z hZ
  have hL₀ := zero_lt_one.trans_le hL
  have hPower : (κ + C*X)^16 ≤ (κ+C)^16 * L^4 := by
    have h₁ : κ + C*X ≤ (κ+C)*L^(1/4:ℝ) := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hκ (Real.one_le_rpow hL (by norm_num)))
        (mul_le_mul_of_nonneg_left hX' hC)
    refine (pow_le_pow_left₀ (by positivity) h₁ 16).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le,
      show (1/4:ℝ) * (16:ℕ) = (4:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ N * (((L*b)^16)⁻¹ * ((κ+C)^16 * L^4 * Z)) := by gcongr
    _ = K * (L^12)⁻¹ * Z := by unfold K; field_simp
    _ ≤ L^2 * (L^12)⁻¹ * Z := by
      have h := hK.trans (le_self_pow₀ hL (by decide : 2 ≠ 0))
      gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1900000 in
/-- At a nonzero energy-coordinate centre use a finite family of tests
controlling the energy of every short radial interval. A macroscopic
energy fraction cannot lie in one such interval. The same projection
enforces the three annular counts and the total energy. -/
theorem newton_carrier_bands {c : Constants} {H : Hilbert}
    (S : Sectors H) (W : Windows) (start : ℝ)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
        ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
          let u := S.scaling L (S.displacement (L • f) v)
          ∃ y : H.E, ‖u-y‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c W n ∧ ¬CellRegion.carrier c W start k ∧ 5 ≤ n := by
  classical
  refine newton_energy_cover c (fun p hp => (hP p hp).1) hCompact
    (fun L f =>
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
        ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
          let u := S.scaling L (S.displacement (L • f) v)
          ∃ y : H.E, ‖u-y‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c W n ∧ ¬CellRegion.carrier c W start k ∧ 5 ≤ n) ?_
  intro p hp
  obtain ⟨I,b,C,r,hb,hC,hr,hI,hLo,hSep,hTest⟩ :=
    newton_energy_annuli c (hP p hp).1 (hP p hp).2
  have hb' : 0 < b/16 := by positivity
  obtain ⟨μ,hμ,hNull,ρ,hρ,ε,hε,hSmall⟩ := newton_carrier_density c (hP p hp).1 hb'
  obtain ⟨δ,hδ,T,hMass,hT⟩ := newton_carrier_cover μ hε
  let ι := Option (Fin 3) ⊕ ↥T
  let κ := max c.mass⁻¹ (b * c.mass)⁻¹
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hκ : 0 ≤ κ := (inv_nonneg.mpr hc.le).trans (le_max_left _ _)
  let w : ι → Space3 → ℝ :=
    Sum.elim (newtonWindowWeight c I) (fun s k => s.val.indicator id (legEnergy c k))
  obtain ⟨hw₀,hBound₀⟩ := window_weight_bounds c hb I hI hLo
  have hw (i : ι) : Measurable (w i) := by
    cases i with
    | inl i => exact hw₀ i
    | inr s =>
      have hleg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
      exact (measurable_id.indicator (hMass s.val s.property).1).comp hleg
  have hBound (i : ι) (k : Space3) : |w i k| ≤ κ * (c.hbar * ‖k‖) := by
    cases i with
    | inl i => exact hBound₀ i k
    | inr s =>
      change |s.val.indicator id (legEnergy c k)| ≤ _
      by_cases hk : legEnergy c k ∈ s.val
      · rw [indicator_of_mem hk, id_eq]
        exact hBound₀ none k
      · rw [indicator_of_notMem hk, abs_zero]
        exact mul_nonneg hκ (mul_nonneg c.quantum.le (norm_nonneg _))
  obtain ⟨M,hM,hCut⟩ := newton_band_intersection_finite ι (c := c) S hκ 16
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [newton_carrier_support c W start hb hC hδ T hT, eventually_ge_atTop (1:ℝ),
    carrier_rate hb' hκ hM (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
    with L hSupport hL hRate
  intro f hE hClose hf hfW h₁₇ v z hz u
  obtain ⟨hMin,hMax,hCount⟩ := hTest f hf hE (hClose.trans (min_le_left _ _))
  have hz' : Graph ((S.fock c.hbar).energy.power ((16:ℕ):ℝ)) v z := by
    simpa only [Nat.cast_ofNat] using hz
  obtain ⟨y,hy,hySupport⟩ := hCut w hw hBound hL hf hfW hz' _ hb'
  refine ⟨y,hy.trans (hRate _ (Real.sqrt_nonneg _) h₁₇ _ (norm_nonneg _)),fun n => ?_⟩
  filter_upwards [hySupport n] with k hk
  intro hne
  refine hSupport I hLo hSep (fun i => (pairAmp f (weightAmp (newtonWindowWeight c I i) f)).re)
    hMin hMax hCount ?_ ?_
  · intro i
    obtain ⟨h₁,h₂⟩ := hk hne (.inl i)
    exact ⟨le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (by linarith : b/16 ≤ b) _) (sq_nonneg L)) h₁,
      h₂.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (by linarith : b/16 ≤ b)) (sq_nonneg L))⟩
  · intro s hs
    have h₁ := hSmall s (hMass s hs).1 (hMass s hs).2 hE (hClose.trans (min_le_right _ _))
    refine (hk hne (.inr ⟨s,hs⟩)).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ (le_refl (b/16))) (sq_nonneg L)).trans_eq
      (by ring)

end QG.Scalar.Fields

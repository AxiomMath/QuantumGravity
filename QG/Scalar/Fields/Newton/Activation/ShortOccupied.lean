import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

/-! Arbitrary inverse-power carrier exclusion and the two occupied actions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (occupiedProjection)
open private window_weight_bounds from QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

set_option autoImplicit false

set_option maxHeartbeats 1900000 in
/-- At a nonzero energy-coordinate centre use a finite family of tests
controlling the energy of every short radial interval. A macroscopic
energy fraction cannot lie in one such interval. The same projection
enforces the three annular counts and the total energy. -/
theorem short_carrier_bands {c : Constants} {H : Hilbert}
    (S : Sectors H) (W : Windows) (start : ℝ)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) (k : ℕ) :
    let n : ℕ := 4*(k+4)
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight (n+1)) f) ≤ L^(1/4:ℝ) →
        ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
          let u := S.scaling L (S.displacement (L • f) v)
          ∃ y : H.E, ‖u-y‖ ≤ (L^k)⁻¹ * ‖z‖ ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c W n ∧ ¬CellRegion.carrier c W start k ∧ 5 ≤ n := by
  classical
  intro n
  refine newton_energy_cover c (fun p hp => (hP p hp).1) hCompact
    (fun L f =>
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight (n+1)) f) ≤ L^(1/4:ℝ) →
        ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
          let u := S.scaling L (S.displacement (L • f) v)
          ∃ y : H.E, ‖u-y‖ ≤ (L^k)⁻¹ * ‖z‖ ∧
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
  obtain ⟨M,hM,hCut⟩ := newton_band_intersection_finite ι (c := c) S hκ n
  let price := (Fintype.card ι : ℝ) * ((b/16)^n)⁻¹ * (κ+M)^n
  refine ⟨min r ρ,lt_min hr hρ,?_⟩
  filter_upwards [newton_carrier_support c W start hb hC hδ T hT, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop price] with L hSupport hL hPrice
  intro f hE hClose hf hfW hQuarter v z hz u
  obtain ⟨hMin,hMax,hCount⟩ := hTest f hf hE (hClose.trans (min_le_left _ _))
  obtain ⟨y, hy, hySupport⟩ := hCut w hw hBound hL hf hfW hz _ hb'
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let N := normAmp (weightAmp (labelWeight (n+1)) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hCutoff : κ + M*N ≤ (κ+M) * L^(1/4 : ℝ) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hκ (Real.one_le_rpow hL (by norm_num)))
      (mul_le_mul_of_nonneg_left hQuarter hM)
  have hPower : (κ + M*N)^n ≤ (κ+M)^n * L^(k+4) := calc
    _ ≤ ((κ+M) * L^(1/4 : ℝ))^n :=
      pow_le_pow_left₀ (add_nonneg hκ (mul_nonneg hM hN)) hCutoff n
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hLpos.le,
        show (1/4 : ℝ) * (n : ℝ) = ((k+4 : ℕ) : ℝ) by dsimp only [n]; push_cast; ring,
        Real.rpow_natCast]
  have hScale : L * (L^n)⁻¹ * L^(k+4) ≤ (L^k)⁻¹ := by
    have hSize : L * L^(k+4) * L^k ≤ L^n := by
      rw [← pow_succ' L (k+4), ← pow_add]
      apply pow_le_pow_right₀ hL
      dsimp only [n]
      omega
    rw [show L * (L^n)⁻¹ * L^(k+4) = (L * L^(k+4)) / L^n by rw [div_eq_mul_inv]; ring,
      ← one_div]
    exact (div_le_div_iff₀ (pow_pos hLpos _) (pow_pos hLpos _)).2
      (by simpa only [one_mul] using hSize)
  have hTail : ‖u-y‖ ≤ (L^k)⁻¹ * ‖z‖ := calc
    _ ≤ (Fintype.card ι : ℝ) * (((L*(b/16))^n)⁻¹ * ((κ + M*N)^n * ‖z‖)) := hy
    _ ≤ (Fintype.card ι : ℝ) * (((L*(b/16))^n)⁻¹ * ((κ+M)^n * L^(k+4) * ‖z‖)) := by
      gcongr
    _ = price * (L^n)⁻¹ * L^(k+4) * ‖z‖ := by simp only [mul_pow, mul_inv_rev, price]; ring
    _ ≤ L * (L^n)⁻¹ * L^(k+4) * ‖z‖ := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
  refine ⟨y, hTail, fun n => ?_⟩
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

/-- A single comparison outside the occupied carrier is fixed by both
actions. The product of their inverses pays twice the comparison error. -/
theorem short_occupied (c : Constants) (W : Canonical.RadialDelay.Windows) (start : ℝ)
    (A B : Unitary completedHilbert completedHilbert)
    (ha : let P := occupiedProjection c W start; ∀ u, A u - u = P (A (P u) - P u))
    (hb : let P := occupiedProjection c W start; ∀ u, B u - u = P (B (P u) - P u))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) (k : ℕ) :
    let n : ℕ := 4*(k+4)
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      normAmp (weightAmp (labelWeight (n+1)) f) ≤ L^(1/4 : ℝ) →
      ∀ {v z : completedHilbert.E}, Graph ((completedSectors.fock c.hbar).energy.power n) v z →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        ‖A.symm (B.symm u) - u‖ ≤ 2 * (L^k)⁻¹ * ‖z‖ := by
  intro n
  obtain ⟨r, hr, hCarrier⟩ := short_carrier_bands (c := c) completedSectors W start hP hCompact k
  refine ⟨r, hr, ?_⟩
  filter_upwards [hCarrier] with L hCarrierL
  intro p hp f hE hClose hf hfw hQuarter v z hz u
  obtain ⟨y, hy, hSupport⟩ := hCarrierL p hp hE hClose hf hfw hQuarter hz
  let C := occupiedProjection c W start
  have hZero : C y = 0 := by
    apply wave_extensionality (base c).F
    intro n
    have hWaveZero : completedSectors.wave n (0 : completedHilbert.E) =ᵐ[volume] 0 := by
      simpa only [zero_smul] using
        completedSectors.wave_smul n (0 : ℂ) (0 : completedHilbert.E)
    filter_upwards [occupiedProjection_wave c W start n y, hSupport n, hWaveZero]
      with k hWave hk hZeroWave
    change (base c).F.wave n (occupiedProjection c W start y) k =
      completedSectors.wave n (0 : completedHilbert.E) k
    rw [hWave, hZeroWave]
    change _ = (0 : Spins n → ℂ)
    by_cases hOn : Canonical.CellRegion.carrier c W start k
    · rw [ite_eq_left hOn]
      change completedSectors.wave n y k = 0
      by_contra hn
      exact (hk hn).2.1 hOn
    · rw [ite_eq_right hOn]
  have hFixed (V : Unitary completedHilbert completedHilbert)
      (hV : ∀ w, V w - w = C (V (C w) - C w)) : V.symm y = y := by
    have hVy : V y = y := sub_eq_zero.mp (by rw [hV, hZero, map_zero, sub_zero, map_zero])
    exact V.symm_apply_eq.mpr hVy.symm
  let U := B.symm.trans A.symm
  have hUy : U y = y := by
    change A.symm (B.symm y) = y
    rw [hFixed B hb, hFixed A ha]
  change ‖U u - u‖ ≤ 2 * (L^k)⁻¹ * ‖z‖
  calc
    _ ≤ ‖U u - y‖ + ‖y - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖U (u - y)‖ + ‖u - y‖ := by rw [map_sub, hUy, norm_sub_rev y u]
    _ = 2 * ‖u - y‖ := by rw [U.norm_map, two_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hy (by norm_num)

end QG.Scalar.Fields

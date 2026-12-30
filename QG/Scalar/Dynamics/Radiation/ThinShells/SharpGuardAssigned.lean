import QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardGeneral
import QG.Scalar.Fields.Returns.Sharp.SharpReturnClosingRows

/-! The two sharp returns from assigned incident rows and annular reads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson QG.Scalar.Fields
open private sharpGuard_softAnnulus_with_firstSupport
  from QG.Scalar.Dynamics.Radiation.ThinShells.SharpGuardAnnulus

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The true-strip comparison and the actual annular projections give
the two obstructions on the assigned rows. -/
theorem sharpReturns_of_assigned_guard {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis)
    (U : Unitary x.H x.H) (hPrincipal : SmallGraphLoss x.F.energy U.symm)
    (hJoined : GraphControl x.F.energy (x.J.trans x.energyMap))
    (hInverse : SmallGraphLoss x.F.energy x.energyMap.symm)
    (hForward : SmallGraphLoss x.F.energy x.energyMap)
    {f : Factors x} {b : Radius} {p : Body.Calibration b} (M : Body.Assignment f p)
    (hRead : ∀ δ > (0:ℝ), ∃ N : ℝ, ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        N ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
        (∀ j, frequency c (k j) ≤ 1) ∧ 20*c.mass < (freeTotal c.hbar k).1) →
      x.energyMap (x.J v) = U v) :
    Canonical.SharpReturns w e := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hWave : x.F.wave = S.wave := by rw [hF]; rfl
  obtain ⟨d, hd, v, hRows, hBounds, hSoft⟩ := sharpReturn_incident_rows M
  have hNorm := hRows.mono fun _ hi => hi.1
  have hShapes := hBounds
  rw [hWave] at hShapes
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hStrip : SharpGuardRapidStrip v := by
    intro κ hκ
    filter_upwards [hRows, ha.eventually_ge_atTop (2:ℝ), ha.eventually (M.narrow κ hκ)]
      with i hRow hA hNarrow
    let δ := (a i)^(-2 : ℝ)
    have hδ : 0 ≤ δ := Real.rpow_nonneg (by linarith only [hA]) _
    have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA]) (by norm_num)
    have hTest := hNarrow (a i-δ) (by constructor <;> linarith only [hA, hδ, hδ₁])
      (a i+δ) (by constructor <;> linarith only [hA, hδ, hδ₁]) (by linarith only [hδ])
      (v i) hRow.2.1 hRow.2.2
    simpa only [a, δ, hRow.1, mul_one] using hTest
  have hUnscaled := sharpGuard_unscaled_of_rapidStrip S hF v hNorm hStrip
    (hBounds.mono fun _ hi n => (hi n).mono fun _ hk σ hn =>
      ⟨(hk σ hn).1, (hk σ hn).2.1⟩) hJoined hInverse
  have hEnergyScale : Tendsto (fun i => d*(a i)^(5/3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/3)).comp ha).const_mul_atTop hd
  have hEnergy := hEnergyScale.eventually_gt_atTop (20*c.mass)
  have hReads (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i : ℕ in atTop, ∀ y : x.H.E,
        (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n y k σ ≠ 0 →
          ((i^8+i^8+3 : ℕ):ℝ) ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
          (∀ j, frequency c (k j) ≤ 1) ∧ d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1) →
        x.energyMap (x.J y) = U y := by
    obtain ⟨N, hN⟩ := hRead δ hδ
    have hCount : ∀ᶠ i : ℕ in atTop, N ≤ ((i^8+i^8+3 : ℕ):ℝ) := by
      have hCountScale := (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [hCountScale.eventually_ge_atTop N] with i hi
      push_cast
      change N ≤ (i:ℝ)^8 at hi
      linarith only [hi, show 0 ≤ (i:ℝ)^8 by positivity]
    filter_upwards [hCount, hEnergy] with i hCount hEnergy y hy
    apply hN y
    rw [hWave]
    intro n
    exact (hy n).mono fun _ hk σ hσ => by
      obtain ⟨hN, hLeg, hFreq, hE⟩ := hk σ hσ
      exact ⟨hCount.trans hN, hLeg, hFreq, hEnergy.trans_le hE⟩
  obtain ⟨radius, hRadius, hTests⟩ := sharpGuard_softAnnulus_with_firstSupport shear S basis hx
  obtain ⟨q, hZero, hAnn, hNonzero, hTensor, hLabel⟩ :=
    sharpReturn_exists_softTensorLabel c hRadius
  let z : Label := ((q, 0), 0)
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hBands : SharpGuardAnnularTests S w z U v := by
    intro large n l u hl hlu
    let L := sharpScale n
    let β := sharpStrength large n
    let g := (L*β) • dilate L (amplitude c.hbar z)
    have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hβ : β ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).ne'
    have hI : Icc l u ⊆ Ioi (0:ℝ) := fun _ ht => hl.trans_le ht.1
    obtain ⟨a₀, ha₀, hBand, hV, K, μ, hμ, hSupport, hTest⟩ :=
      hTests w z hZero hAnn hNonzero hLabel (annular_freeFlight_continuous hAnn)
        hL hβ isCompact_Icc ⟨l, le_rfl, hlu.le⟩ hI
    let V : Set Space3 := {k | a₀ ≤ ‖k‖ ∧ ‖k‖ ≤ 1/c.length}
    let δ := c.length*a₀
    have hδ : 0 < δ := mul_pos hLength ha₀
    have hg : Amplitude g := line_valid (dilate_valid (zero_lt_one.trans_le hL) hAnn.1) _
    have hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0 := ae_of_all _ fun k hk => by
      funext j
      simp [g, dilate, congrFun (hSupport k hk) j]
    have hLocal (q : Amp) (hq : Amplitude q) (hqV : ∀ᵐ k ∂volume, k ∈ V → q k = 0)
        (y : x.H.E) : S.displacement g (S.displacement q y) =
          S.displacement q (S.displacement g y) := by
      have hPair : pairAmp g q = 0 := by
        unfold pairAmp
        trans ∫ _ : Space3, (0 : ℂ)
        · apply integral_congr_ae
          filter_upwards [hgV, hqV] with k hgk hqk
          by_cases hk : k ∈ V
          · simp [hqk hk]
          · simp [hgk hk]
        · simp
      rw [S.displacement_swap hg hq, hPair, Complex.zero_im, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_smul]
    have hIn : ∀ᶠ i : ℕ in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 →
        (∀ j, k j ∉ V ∧ frequency c (k j) ≤ 1) ∧ n = i^8+i^8+3 ∧
          d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
      have hRadius : 0 < min a₀ (1/c.length) := lt_min ha₀ (by positivity)
      filter_upwards [hSoft _ hRadius, hBounds] with i hSoft hBound n
      filter_upwards [hSoft n, hBound n] with k hk hB σ hσ
      rw [← hWave] at hσ
      obtain ⟨hN, _, hE⟩ := hB σ hσ
      refine ⟨fun j => ⟨fun hj => ((hk σ hσ j).trans_le (min_le_left _ _)).not_ge hj.1, ?_⟩, hN, hE⟩
      change c.length * ‖k j‖ ≤ 1
      rw [mul_comm]
      exact (le_div_iff₀ hLength).mp ((hk σ hσ j).le.trans (min_le_right _ _))
    refine ⟨δ, hδ, V, hV, K, μ, hμ, hBand, hgV, hTest, ?_, ?_⟩
    · intro cutoff
      filter_upwards [hIn, hReads δ hδ] with i hi hAction
      apply hAction
      let N : ℕ := i^8+i^8+3
      have hCount := sharpReturn_localKick_count_enclosure S hV (S.displacement g) hLocal
        (v := v i) (l := (N:ℝ)) (r := (N:ℝ)) (fun m => (hi m).mono fun _ hk σ hσ => by
          obtain ⟨hK, hN, _⟩ := hk σ hσ
          exact ⟨fun j => (hK j).1, by simp only [hN, N, mem_Icc, le_refl, and_self]⟩) cutoff
      have hEnergy := sharpReturn_localKick_frequency_energy c S hV
        (fun k hk => (hBand k hk).2) (S.displacement g) hLocal (v := v i)
        (fun m => (hi m).mono fun _ hk σ hσ => ⟨(hk σ hσ).1, (hk σ hσ).2.2⟩) cutoff
      intro m
      filter_upwards [hCount m, hEnergy m] with k hc he σ hσ
      obtain ⟨⟨j, hj⟩, hN⟩ := hc σ hσ
      exact ⟨hN.1, ⟨j, (hBand (k j) hj).1⟩, he σ hσ⟩
    · have hClosing := sharpReturn_closing_rows_of_annularTests S w z L β hV K hTest hBand v hNorm hIn
      filter_upwards [hClosing, hReads δ hδ] with i hi hAction t ht
      apply hAction
      intro m
      exact ((hi t ht).2 m).mono fun _ hk σ hσ => by
        obtain ⟨hN, hLeg, hFreq, hE⟩ := hk σ hσ
        exact ⟨hN.1, hLeg, hFreq, hE⟩
  exact sharpReturns_of_guardRows_with_slack w e S shear basis hx z hZero hAnn hTensor
    U hPrincipal (sharpReturn_outgoing_of_energyMap S hF hForward) v
    (sharpGuardRows_of_rapidStrip v hNorm hStrip) hd hShapes hUnscaled hBands
    (s := Ioi (0:ℝ)) isOpen_Ioi ⟨1, show (0:ℝ) < 1 from zero_lt_one⟩ Subset.rfl

end QG.Scalar.Dynamics.Radiation

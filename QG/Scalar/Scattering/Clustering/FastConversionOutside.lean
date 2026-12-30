import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Scattering.Clustering.FastConversionSpectator

/-! Smallness of the shifted conversion pairing across separated spectator supports. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical LogMass

open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem fastConversion_smul_support (a : ℂ) {u : x.H.E}
    {P : Shell 3 → Spins 3 → Prop}
    (h : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → P k i) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (a • u) k i ≠ 0 → P k i := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  filter_upwards [S.wave_smul 3 a u, h] with k hk hSupport
  intro i hi
  apply hSupport i
  intro hZero
  apply hi
  change x.F.wave 3 (a • u) k = a • x.F.wave 3 u k at hk
  rw [hk, Pi.smul_apply, hZero, smul_zero]

/-- At sharp occupation three, the shift and insertion leave a pairing
of order `b^12` when the tensor spectators have separated supports. -/
theorem fastConversion_outside (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true) (gain : LowerGainOrdinaryRows p A) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      x.F.number.P {3} u = u → x.F.number.P {3} v = v → fastTwoScalars x u = u →
      ∀ P : Set Space3,
        (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → ∀ j, i j ≠ sc → k j ∉ P) →
        (∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 → ∀ j, i j ≠ sc ∧ k j ∈ P) →
      ∀ t s : ℝ, ‖⟪datedLower L s v, datedLower L t u⟫_ℂ‖ ≤ C * b^12 * ‖u‖ * ‖v‖ := by
  obtain ⟨ηShift, hηShift, CShift, hCShift, hShift⟩ :=
    fastConversion_shift L hp h g gain (M := 1) zero_lt_one
  obtain ⟨ηSplice, hηSplice, CSplice, hCSplice, hSplice⟩ := fastConversion_splice L hp h
  refine ⟨min ηShift ηSplice, lt_min hηShift hηSplice, CShift + 2 * CSplice, by positivity, ?_⟩
  intro b hb hb₁ hsmall
  have hUnit {u v : x.H.E} (hu : boundedEnergy x (b^5) u) (hv : boundedEnergy x (b^5) v)
      (hmu : ‖u‖ ≤ 1) (hmv : ‖v‖ ≤ 1) (hnu : x.F.number.P {3} u = u)
      (hnv : x.F.number.P {3} v = v) (hsc : fastTwoScalars x u = u) (P : Set Space3)
      (huSupport : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → ∀ j, i j ≠ sc → k j ∉ P)
      (hvSupport : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 → ∀ j, i j ≠ sc ∧ k j ∈ P)
      (t s : ℝ) : ‖⟪datedLower L s v, datedLower L t u⟫_ℂ‖ ≤ (CShift + 2 * CSplice) * b^12 := by
    have hnv' : x.F.number.P {((3 : ℕ) : ℝ)} v = v := hnv
    have hvZero := fastConversion_tensor_projection_zero hnv'
      (hvSupport.mono fun _ hk i hi j => (hk i hi j).1)
    obtain ⟨y, z, hy, hz, hError⟩ := hShift hb hb₁ (hsmall.trans (min_le_left _ _))
      1 le_rfl hu hv hmu hmv hnu hnv hsc hvZero t s
    have hEntry (r : ℝ) (w : x.H.E)
        (hr : HasDerivAt (fun q => L.insert.run q (x.F.free r u)) w 0) :
        ‖⟪x.F.free r v, w⟫_ℂ‖ ≤ CSplice * b^12 := by
      have hPrice := hSplice (pow_pos hb 5) (hsmall.trans (min_le_right _ _)) 1 le_rfl
        (lowerClock_free_boundedEnergy r hu) (lowerClock_free_boundedEnergy r hv)
        (fastSharp_free hnu r) (fastSharp_free hnv r) w hr 0
        (fastConversion_spectator_miss_odd p ϑ d A P huSupport hvSupport r)
      rw [sub_zero, free_norm, free_norm] at hPrice
      calc
        _ ≤ CSplice * (b^5)^3 * ‖u‖ * ‖v‖ := hPrice
        _ ≤ CSplice * (b^5)^3 := by
          exact (mul_le_of_le_one_right (by positivity) hmv).trans
            (mul_le_of_le_one_right (by positivity) hmu)
        _ = CSplice * b^15 := by ring
        _ ≤ CSplice * b^12 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hb.le hb₁ (by decide)) hCSplice
    have hDated : ‖⟪datedLower L s v, datedLower L t u⟫_ℂ -
        (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ ≤ CShift * b^12 := by
      simpa only [datedLower, mul_apply_eq_comp] using hError
    calc
      _ ≤ ‖⟪datedLower L s v, datedLower L t u⟫_ℂ -
            (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ +
          ‖⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ‖ := norm_le_norm_sub_add _ _
      _ ≤ CShift * b^12 + (CSplice * b^12 + CSplice * b^12) :=
        add_le_add hDated ((norm_sub_le _ _).trans (add_le_add (hEntry t y hy) (hEntry s z hz)))
      _ = _ := by ring
  intro u v hu hv hnu hnv hsc P huSupport hvSupport t s
  by_cases huZero : u = 0
  · subst u
    simp
  by_cases hvZero : v = 0
  · subst v
    simp
  let normalize (w : x.H.E) := (‖w‖ : ℂ)⁻¹ • w
  have hRecover {w : x.H.E} (hw : w ≠ 0) : (‖w‖ : ℂ) • normalize w = w := by
    dsimp only [normalize]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), one_smul]
  have hNorm {w : x.H.E} (hw : w ≠ 0) : ‖normalize w‖ ≤ 1 := by
    dsimp only [normalize]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hCap {w : x.H.E} (hw : boundedEnergy x (b^5) w) : boundedEnergy x (b^5) (normalize w) := by
    unfold boundedEnergy at hw ⊢
    simp only [normalize, map_smul, hw]
  have hNumber {w : x.H.E} (hw : x.F.number.P {3} w = w) :
      x.F.number.P {3} (normalize w) = normalize w := by
    simp only [normalize, map_smul, hw]
  have hScalar : fastTwoScalars x (normalize u) = normalize u := by
    simp only [normalize, map_smul, hsc]
  have hNormalized := hUnit (hCap hu) (hCap hv) (hNorm huZero) (hNorm hvZero)
    (hNumber hnu) (hNumber hnv) hScalar P
    (fastConversion_smul_support (‖u‖ : ℂ)⁻¹ huSupport)
    (fastConversion_smul_support (‖v‖ : ℂ)⁻¹ hvSupport) t s
  calc
    _ = ‖⟪datedLower L s ((‖v‖ : ℂ) • normalize v),
        datedLower L t ((‖u‖ : ℂ) • normalize u)⟫_ℂ‖ := by
      rw [hRecover hvZero, hRecover huZero]
    _ = ‖u‖ * ‖v‖ * ‖⟪datedLower L s (normalize v), datedLower L t (normalize u)⟫_ℂ‖ := by
      rw [map_smul (datedLower L s) (‖v‖ : ℂ) (normalize v),
        map_smul (datedLower L t) (‖u‖ : ℂ) (normalize u),
        inner_smul_left, inner_smul_right, norm_mul, norm_mul,
        Complex.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg v), Real.norm_of_nonneg (norm_nonneg u)]
      ring
    _ ≤ ‖u‖ * ‖v‖ * ((CShift + 2 * CSplice) * b^12) :=
      mul_le_mul_of_nonneg_left hNormalized (by positivity)
    _ = _ := by ring

end QG.Scalar.Scattering

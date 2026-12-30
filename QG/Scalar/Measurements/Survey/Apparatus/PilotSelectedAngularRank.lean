import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingRawAngularRate
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalSelection

/-! The angular witnesses on the selected reciprocal span and physical axes. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Boson.Labels Canonical.StationSources
open QG.Scalar.Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- Angular truncation on both installed columns, with the exact lattice rank and the
common ordinary-field factor. -/
theorem grazingInstalledReciprocal_angularRank
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0)
    {r α Z V U B δ κ₀ : ℝ} (hr : 0 < r) (hα : 0 < α) (hV : 0 ≤ V)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (order : ℕ) :
    ∃ D ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) {I : Type} [Fintype I] (index : I × Bool ≃ Fin E.n)
      (n : I → Fin 3 → ℤ), Function.Injective n →
      (z κ : Space3) → ∀ {L ε g : ℝ}, (hε : 0 < ε) → ε ≤ 1 → 0 < L → 0 < g →
      let d := δ * ε^4
      let K := κ₀ * (ε^9)⁻¹
      let width := ε^4
      let Q := K * ε^2
      let hd : 0 < d := by dsimp only [d]; positivity
      1 ≤ K*d → 1 ≤ K*d^2 →
      (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) →
      r ≤ ‖z‖ → ‖z‖ ≤ Z →
      (∀ i, ‖grazingReciprocalSite (2*Real.pi/d) (n i)‖ ≤ V*K) →
      (∀ i, α*K*Real.sqrt width ≤ ‖grazingAngularPart z (grazingReciprocalSite (2*Real.pi/d) (n i))‖ ∧
        ‖grazingAngularPart z (grazingReciprocalSite (2*Real.pi/d) (n i))‖ ≤ U*K*Real.sqrt width) →
      (∀ i, ‖grazingReciprocalSite (2*Real.pi/d) (n i) - κ‖ ≤ B*K*d) →
      let T := grazingLiteralReciprocalTT χ b hH hb z hd K width hann n
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (∀ j, ((E.tensor j, 0) : Slice) ∈
        Submodule.span ℝ (Set.range fun p => ((T p, 0) : Slice))) →
      (∀ a : I × Bool → ℝ, g * grazingSlotNorm a ≤
        normAmp (fourierSlice (∑ p, a p • ((T p, 0) : Slice)))) →
      let A := grazingOddAnnulus Q (r*α) (Z*U)
      let cost := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar *
        ((D*ε^(2*order+2)) * Real.sqrt (E.n : ℝ) / g)
      (E.n : ℝ) ≤ (((8*Real.pi/3) * (2*B/(2*Real.pi)+2)^3) * (κ₀*δ^2)^3) * (ε^3)⁻¹ ∧
      ∀ j, angularTail modes cost A (E.q K j) ∧ angularTail modes cost A (E.p K j) := by
  let Ω : Set GrazingAngularParameters :=
    Metric.closedBall 0 Z ×ˢ Metric.closedBall 0 (Z*U) ×ˢ Metric.closedBall 0 V ×ˢ
      Icc δ δ ×ˢ Icc 0 1 ×ˢ Icc (κ₀*δ)⁻¹ (κ₀*δ)⁻¹
  have hΩ : IsCompact Ω :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  obtain ⟨D, hD, raw⟩ := grazingLiteralRawAngularTail_rate χ b hH hb hΩ hV (mul_pos hr hα) order
  refine ⟨D, hD, ?_⟩
  intro c x w E I _ index n hn z κ L ε g hε hε₁ hL hg d K width Q hd hKd hScale
    hann hz₀ hz₁ hξ haξ cover T axes span lower A cost
  have hK : 0 < K := by dsimp only [K]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hz : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz₀)
  let ξ (i : I) := grazingReciprocalSite (2*Real.pi/d) (n i)
  let q (i : I) := K⁻¹ • ξ i
  let v (i : I) := Q⁻¹ • grazingCross z (ξ i)
  have hq (i : I) : ‖q i‖ ≤ V := by
    change ‖K⁻¹ • ξ i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hK).2 (hξ i)
  have hAng (i : I) : α*Q ≤ ‖grazingAngularPart z (ξ i)‖ ∧
      ‖grazingAngularPart z (ξ i)‖ ≤ U*Q := by
    have he : Real.sqrt width = ε^2 := by
      change Real.sqrt (ε^4) = _
      rw [show ε^4 = (ε^2)^2 by ring, Real.sqrt_sq (by positivity)]
    simpa only [he, mul_assoc, Q] using haξ i
  have hvNorm (i : I) : ‖v i‖ = ‖z‖ * (‖grazingAngularPart z (ξ i)‖ / Q) := by
    have hCross : ‖grazingCross z (ξ i)‖ = ‖z‖ * ‖grazingAngularPart z (ξ i)‖ := by
      have he := grazingCross_norm_sq_angular hz (ξ i)
      rw [← mul_pow] at he
      have hs := congrArg Real.sqrt he
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
      exact hs
    change ‖Q⁻¹ • grazingCross z (ξ i)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le), hCross]
    ring
  have hvLow (i : I) : r*α ≤ ‖v i‖ := by
    rw [hvNorm]
    exact mul_le_mul hz₀ ((le_div_iff₀ hQ).2 (hAng i).1) hα.le (norm_nonneg _)
  have hvHigh (i : I) : ‖v i‖ ≤ Z*U := by
    rw [hvNorm]
    exact mul_le_mul hz₁ ((div_le_iff₀ hQ).2 (hAng i).2) (by positivity)
      ((norm_nonneg z).trans hz₁)
  have hc (i : I) (a : Axis) : grazingCross z (q i) a = ε^2 * v i a := by
    change grazingCross z (K⁻¹ • ξ i) a = ε^2 * (Q⁻¹ • grazingCross z (ξ i)) a
    rw [PiLp.smul_apply, smul_eq_mul]
    have he : grazingCross z (K⁻¹ • ξ i) a = K⁻¹ * grazingCross z (ξ i) a := by
      simp only [grazingCross_apply, PiLp.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ K⁻¹, Finset.mul_sum]
    rw [he, ← mul_assoc, show ε^2 * Q⁻¹ = K⁻¹ by dsimp only [Q]; field_simp]
  have hCarrier (i : I) : K • q i = ξ i := smul_inv_smul₀ hK.ne' _
  have hΩmem (i : I) : (z, v i, q i, δ, ε, (κ₀*δ)⁻¹) ∈ Ω := by
    simp [Ω, Metric.mem_closedBall, dist_zero_right, hz₁, hvHigh i, hq i, hε.le, hε₁]
  let T' := T ∘ index.symm
  have ht (j : Fin E.n) :
      angularTail modes (D*ε^(2*order+2)*Real.sqrt K) A
        (weightedAmp (fourierSlice ((T' j, 0) : Slice)) positionWeight) ∧
      angularTail modes (D*ε^(2*order+2)*(Real.sqrt K)⁻¹) A
        (weightedAmp (fourierSlice ((T' j, 0) : Slice)) momentumWeight) := by
    let p := index.symm j
    have h := raw z (v p.1) (q p.1) hδ hε hκ₀ (hΩmem p.1) (hc p.1)
      (hq p.1) (hvLow p.1) (hvHigh p.1) hKd hann p.2
    have heq : grazingLiteralTT χ b hH hb z (K • q p.1) hd K width p.2 hann = T' j := by
      rw [hCarrier]
      rfl
    dsimp only at h
    rw [show κ₀ * (ε^9)⁻¹ = K from rfl, heq] at h
    exact h
  have span' (j : Fin E.n) : ((E.tensor j, 0) : Slice) ∈
      Submodule.span ℝ (Set.range fun l => ((T' l, 0) : Slice)) := by
    rw [show (Set.range fun l => ((T' l, 0) : Slice)) = (Set.range fun p => ((T p, 0) : Slice))
      from index.symm.surjective.range_comp (fun p => ((T p, 0) : Slice))]
    exact span j
  let label (j : Fin E.n) := (n (index.symm j).1, (index.symm j).2)
  have labelInj : Function.Injective label := by
    intro a b hab
    apply index.symm.injective
    exact Prod.ext (hn (congrArg Prod.fst hab))
      (congrArg (fun p : (Fin 3 → ℤ) × Bool => p.2) hab)
  have count := grazingReciprocalSlots_card label labelInj κ (δ := 2*Real.pi)
    (by positivity) hB hK hd hScale (fun j => cover (index.symm j).1)
  have hKD : K*d^2 = κ₀*δ^2*ε⁻¹ := by
    dsimp only [K, d]
    field_simp
  have hRank : (E.n : ℝ) ≤ (((8*Real.pi/3) * (2*B/(2*Real.pi)+2)^3) * (κ₀*δ^2)^3) * (ε^3)⁻¹ := by
    rw [Real.sq_sqrt (by positivity), hKD, mul_pow, inv_pow, ← mul_assoc] at count
    exact count
  refine ⟨hRank, fun j => ?_⟩
  obtain ⟨hqj, hpj⟩ := grazingInstalled_angularFields_of_rawGram E T' modes A hL hK hg
    (by positivity) (by positivity) axes span' (grazingRawGram_reindex index T lower) le_rfl
    (fun l => (ht l).1) (fun l => (ht l).2) j
  have hSq : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hqFactor : ‖fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)‖ * Real.sqrt K =
      ‖fieldScale c.hbar‖ * Real.sqrt c.hbar := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_div c.quantum.le]
    field_simp
  have hpFactor : ‖fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I‖ *
      (Real.sqrt K)⁻¹ = ‖fieldScale c.hbar‖ * Real.sqrt c.hbar := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le]
    field_simp
  have heqQ : ‖fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)‖ *
      (D*ε^(2*order+2)*Real.sqrt K * Real.sqrt (E.n : ℝ) / g) = cost := by
    calc
      _ = (‖fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)‖ * Real.sqrt K) *
          (D*ε^(2*order+2) * Real.sqrt (E.n : ℝ) / g) := by ring
      _ = _ := by rw [hqFactor]
  have heqP : ‖fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I‖ *
      (D*ε^(2*order+2)*(Real.sqrt K)⁻¹ * Real.sqrt (E.n : ℝ) / g) = cost := by
    calc
      _ = (‖fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I‖ * (Real.sqrt K)⁻¹) *
          (D*ε^(2*order+2) * Real.sqrt (E.n : ℝ) / g) := by ring
      _ = _ := by rw [hpFactor]
  exact ⟨heqQ ▸ hqj, heqP ▸ hpj⟩

end QG.Scalar.Laboratory.NativePilotAdmission

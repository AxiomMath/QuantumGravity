import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOrderedPlane

/-! Physical spectral transfers and plateau widths on the actual plane. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

/-- Momentum conservation makes the free energy transfer nonnegative
and the squared-energy transfer a signed angle contraction. -/
theorem wickVertexPlateau_transfers (hbar : ℝ) (p : Space3 × RegularPairFibre) :
    let k := (regularPairChart p).1 0
    let l := (regularPairChart p).1 1
    relativeEntry_wickShellTransfer (fun q => hbar * ‖q‖) p =
      hbar * (‖k‖ + ‖l‖ - ‖k + l‖) ∧
    relativeEntry_wickShellTransfer (fun q => (hbar * ‖q‖)^2) p =
      -2 * hbar^2 * ⟪k, l⟫_ℝ := by
  intro k l
  have hTotal : k + l = p.1 := regularPairChart_total p
  unfold relativeEntry_wickShellTransfer
  change (hbar * ‖k‖ + hbar * ‖l‖ - hbar * ‖p.1‖ = _) ∧
    ((hbar * ‖k‖)^2 + (hbar * ‖l‖)^2 - (hbar * ‖p.1‖)^2 = _)
  rw [← hTotal]
  constructor
  · ring
  · simp only [mul_pow, norm_add_sq_real]
    ring

/-- Bounds for any fixed enlarged band with upper momentum edge `U`.
The incoming leg contributes through its exact conserved momentum. -/
theorem wickVertexPlateau_transfer_bounds {hbar U : ℝ} (hbar₀ : 0 ≤ hbar)
    (p : Space3 × RegularPairFibre)
    (h₀ : ‖(regularPairChart p).1 0‖ ≤ U) (h₁ : ‖(regularPairChart p).1 1‖ ≤ U) :
    |relativeEntry_wickShellTransfer (fun q => hbar * ‖q‖) p| ≤ 2 * hbar * U ∧
    |relativeEntry_wickShellTransfer (fun q => (hbar * ‖q‖)^2) p| ≤ 2 * (hbar * U)^2 := by
  let k := (regularPairChart p).1 0
  let l := (regularPairChart p).1 1
  obtain ⟨hE, hSq⟩ := wickVertexPlateau_transfers hbar p
  change _ = hbar * (‖k‖ + ‖l‖ - ‖k + l‖) at hE
  change _ = -2 * hbar^2 * ⟪k, l⟫_ℝ at hSq
  have hU : 0 ≤ U := (norm_nonneg _).trans h₀
  constructor
  · rw [hE, abs_of_nonneg (mul_nonneg hbar₀ (sub_nonneg.mpr (norm_add_le k l)))]
    calc
      _ ≤ hbar * (U + U) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (k + l)]) hbar₀
      _ = _ := by ring
  · rw [hSq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg hbar)]
    norm_num
    calc
      _ ≤ 2 * hbar^2 * (‖k‖ * ‖l‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k l) (by positivity)
      _ ≤ 2 * hbar^2 * (U * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₀ h₁ (norm_nonneg l) hU) (by positivity)
      _ = _ := by ring

/-- The literal cutoff confines every leg separately to `I_r`. -/
theorem wickVertexPlateau_cutoff_annulus (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {hbar ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) {q : WickVertexMomenta}
    (h : relativeEntry_wickShellGapCutoff R ρ hbar ℓ r q ≠ 0) (j : Fin 3) :
    ‖wickVertexMomenta q j‖ ∈ Icc (1 / (4 * r * ℓ)) r⁻¹ := by
  let v := relativeEntry_wickShellShellRadius q
  change ρ (r*v) * relativeEntry_wickShellScaledGap R hbar ℓ v
    (relativeEntry_wickShellSignedGap hbar q) *
    (R.μ (ℓ * ‖q.1‖ / v) * R.μ (ℓ * ‖q.2.1‖ / v) * R.μ (ℓ * ‖q.2.2‖ / v)) ≠ 0 at h
  obtain ⟨⟨hρ, _⟩, ⟨⟨ha, hb⟩, hc⟩⟩ := mul_ne_zero_iff.mp h |>.imp
    mul_ne_zero_iff.mp (fun h => (mul_ne_zero_iff.mp h).imp mul_ne_zero_iff.mp id)

  have hvlo : 1/4 < r*v := lt_of_not_ge fun hz => hρ (hρ₀ _ hz)
  have hvhi : r*v < 1 := lt_of_not_ge fun hz => hρ (hρ₁ _ hz)
  have hv₀ : 0 < v := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hn]
  have hvScale : v ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr, mul_comm]
    exact hvhi.le
  have hSq : v^2 = ‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2 := by
    unfold v relativeEntry_wickShellShellRadius
    exact Real.sq_sqrt (by positivity)
  have hvLeg : ‖wickVertexMomenta q j‖ ≤ v := by
    fin_cases j
    · change ‖q.1‖ ≤ v
      nlinarith [sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖]
    · change ‖q.2.1‖ ≤ v
      nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.2‖]
    · change ‖q.2.2‖ ≤ v
      nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2.1‖]
  have hRamp : R.μ (ℓ * ‖wickVertexMomenta q j‖ / v) ≠ 0 := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have hLow : v ≤ ℓ * ‖wickVertexMomenta q j‖ := by
    have hn : 1 < ℓ * ‖wickVertexMomenta q j‖ / v := lt_of_not_ge fun hn => hRamp (R.zero _ hn)
    exact (by simpa only [one_mul] using (lt_div_iff₀ hv₀).mp hn : v < _).le
  refine ⟨?_, hvLeg.trans hvScale⟩
  rw [div_le_iff₀ (by positivity : 0 < 4 * r * ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hLow hr.le]

private theorem wickVertexPlateau_of_transfer {ψ : ℝ → ℂ}
    (hψ : ∀ s, |s| ≤ 1 → (∫ t, ψ t * wave t s) = 1) {w δ : ℝ}
    (hw : 0 < w) (hδ : |δ| ≤ w) :
    (∫ t, ψ t * wave (t/w) δ) = 1 := by
  simp_rw [show ∀ t : ℝ, wave (t/w) δ = wave t (δ/w) by
    intro t
    rw [wave, wave, div_mul_eq_mul_div, mul_div_assoc]]
  exact hψ _ (by rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul])

/-- The prescribed widths are `C₁/r` and `C₂/r²`. A fixed enlargement
with outer edge `K/r` costs only the indicated radius-independent constants. -/
theorem wickVertexPlateau_at_widths {ψ : ℝ → ℂ}
    (hψ : ∀ s, |s| ≤ 1 → (∫ t, ψ t * wave t s) = 1)
    {hbar K r C₁ C₂ : ℝ} (hbar₀ : 0 < hbar) (hK : 0 < K) (hr : 0 < r)
    (hC₁ : 2 * hbar * K ≤ C₁) (hC₂ : 2 * (hbar * K)^2 ≤ C₂)
    (p : Space3 × RegularPairFibre)
    (h₀ : ‖(regularPairChart p).1 0‖ ≤ K / r) (h₁ : ‖(regularPairChart p).1 1‖ ≤ K / r) :
    (∫ t, ψ t * wave (t/(C₁/r)) (relativeEntry_wickShellTransfer (fun q => hbar * ‖q‖) p)) = 1 ∧
    (∫ t, ψ t * wave (t/(C₂/r^2))
      (relativeEntry_wickShellTransfer (fun q => (hbar * ‖q‖)^2) p)) = 1 := by
  have h₁pos : 0 < C₁ := (show 0 < 2 * hbar * K by positivity).trans_le hC₁
  have h₂pos : 0 < C₂ := (show 0 < 2 * (hbar * K)^2 by positivity).trans_le hC₂
  obtain ⟨hE, hSq⟩ := wickVertexPlateau_transfer_bounds hbar₀.le p h₀ h₁
  constructor
  · apply wickVertexPlateau_of_transfer hψ (div_pos h₁pos hr)
    refine hE.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hC₁ hr.le
  · apply wickVertexPlateau_of_transfer hψ (div_pos h₂pos (pow_pos hr _))
    refine hSq.trans ?_
    rw [← mul_div_assoc, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hC₂ (by positivity)

end QG.Scalar.Fields

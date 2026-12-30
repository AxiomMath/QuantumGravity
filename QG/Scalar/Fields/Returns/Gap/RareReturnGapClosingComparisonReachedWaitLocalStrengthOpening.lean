import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate
import QG.Scalar.Fields.Returns.Closing.RareReturnChartTail

/-! A uniform joint moment of the actual derivative at the opening kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private coherent_vacuum_distance from QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
open private shift_support normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private incident_cap_of_wave from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate
open private joint_price_of_caps from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalCollision

variable {c : Constants} {x : Realized c} {H : Hilbert}

private theorem strength_opening_norm (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ L, 1 ≤ L →
      ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
        (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) → normAmp g ≤ L*N →
        ∀ {opening : H.E}, HasDerivAt (fun t : ℝ => A.W S B ((t : ℂ) • g) S.vac) opening 0 →
        ‖opening‖ ≤ G L * L^2 := by
  obtain ⟨C, hC, hCost⟩ := rareReturn_annular_wick_cost A hδ hM
  let T := 2*N
  let τ := -1/c.hbar
  let D := |τ| * C * (5*T+3*T^2+T^3)
  let F := rareReturn_annularLog δ
  have hF₁ (L : ℝ) : 1 ≤ F L := le_max_left _ _
  have hF₀ (L : ℝ) : 0 ≤ F L := zero_le_one.trans (hF₁ L)
  have hF : subpower atTop id F 0 := by
    simpa only [F, one_mul, max_eq_right (hF₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨fun L => N + D*(F L)^4,
    freePrice_add (radialSubpower_const _) (radialSubpower_mul (radialSubpower_const _)
      (freePrice_nat hF hF₀ 4)), fun L => by positivity [hF₀ L], ?_⟩
  intro L hL B g hg hgBand hgN opening hOpening
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let U (t : ℝ) := A.W S B ((t : ℂ) • g) S.vac
  have hU₀ : U 0 = S.vac := by simpa [U] using A.W_zero S B S.vac
  have hLocal (t : ℝ) (ht : |t| ≤ 1) : ‖U t - S.vac‖ ≤ (N + D*(F L)^4)*L^2*|t| := by
    let gₜ := (t : ℂ) • g
    have hgt : Amplitude gₜ := amplitude_smul _ hg
    have hz (k : Space3) (hk : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : gₜ k = 0 := by
      simp [gₜ, hgBand k hk]
    have hNorm : normAmp gₜ = |t| * normAmp g := by
      rw [← ampLp_norm hgt, show ampLp gₜ = (t : ℂ) • ampLp g from ampLp_smul _ hg,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hg]
    have hShift : ‖shift gₜ‖ ≤ |t| *(L*T) := by
      have hh := shift_bound hgt
      rw [hNorm] at hh
      calc
        _ ≤ 2 * (|t| * normAmp g) := hh
        _ ≤ 2 * (|t| * (L*N)) := by gcongr
        _ = _ := by dsimp only [T]; ring
    have hS₁ : 0 ≤ |t| := abs_nonneg _
    have hS₂ : |t|^2 ≤ |t| := by nlinarith [mul_nonneg hS₁ (sub_nonneg.mpr ht)]
    have hS₃ : |t|^3 ≤ |t| := by
      exact (by nlinarith [mul_nonneg (sq_nonneg |t|) (sub_nonneg.mpr ht)] : |t|^3 ≤ |t|^2).trans hS₂
    have hW := hCost hL₀ (shift gₜ) B (shift_support hgt hz)
    have hPoly : 5*‖shift gₜ‖ + 3*‖shift gₜ‖^2 + ‖shift gₜ‖^3 ≤
        |t| * (L^3 * (5*T+3*T^2+T^3)) := by
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) hShift 2
      have h₃ := pow_le_pow_left₀ (norm_nonneg _) hShift 3
      rw [mul_pow (|t|) (L*T)] at h₂ h₃
      have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hS₂ (sq_nonneg (L*T)))
      have h₃' := h₃.trans (mul_le_mul_of_nonneg_right hS₃ (by positivity))
      have hL2 : L ≤ L^2 := by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hL)]
      have hL3 : L^2 ≤ L^3 := by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
      have h₁L := mul_le_mul_of_nonneg_left (hL2.trans hL3) (show 0 ≤ |t| *T by positivity)
      have h₂L := mul_le_mul_of_nonneg_left hL3 (show 0 ≤ |t| *T^2 by positivity)
      nlinarith only [hShift, h₂', h₃', h₁L, h₂L]
    have hWick : ‖U t - S.displacement gₜ S.vac‖ ≤ D*(F L)^4*L^2*|t| := by
      change ‖A.W S B gₜ S.vac - S.displacement gₜ S.vac‖ ≤ _
      rw [A.W_apply, ← map_sub, LinearIsometryEquiv.norm_map]
      refine ((A.form (shift gₜ)).vac_bound S B τ).trans
        ((mul_le_mul_of_nonneg_right hW (abs_nonneg τ)).trans ?_)
      change C*(F L)^4/L * (5*‖shift gₜ‖ + 3*‖shift gₜ‖^2 + ‖shift gₜ‖^3) * |τ| ≤ _
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (by positivity))
        (abs_nonneg τ)).trans_eq ?_
      dsimp only [D]
      field_simp [hL₀.ne']
    have hCoh := coherent_vacuum_distance S hgt
    rw [hNorm] at hCoh
    have hCoh' := hCoh.trans (mul_le_mul_of_nonneg_left (hgN.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hL)] :
        L ≤ L^2) hN)) hS₁)
    exact (norm_sub_le_norm_sub_add_norm_sub (U t) (S.displacement gₜ S.vac) S.vac).trans
      ((add_le_add hWick hCoh').trans_eq (by ring))
  change HasDerivAt U opening 0 at hOpening
  rw [hasDerivAt_iff_tendsto_slope_zero] at hOpening
  simp only [zero_add, hU₀] at hOpening
  apply le_of_tendsto hOpening.norm
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 :=
    ((continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hNear, self_mem_nhdsWithin] with t ht hne
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hne), mul_comm |t|]
  exact hLocal t ht.le

/-- The true opening derivative has uniformly bounded rescaled joint
moments with a fixed polynomial loss. Annular support and the two
occupations supply the exact joint cap. -/
theorem rareReturn_closing_incident_opening_joint (A : Shear c) (S : Sectors x.H)
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x) (m : ℕ)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        {g : Amp}, Amplitude g →
        (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) → normAmp g ≤ L*N →
        ∀ {opening : x.H.E}, HasDerivAt (fun t : ℝ => A.W S B ((t : ℂ) • g) S.vac) opening 0 →
        (S.jointEnergy c.hbar 1).graphBound m ((x.F.scaling L).symm opening) (G L * L^2) := by
  obtain ⟨G, hG, hG₀, hNorm⟩ := strength_opening_norm A S hδ hM hN
  let F := rareReturn_annularLog δ
  let E₀ (L : ℝ) := (4*c.hbar*(1+M)) * F L
  let D (L : ℝ) := (3+E₀ L)^m
  have hF₁ (L : ℝ) : 1 ≤ F L := le_max_left _ _
  have hF₀ (L : ℝ) : 0 ≤ F L := zero_le_one.trans (hF₁ L)
  have hF : subpower atTop id F 0 := by
    simpa only [F, one_mul, max_eq_right (hF₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hE₀ (L : ℝ) : 0 ≤ E₀ L := by dsimp only [E₀]; positivity [hF₀ L, c.quantum.le]
  have hD (L : ℝ) : 0 ≤ D L := by dsimp only [D]; positivity [hE₀ L]
  have hPrice : subpower atTop id D 0 := freePrice_nat
    (freePrice_add (radialSubpower_const _) (radialSubpower_mul (radialSubpower_const _) hF))
    (fun L => by positivity [hE₀ L]) m
  refine ⟨fun L => D L*G L, radialSubpower_mul hPrice hG,
    fun L => mul_nonneg (hD L) (hG₀ L), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  intro B hx g hg hgBand hgN opening hOpening
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hOccupation := rareReturn_closing_incident_opening_occupations
    hAssigned w A S B hx hg hOpening
  have hE : x.F.energy.P (Iic (E₀ L/L)) opening = opening := by
    apply incident_cap_of_wave
    intro n
    rw [hF]
    by_cases hn : n ≤ 2
    · let R := 2*(1+M)*F L/L
      have hR : 0 ≤ R := by dsimp only [R]; positivity [hF₀ L]
      filter_upwards [(rareReturn_closing_incident_annulus A S B hδ hM hL₀ hg hgBand hOpening 0).1 n]
        with k hk hTotal
      apply hk
      by_contra! hEach
      have hSum : (freeTotal c.hbar k).1 ≤ (n : ℝ)*(c.hbar*R) := by
        rw [freeTotal_time]
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
            mul_le_mul_of_nonneg_left (hEach j).2 c.quantum.le)
      have hN₂ : (n : ℝ) ≤ 2 := by exact_mod_cast hn
      have hEq : 2*(c.hbar*R) = E₀ L/L := by dsimp only [R, E₀]; ring
      exact hTotal.not_ge (hSum.trans ((mul_le_mul_of_nonneg_right hN₂
        (mul_nonneg c.quantum.le hR)).trans_eq hEq))
    · exact (hOccupation n (by omega) (by omega)).mono fun _ hk _ => hk
  have hCount : x.F.number.P (Iic (2 : ℝ)) opening = opening := by
    rw [hF]
    apply S.ext
    intro n
    have hWave := (S.fock c.hbar).count (Iic (2 : ℝ)) measurableSet_Iic n opening
    change ∀ᵐ k ∂volume,
      S.wave n ((S.fock c.hbar).number.P (Iic 2) opening) k =
        (if (n : ℝ) ∈ Iic 2 then S.wave n opening k else 0) at hWave
    by_cases hn : n ≤ 2
    · filter_upwards [hWave] with k hk
      have hn' : (n : ℝ) ∈ Iic (2 : ℝ) := mem_Iic.mpr (by exact_mod_cast hn)
      simpa only [ite_eq_left hn'] using hk
    · filter_upwards [hWave, hOccupation n (by omega) (by omega)] with k hk hz
      simp only [hk, hz, Pi.zero_apply, ite_self]
  let opening₀ := (x.F.scaling L).symm opening
  have hCapE : x.F.energy.P (Iic (E₀ L)) opening₀ = opening₀ := by
    apply (x.F.scaling L).injective
    rw [rareReturn_reached_comoving_cap S hF hL₀, hE]
    exact ((x.F.scaling L).apply_symm_apply opening).symm
  have hCapN : x.F.number.P (Iic (2 : ℝ)) opening₀ = opening₀ := by
    apply (x.F.scaling L).injective
    rw [← QG.Scalar.Integration.fock_number_scaling x.F hL₀ measurableSet_Iic]
    dsimp only [opening₀]
    rw [LinearIsometryEquiv.apply_symm_apply, hCount]
  obtain ⟨z, hz, hzN⟩ := joint_price_of_caps S hF (hE₀ L)
    (by norm_num : (0 : ℝ) ≤ 2) m hCapE hCapN
  refine ⟨z, hz, hzN.trans ?_⟩
  dsimp only [opening₀]
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ = D L * ‖opening‖ := by simp only [D, show 1+E₀ L+2 = 3+E₀ L by ring]
    _ ≤ D L * (G L * L^2) := mul_le_mul_of_nonneg_left (hNorm L hL B hg hgBand hgN hOpening) (hD L)
    _ = _ := by ring

end QG.Scalar.Fields

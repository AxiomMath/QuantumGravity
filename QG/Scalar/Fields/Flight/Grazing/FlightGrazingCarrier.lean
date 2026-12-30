import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight

/-! The small ball about the moving positive carrier supplies the physical
packet at a fixed date. There is no infrared condition on the uncut field. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem carrier_bound (c : Constants) {κ : ℝ} (hκ : 0 < κ) (ξ : Space3)
    {M : ℝ} (hM : 1 ≤ M) (h₀ : κ ≤ M * ‖ξ‖) (h₁ : ‖ξ‖ ≤ M * κ) :
    let l := Real.sqrt κ
    let r := Real.sqrt (c.hbar * ‖ξ‖)
    0 < r ∧ l ≤ Real.sqrt (M / c.hbar) * r ∧ r ≤ Real.sqrt (c.hbar * M) * l := by
  intro l r
  have hq := c.quantum
  have hM₀ := zero_lt_one.trans_le hM
  have hp : 0 < ‖ξ‖ := pos_of_mul_pos_right (hκ.trans_le h₀) hM₀.le
  refine ⟨Real.sqrt_pos.mpr (mul_pos hq hp),?_,?_⟩
  · unfold l r
    rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div,show M * (c.hbar * ‖ξ‖) / c.hbar =
      M * ‖ξ‖ by field_simp]
    exact Real.sqrt_le_sqrt h₀
  · unfold r l
    rw [← Real.sqrt_mul (by positivity),mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₁ hq.le)

private theorem carrier_mass {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hgf : normAmp g ≤ normAmp f) {δ C : ℝ} (hδ : δ ≤ 1)
    (hm : |(normAmp f)^2 - 1| ≤ δ) (ht : normAmp (f-g) ≤ C*δ) :
    normAmp g ≤ 2 ∧ |(normAmp g)^2 - 1| ≤ (4*C+1)*δ := by
  have hf₂ : normAmp f ≤ 2 := by nlinarith only [(abs_le.mp hm).2,hδ]
  have hDiff : normAmp f - normAmp g ≤ C*δ := by
    rw [← ampLp_norm hf,← ampLp_norm hg]
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← ampLp_sub hf hg,ampLp_norm (amplitude_sub hf hg)]
    exact ht
  have hGap : |(normAmp f)^2 - (normAmp g)^2| ≤ C*δ*4 := by
    have hsum : 0 ≤ normAmp f + normAmp g := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [sq_sub_sq, mul_comm (normAmp f + normAmp g),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hgf) hsum)]
    exact mul_le_mul hDiff (by linarith) hsum ((sub_nonneg.mpr hgf).trans hDiff)
  refine ⟨hgf.trans hf₂,(abs_sub_le _ ((normAmp f)^2) _).trans ?_⟩
  rw [abs_sub_comm _ ((normAmp f)^2)]
  exact (add_le_add hGap hm).trans_eq (by ring)

/-- Use the unweighted tail from the Fourier estimate on the moving
Gaussian series. All weight constants precede both error tolerances. -/
theorem flight_grazing_carrier (c : Constants) {M : ℝ} (hM : 1 ≤ M) :
    ∃ A ≥ M, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ {κ : ℝ}, 0 < κ → ∀ {ξ : Space3}, κ ≤ M*‖ξ‖ → ‖ξ‖ ≤ M*κ →
    ∀ {d : ℝ}, 0 < d → 2*d ≤ ‖ξ‖ →
    ∀ {f : Amp}, Amplitude f → |(normAmp f)^2-1| ≤ δ →
    (∀ a, (∫ k in {k : Space3 | d ≤ ‖k-ξ‖}, ‖f k a‖^2) ≤ δ^2) →
    let u := (Metric.ball ξ d).indicator f
    let l := Real.sqrt κ
    Amplitude u ∧ Amplitude (toAmp c u) ∧ Amplitude (toEnergy c u) ∧
    normAmp (toAmp c u) ≤ A/l ∧ normAmp (toEnergy c u) ≤ A*l ∧
    |(normAmp u)^2-1| ≤ ε ∧ pairAmp u (realMate u) = 0 ∧
    ∀ {lam : ℝ}, Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
      normAmp (ordinaryPacket lam f - ordinaryPacket lam u) ≤ ε := by
  let C := Real.sqrt (Fintype.card Component)
  let A := max M (max (4*Real.sqrt (M/c.hbar)) (4*Real.sqrt (c.hbar*M)))
  have hq := c.quantum
  have hM₀ := zero_lt_one.trans_le hM
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨A,le_max_left ..,?_⟩
  intro ε hε
  let D := (4*C+1) + 2*M*C
  have hD : 0 < D := by unfold D; positivity
  let δ := min 1 (ε/D)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hD)
  have hDδ : D*δ ≤ ε := (le_div_iff₀' hD).mp (min_le_right ..)
  refine ⟨δ,hδ,?_⟩
  intro κ hκ ξ h₀ h₁ d hd hξ f hf hm ht u l
  let r := Real.sqrt (c.hbar * ‖ξ‖)
  have hl : 0 < l := Real.sqrt_pos.mpr hκ
  obtain ⟨hr,hlr,hrl⟩ := carrier_bound c hκ ξ hM h₀ h₁
  obtain ⟨hu,hL,hU,hPair,hg,hTail,hW,hApprox⟩ := flight_grazing_band c hf hd hξ hδ.le ht
  obtain ⟨hu₂,hMass⟩ := carrier_mass hf hu hg (min_le_left ..) hm hTail
  refine ⟨hu,hL,hU,?_,?_,?_,hPair,?_⟩
  · have hRatio : 2*d/‖ξ‖ ≤ 1 := (div_le_one (by linarith : 0 < ‖ξ‖)).mpr hξ
    have hInv : r * normAmp (toAmp c u) ≤ 4 := by
      have he : r * normAmp (toAmp c u) = normAmp (r • toAmp c u) := by
        change _ = normAmp ((r:ℂ) • toAmp c u)
        rw [← ampLp_norm (amplitude_smul _ hL),ampLp_smul _ hL,norm_smul,
          Complex.norm_real,Real.norm_of_nonneg hr.le,ampLp_norm hL]
      have ha : Amplitude (r • toAmp c u) := amplitude_smul (r:ℂ) hL
      rw [he,← ampLp_norm ha]
      refine (norm_le_norm_sub_add _ (ampLp u)).trans ?_
      rw [← ampLp_sub ha hu,ampLp_norm (amplitude_sub ha hu),ampLp_norm hu]
      have hSmall := hApprox.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hRatio)
      change normAmp (r • toAmp c u - u) ≤ normAmp u at hSmall
      linarith
    apply (le_div_iff₀ hl).mpr
    calc
      _ ≤ normAmp (toAmp c u) * (Real.sqrt (M/c.hbar)*r) :=
        mul_le_mul_of_nonneg_left hlr (Real.sqrt_nonneg _)
      _ = (r * normAmp (toAmp c u))*Real.sqrt (M/c.hbar) := by ring
      _ ≤ 4*Real.sqrt (M/c.hbar) := mul_le_mul_of_nonneg_right hInv (Real.sqrt_nonneg _)
      _ ≤ A := (le_max_left ..).trans (le_max_right ..)
  · refine hW.trans ?_
    calc
      _ ≤ 2*(Real.sqrt (c.hbar*M)*l)*2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hrl (by norm_num)) hu₂ (Real.sqrt_nonneg _) (by positivity)
      _ = (4*Real.sqrt (c.hbar*M))*l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hl.le
  · exact hMass.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*M*C)) hδ.le).trans hDδ)
  intro lam hLam hInvLam
  have he : ordinaryPacket lam f - ordinaryPacket lam u = ordinaryPacket lam (f-u) := by
    funext k i
    simp only [ordinaryPacket,realMate,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
      smul_sub,map_sub]
    abel
  rw [he]
  refine (packet_bound hLam hInvLam (amplitude_sub hf hu)).2.trans
    ((mul_le_mul_of_nonneg_left hTail (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 4*C+1))
    hδ.le).trans hDδ

end QG.Scalar.Fields

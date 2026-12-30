import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSum
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice

/-! Interpolation of dyadic prices gives a smaller stage loss for the unprofiled speed. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
open private middle_dyadic_below from QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
open private newton_cubic_dyadic_sum from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

private theorem broad_soft_dyadic_mass (w : SplittingWindows N c) {L : ℝ} (hL : 0 < L)
    (I : Finset ℕ) :
    (∑ i ∈ I, min (L / idealColourCutRadius w i) (idealColourCutRadius w i / L)) ≤
      2 * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
  let R := idealColourCutRadius w
  let I₁ := I.filter (fun i => R i ≤ L)
  let I₂ := I.filter (fun i => ¬ R i ≤ L)
  let d (i : ℕ) := min (L / R i) (R i / L)
  have hR (i : ℕ) : 0 < R i := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hI₁ (i : ℕ) (hi : i ∈ I₁) : R i ≤ L := (Finset.mem_filter.mp hi).2
  have hI₂ (i : ℕ) (hi : i ∈ I₂) : L ≤ R i := le_of_not_ge (Finset.mem_filter.mp hi).2
  have hSqrt {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) : t ≤ t^(1/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  change (∑ i ∈ I, d i) ≤ _
  calc
    _ = (∑ i ∈ I₁, d i) + (∑ i ∈ I₂, d i) :=
      (Finset.sum_filter_add_sum_filter_not I (fun i => R i ≤ L) d).symm
    _ ≤ (∑ i ∈ I₁, (R i / L)^(1/2 : ℝ)) + (∑ i ∈ I₂, (L / R i)^(1/2 : ℝ)) := by
      apply add_le_add
      · exact Finset.sum_le_sum fun i hi => (min_le_right _ _).trans
          (hSqrt (div_pos (hR i) hL) ((div_le_one hL).mpr (hI₁ i hi)))
      · exact Finset.sum_le_sum fun i hi => (min_le_left _ _).trans
          (hSqrt (div_pos hL (hR i)) ((div_le_one (hR i)).mpr (hI₂ i hi)))
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (middle_dyadic_below w hL I₁ hI₁) (newton_cubic_dyadic_sum w hL I₂ hI₂)

private theorem broad_soft_dyadic_price {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ,
      (∑ i ∈ I, wickVertexDyadicStageLength (w.J i)^p *
        min (L / idealColourCutRadius w i) (idealColourCutRadius w i / L)) ≤
        η * (1 + (W.stage (L^5) : ℝ))^(1/8 : ℝ) := by
  let M := (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹
  have hM : 0 < M := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)))
  let A := (η / 2) / (2 * M)
  have hA : 0 < A := div_pos (half_pos hη) (by positivity)
  let δ := A^3 * (η / 2)
  have hδ : 0 < δ := mul_pos (pow_pos hA _) (half_pos hη)
  filter_upwards [eventually_ge_atTop (1 : ℝ), middle_dyadic_price hw (4*p) hδ]
    with L hL hWeighted I
  let H : ℝ := 1 + (W.stage (L^5) : ℝ)
  let G := H^(1/8 : ℝ)
  let u (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  let d (i : ℕ) := min (L / idealColourCutRadius w i) (idealColourCutRadius w i / L)
  have hL₀ := zero_lt_one.trans_le hL
  have hH : 0 < H := by dsimp only [H]; positivity
  have hG : 0 < G := Real.rpow_pos_of_pos hH _
  have hG₄ : G^4 = Real.sqrt H := by
    dsimp only [G]
    rw [← Real.rpow_mul_natCast hH.le, Real.sqrt_eq_rpow]
    norm_num
  have hAG := mul_pos hA hG
  have hEach (i : ℕ) : u i ^ p ≤ A*G + u i^(4*p)/(A*G)^3 := by
    have hu : 0 ≤ u i := zero_le_one.trans (idealColourCut_stage w i).1
    by_cases hi : u i^p ≤ A*G
    · exact hi.trans (le_add_of_nonneg_right
        (div_nonneg (pow_nonneg hu _) (pow_nonneg hAG.le _)))
    · have hQuartic : u i^p ≤ u i^(4*p)/(A*G)^3 := by
        apply (le_div_iff₀ (pow_pos hAG 3)).2
        calc
          _ ≤ u i^p * (u i^p)^3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAG.le (le_of_not_ge hi) 3) (pow_nonneg hu _)
          _ = (u i^p)^4 := by ring
          _ = _ := by rw [← pow_mul, Nat.mul_comm p 4]
      exact hQuartic.trans (le_add_of_nonneg_left hAG.le)
  have hD (i : ℕ) : 0 ≤ d i := by
    have hR := zero_le_one.trans (idealColourCut_radius_one w i)
    exact le_min (div_nonneg hL₀.le hR) (div_nonneg hR hL₀.le)
  have hLow : (A*G)*(2*M) = (η/2)*G := calc
    _ = (A*(2*M))*G := by ring
    _ = _ := by rw [show A*(2*M) = η/2 from div_mul_cancel₀ _ (by positivity)]
  have hHigh : δ * Real.sqrt H / (A*G)^3 = (η/2)*G := by
    rw [← hG₄, mul_pow]
    dsimp only [δ]
    field_simp [hA.ne', hG.ne']
  change (∑ i ∈ I, u i^p*d i) ≤ η*G
  calc
    _ ≤ ∑ i ∈ I, (A*G + u i^(4*p)/(A*G)^3)*d i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hEach i) (hD i)
    _ = (A*G)*(∑ i ∈ I, d i) + (∑ i ∈ I, u i^(4*p)*d i)/(A*G)^3 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (A*G)*(2*M) + δ * Real.sqrt H / (A*G)^3 :=
      add_le_add (mul_le_mul_of_nonneg_left (broad_soft_dyadic_mass w hL₀ I) hAG.le)
        (div_le_div_of_nonneg_right (hWeighted I) (pow_nonneg hAG.le _))
    _ = _ := by rw [hLow, hHigh]; ring

/-- The unprofiled polar velocity loses only a one-eighth power of the stage. -/
theorem broad_soft_speed_polar (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) (hL : 1 ≤ L)
      {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight m) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg)) ≤
        (L * (1+(W.stage (L^5) : ℝ))^(1/8 : ℝ)) *
          normAmp (weightAmp (labelWeight m) f) * normAmp (weightAmp (labelWeight 2) g) := by
  obtain ⟨K, hK, hShell⟩ := middle_polar C w m
  let η := (1 + K)⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  have hSmall : K * η ≤ 1 := by
    dsimp only [η]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  filter_upwards [broad_soft_dyadic_price hw (125+m) hη] with L hPrice
  intro I hL f g hf hg hfW hgW
  let v (i : ℕ) := weightAmp (labelWeight m) (middlePolar C w i hL hf hg)
  let a (i : ℕ) := wickVertexDyadicStageLength (w.J i)^(125+m) *
    min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L)
  let F := normAmp (weightAmp (labelWeight m) f)
  let G := normAmp (weightAmp (labelWeight 2) g)
  let S := (1 + (W.stage (L^5) : ℝ))^(1/8 : ℝ)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hEach (i : ℕ) : Amplitude (v i) ∧ normAmp (v i) ≤ K*L*F*G*a i := by
    obtain ⟨hi, hvi⟩ := hShell hL i hf hg hfW hgW
    exact ⟨hi, hvi.trans_eq (by dsimp only [a,F,G]; ac_rfl)⟩
  have hSum : weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg) = ∑ i ∈ I, v i := by
    funext k
    simp only [v, middlePolarSpeed, weightAmp, Finset.sum_apply, Finset.smul_sum]
  rw [hSum]
  calc
    _ ≤ ∑ i ∈ I, normAmp (v i) := normAmp_finset_le I v (fun i _ => (hEach i).1)
    _ ≤ ∑ i ∈ I, K*L*F*G*a i := Finset.sum_le_sum (fun i _ => (hEach i).2)
    _ = K*L*F*G*(∑ i ∈ I, a i) := (Finset.mul_sum ..).symm
    _ ≤ K*L*F*G*(η*S) := mul_le_mul_of_nonneg_left (hPrice I) (by positivity)
    _ = L * (K*η) * S * F * G := by ring
    _ ≤ L * 1 * S * F * G := by gcongr
    _ = _ := by rw [mul_one]

end QG.Scalar.Dynamics.Radiation

import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightedPairing
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCount

/-! Lifting an active pair Schur bound with the normalized spectator spin sum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private measurable_mixedFibreDensity from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing
open private half_pow_mul_half_pow from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCount
open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private quarticJacobian_cancel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWickLimit
open private shellAt_rest_dilation from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

/-- An absolute Schur price on the actual two-body occupation measures
lifts to the full quartic spectator measure with the Wick multiplicity
and the original occupation norms. The shared spin sum is taken before
Schur, so there is no count-dependent spin price. -/
theorem fixedTotalLifted_quartic_bound_of_schur
    (M : BlockLaw) {E C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ (i j : Spins 2), Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j))
    (hrows : ∀ (i j : Spins 2) (Q : Four), Q.1 ≤ E →
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C))
    {P : Four} (hP : P ∈ futureCone) (hPE : P.1 ≤ E) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) :
    let d := Fintype.card (Fin 2 ↪ Fin (2+n))
    ‖fixedTotalLifted M P 0 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
      (Fintype.card (Spins 2) : ℝ)^2 * ((d : ℝ)/2) * C * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  intro d
  let U := fixedTotalOccupationSumWave u
  let V := fixedTotalOccupationSumWave v
  let μ := fixedTotalSpectatorMeasure 0 0 n P
  have hF (w : FixedTotalOccupationSum P hP) :
      (∫⁻ p, ENNReal.ofReal C * mixedFibreDensity (fixedTotalOccupationSumWave w (0+n)) p
        ∂occupationFibreMeasure (0+n) P) = ENNReal.ofReal C * ENNReal.ofReal ‖w (0+n)‖ ^ 2 := by
    change (∫⁻ p, ENNReal.ofReal C * mixedFibreDensity (fixedTotalOccupationWave (w (0+n))) p
        ∂occupationFibreMeasure (0+n) P) = _
    rw [lintegral_const_mul _
      (measurable_mixedFibreDensity (measurable_fixedTotalOccupationWave (w (0+n))))]
    let f : fixedTotalOccupation (0+n) P hP := w (0+n)
    exact congrArg (ENNReal.ofReal C * ·)
      ((fixedTotalOccupationWave_norm f).trans (ENNReal.ofReal_pow (norm_nonneg f) 2))
  have hp (b : ℝ) (hb : 0 ≤ b) :
      (ENNReal.ofReal C * ENNReal.ofReal b ^ 2) ^ (1/2 : ℝ) =
      (ENNReal.ofReal C) ^ (1/2 : ℝ) * ENNReal.ofReal b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hI (i j : Spins 2) :
      ‖∫ z, fixedTotalEntry M 0 0 n U V i j z ∂μ‖ ≤ C * ‖u (0+n)‖ * ‖v (0+n)‖ := by
    let K := fun z : Shell 2 × Shell 2 => ‖M 2 2 z.1 z.2 i j‖ₑ
    have hk : Measurable K := (hM i j).enorm
    have h := fixedTotalOccupationEntry_weighted_bound M 0 0 n hPE U V i j hk hk
      (Eventually.of_forall fun z => (half_pow_mul_half_pow (K
        (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2))).ge)
      measurable_const measurable_const (fun Q hQ => (hrows i j Q hQ).1)
      (fun Q hQ => (hrows i j Q hQ).2)
      (measurable_fixedTotalOccupationWave (u (0+n))) (measurable_fixedTotalOccupationWave (v (0+n)))
    change (∫⁻ z, ‖fixedTotalEntry M 0 0 n U V i j z‖ₑ ∂μ) ≤ _ at h
    rw [hF u, hF v, hp _ (norm_nonneg _), hp _ (norm_nonneg _)] at h
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC]
    refine (enorm_integral_le_lintegral_enorm _).trans (h.trans_eq ?_)
    calc
      _ = (ENNReal.ofReal C ^ (1/2 : ℝ) * ENNReal.ofReal C ^ (1/2 : ℝ)) *
          ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖ := by ac_rfl
      _ = _ := by rw [half_pow_mul_half_pow]
  let D := C * ‖u (0+n)‖ * ‖v (0+n)‖
  rw [fixedTotalLifted]
  simp only [Nat.zero_add, pair_wick_factor n, norm_mul, Complex.norm_real]
  change ‖(d : ℝ)/2‖ * ‖∑ i : Spins 2, ∑ j : Spins 2, ∫ z, fixedTotalEntry M 0 0 n U V i j z ∂μ‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (d : ℝ)/2)]
  have hSum : ‖∑ i : Spins 2, ∑ j : Spins 2, ∫ z, fixedTotalEntry M 0 0 n U V i j z ∂μ‖ ≤
      ∑ _i : Spins 2, ∑ _j : Spins 2, D :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hI i j))
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [D]
  ring

/-- Transport to rest changes the quartic only by a common dilation of its
two active shells. The spectator measure, Wick multiplicity and spin maps
are identical on the two sides after the occupation unitary. -/
theorem fixedTotalLifted_quartic_rest_dilate (M L : BlockLaw) {m : ℝ} (hm : 0 < m)
    (hP : ((m,0) : Four) ∈ futureCone)
    (hM : ∀ (i j : Spins 2), Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j))
    (hL : ∀ (i j : Spins 2), Measurable (fun z : Shell 2 × Shell 2 => L 2 2 z.1 z.2 i j))
    (hML : ∀ (p q : Shell 2) (i j : Spins 2), L 2 2 p q i j = M 2 2 (m • p) (m • q) i j)
    (n : ℕ) (u v : RestSum) :
    fixedTotalLifted M (m,0) 0 0 n (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (m,0) hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (m,0) hP v)) =
    fixedTotalLifted L (1,0) 0 0 n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future v)) := by
  rw [fixedTotalLifted_eq_restEntry M _ hP _ _ _ u v hM,
    fixedTotalLifted_eq_restEntry L _ unitOccupationTotal_future _ _ _ u v hL]
  let ρ : ℂ := ((m^n)⁻¹ : ℝ)
  let J : ℂ := (m^(2*n) : ℝ)
  let D₀ : ℝ := Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial))
  let D : ℂ := (D₀ : ℂ)
  let Iₘ (i j : Spins 2) := fixedTotalRestEntry M (m,0) hP 0 0 n u v i j
  let I₁ (i j : Spins 2) := fixedTotalRestEntry L (1,0) unitOccupationTotal_future 0 0 n u v i j
  let μ := fixedTotalSpectatorMeasure 0 0 n (1,0)
  simp only [Nat.zero_add, invariantMass_rest m hm.le, invariantMass_rest 1 zero_le_one,
    one_pow, Complex.ofReal_one, one_mul]
  change J*D*(∑ i, ∑ j, ∫ z, Iₘ i j z ∂μ) = D*(∑ i, ∑ j, ∫ z, I₁ i j z ∂μ)
  have hJac : J*ρ*ρ = 1 := by
    simpa only [J,ρ,invariantMass_rest m hm.le] using quarticJacobian_cancel hP n
  have hL₀ : (⇑(pairBoost (m,0) hP).L : Four → Four) =
      ⇑(pairBoost (1,0) unitOccupationTotal_future).L := by
    funext q
    calc
      _ = boostTo (m,0) q := pairBoost_apply (m,0) hP q
      _ = boostTo (1,0) q := by rw [boostTo_at_rest hm, boostTo_at_rest zero_lt_one]
      _ = _ := (pairBoost_apply (1,0) unitOccupationTotal_future q).symm
  have hWave (w : RestSum) (p : Shell (2+(0+n))) (i : Spins (2+(0+n))) :
      fixedTotalRestWave (m,0) hP w (0+n) p i =
        ρ * fixedTotalRestWave (1,0) unitOccupationTotal_future w (0+n) p i := by
    unfold fixedTotalRestWave
    simp only [Pi.smul_apply, smul_eq_mul, invariantMass_rest m hm.le,
      invariantMass_rest 1 zero_le_one, Nat.zero_add, one_pow, inv_one, Complex.ofReal_one, one_mul,
      hL₀, ρ]
  have hActive (p : Shell (2+(0+n))) :
      spectatorActiveShell 0 n (fixedTotalShellEquiv (0+n) (m,0) hP p) =
        m • spectatorActiveShell 0 n (fixedTotalShellEquiv (0+n) (1,0) unitOccupationTotal_future p) := by
    rw [fixedTotalShellEquiv_apply, fixedTotalShellEquiv_apply,
      spectatorActiveShell_shellAt, spectatorActiveShell_shellAt,
      shellAt_rest_dilation _ hm, shellAt_rest_dilation _ zero_lt_one, one_smul]
  have hρ : conj ρ = ρ := Complex.conj_ofReal _
  have cancelJacobian (a b d : ℂ) : J * ((conj ρ * a) * b * (ρ * d)) = a * b * d := by
    rw [hρ]
    calc
      _ = (J*ρ*ρ) * (a*b*d) := by ring
      _ = _ := by rw [hJac, one_mul]
  have hEq (i j : Spins 2) (z : SpectatorShells 0 0 n) : J*Iₘ i j z = I₁ i j z := by
    simp only [Iₘ, I₁, fixedTotalRestEntry, hWave, hActive, ← hML, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact cancelJacobian _ _ _
  calc
    _ = D * ∑ i, ∑ j, ∫ z, J*Iₘ i j z ∂μ := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      ring
    _ = _ := by simp only [hEq]

end QG.Scalar.Scattering

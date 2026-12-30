import QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet

/-! Absolute integrability and joint measurability of the physical
adjusted quartic log jets on the original spectator chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private extendedCorrectionProfile measurable_extendedCorrectionProfile
  measurable_trialPairCorrection_of_measurable correctionAngularLogJet_bound adjustedAngularRows_of_bound
  from QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private measurable_mixedFibreDensity from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing
open private half_pow_mul_half_pow from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCount

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)

theorem measurable_measuredAdjustedQuarticLogJet_joint (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) (i j : Spins 2) :
    Measurable (fun z : ℝ × (Shell 2 × Shell 2) =>
      measuredAdjustedQuarticLogJet A c β k X z.1 i j z.2.1 z.2.2) := by
  let Z := ℝ × (Shell 2 × Shell 2)
  let m (z : Z) := Real.exp (logMassOfLogCollision c z.1)
  have hm : Measurable m := Real.continuous_exp.measurable.comp
    ((measurable_fst.div_const 2).sub_const (Real.log (c.G/c.hbar)/2))
  have hp : Measurable (fun z : Z => m z • z.2.1) := hm.smul (measurable_fst.comp measurable_snd)
  have hq : Measurable (fun z : Z => m z • z.2.2) := hm.smul (measurable_snd.comp measurable_snd)
  let γ := extendedCorrectionProfile β k X
  have hγ := measurable_extendedCorrectionProfile β k hβ
  have hc : Measurable (fun z : Z => trialPairCorrection A c γ (m z • z.2.1) (m z • z.2.2) i j) := by
    change Measurable ((fun z : Shell 2 × Shell 2 => trialPairCorrection A c γ z.1 z.2 i j) ∘
      fun z : Z => (m z • z.2.1,m z • z.2.2))
    exact (measurable_trialPairCorrection_of_measurable A c γ hγ i j).comp (hp.prodMk hq)
  exact (measurable_measuredUnadjustedQuarticLogJet A c hCharge k i j).add hc

/-- One pair of external spin labels, with the original spectator spin sum. -/
def fixedTotalAdjustedQuarticJetEntry (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (k : ℕ) (X y : ℝ) (n : ℕ) (u v : Fibre) (i j : Spins 2) :
    SpectatorShells 0 0 n → ℂ :=
  fixedTotalEntry (pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β k X y i j p q))
    0 0 n (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j

theorem measurable_fixedTotalAdjustedQuarticJetEntry (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X))
    (n : ℕ) (u v : Fibre) (i j : Spins 2) :
    Measurable (Function.uncurry (fun y => fixedTotalAdjustedQuarticJetEntry A c β k X y n u v i j)) := by
  let Z := ℝ × SpectatorShells 0 0 n
  have hp : Measurable (fun z : Z => spectatorActiveShell 0 n z.2.1) :=
    (measurable_spectatorActiveShell 0 n).comp (measurable_fst.comp measurable_snd)
  have hq : Measurable (fun z : Z => spectatorActiveShell 0 n z.2.2) :=
    (measurable_spectatorActiveShell 0 n).comp (measurable_snd.comp measurable_snd)
  have hK : Measurable (fun z : Z => measuredAdjustedQuarticLogJet A c β k X z.1 i j
      (spectatorActiveShell 0 n z.2.1) (spectatorActiveShell 0 n z.2.2)) := by
    change Measurable ((fun z : ℝ × (Shell 2 × Shell 2) =>
      measuredAdjustedQuarticLogJet A c β k X z.1 i j z.2.1 z.2.2) ∘
      (fun z : Z => (z.1,(spectatorActiveShell 0 n z.2.1,spectatorActiveShell 0 n z.2.2))))
    exact (measurable_measuredAdjustedQuarticLogJet_joint A c hCharge β k hβ i j).comp
      (measurable_fst.prodMk (hp.prodMk hq))
  simp only [Function.uncurry_def, fixedTotalAdjustedQuarticJetEntry, fixedTotalEntry]
  apply Finset.measurable_sum _ fun l _ => ?_
  have hu := (measurable_fixedTotalOccupationWave (u (0+n)) (appendSpins 0 n i l)).comp
    (measurable_fst.comp measurable_snd : Measurable (fun z : Z => z.2.1))
  have hv := (measurable_fixedTotalOccupationWave (v (0+n)) (appendSpins 0 n j l)).comp
    (measurable_snd.comp measurable_snd : Measurable (fun z : Z => z.2.2))
  exact ((Complex.continuous_conj.measurable.comp hv).mul hK).mul hu

private theorem fixedTotalQuartic_entry_lintegral_bound_of_schur
    (M : BlockLaw) {D : ℝ} (hD : 0 ≤ D) (n : ℕ) (u v : Fibre) (i j : Spins 2)
    (hm : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j))
    (hRows : ∀ Q : Four, Q.1 ≤ 1 →
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal D) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M 2 2 p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal D)) :
    (∫⁻ z, ‖fixedTotalEntry M 0 0 n (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave v) i j z‖ₑ ∂μ n) ≤ ENNReal.ofReal (D * ‖u (0+n)‖ * ‖v (0+n)‖) := by
  let K := fun z : Shell 2 × Shell 2 => ‖M 2 2 z.1 z.2 i j‖ₑ
  have hF (w : Fibre) :
      (∫⁻ p, ENNReal.ofReal D * mixedFibreDensity (fixedTotalOccupationSumWave w (0+n)) p
        ∂occupationFibreMeasure (0+n) (1,0)) = ENNReal.ofReal D * ENNReal.ofReal ‖w (0+n)‖ ^ 2 := by
    change (∫⁻ p, ENNReal.ofReal D * mixedFibreDensity (fixedTotalOccupationWave (w (0+n))) p
        ∂occupationFibreMeasure (0+n) (1,0)) = _
    rw [lintegral_const_mul _
      (measurable_mixedFibreDensity (measurable_fixedTotalOccupationWave (w (0+n))))]
    let f : fixedTotalOccupation (0+n) (1,0) unitOccupationTotal_future := w (0+n)
    exact congrArg (ENNReal.ofReal D * ·)
      ((fixedTotalOccupationWave_norm f).trans (ENNReal.ofReal_pow (norm_nonneg f) 2))
  have hRpow (e : ℝ) (he : 0 ≤ e) :
      (ENNReal.ofReal D * ENNReal.ofReal e ^ 2) ^ (1/2 : ℝ) =
        (ENNReal.ofReal D) ^ (1/2 : ℝ) * ENNReal.ofReal e := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h := fixedTotalOccupationEntry_weighted_bound M 0 0 n (P := (1,0)) (E := 1) le_rfl
    (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j hm.enorm hm.enorm
    (Eventually.of_forall fun z => (half_pow_mul_half_pow (K
      (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2))).ge)
    measurable_const measurable_const (fun Q hQ => (hRows Q hQ).1)
    (fun Q hQ => (hRows Q hQ).2)
    (measurable_fixedTotalOccupationWave (u (0+n))) (measurable_fixedTotalOccupationWave (v (0+n)))
  dsimp only at h
  rw [hF u, hF v, hRpow _ (norm_nonneg _), hRpow _ (norm_nonneg _)] at h
  refine h.trans_eq ?_
  calc
    _ = ((ENNReal.ofReal D) ^ (1/2 : ℝ) * (ENNReal.ofReal D) ^ (1/2 : ℝ)) *
        ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖ := by ac_rfl
    _ = _ := by
      rw [half_pow_mul_half_pow, ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _)),
        ENNReal.ofReal_mul hD]

theorem exists_fixedTotalAdjustedQuarticJetEntry_integrable (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k, ∀ x < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) x‖ ≤ B) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ x : ℝ, Real.exp x ≤ a → x < X →
      ∀ n (u v : Fibre) (i j : Spins 2),
      let F := fixedTotalAdjustedQuarticJetEntry A c β k X x n u v i j
      Integrable F (μ n) ∧ (∫ z, ‖F z‖ ∂μ n) ≤
        C * (Real.exp x * (1+|x|)^(k+7)) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨a, ha, C, hC, hRows⟩ := unadjustedQuarticLogJet_uniform_angular_rows A c hCharge k
  obtain ⟨J, hJ, hg⟩ := correctionAngularLogJet_bound A c β k hβ hB₀ hB
  let b := min a (min 1 (A.edge/2) / 2)
  have hEdge : 0 < min 1 (A.edge/2) := lt_min one_pos (half_pos A.small.2.1)
  let C' := C + J*phaseTwo.real univ
  have hC' : 0 ≤ C' := add_nonneg hC (mul_nonneg hJ ENNReal.toReal_nonneg)
  refine ⟨b, ⟨lt_min ha.1 (half_pos hEdge), (min_le_left _ _).trans ha.2⟩, C', hC',?_⟩
  intro x hx hxX n u v i j F
  have hxE : Real.exp x < min 1 (A.edge/2) :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith)
  let M := pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β k X x i j p q)
  let D := C' * (Real.exp x * (1+|x|)^(k+7))
  have hD : 0 ≤ D := mul_nonneg hC' (mul_nonneg (Real.exp_nonneg _) (by positivity))
  have hm : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) := by
    simpa only [M, pairOnlyBlock_two_two] using
      measurable_measuredAdjustedQuarticLogJet A c hCharge β k hβ x i j
  have hEn := fixedTotalQuartic_entry_lintegral_bound_of_schur M hD n u v i j hm (fun Q hE =>
    angular_rows_to_occupation_rows (Q := Q) hm.enorm (ENNReal.ofReal D) (fun hQ p => by
      have he := adjustedAngularRows_of_bound A c hCharge β k (X := X) hxE hC hJ Q hQ hE i j p
        (hRows Q hQ hE x (hx.trans (min_le_left _ _)) i j p)
        (fun s t => hg x hxX Q hQ hE s t i j)
      simpa only [M, pairOnlyBlock_two_two, D, C'] using he))
  change (∫⁻ z, ‖F z‖ₑ ∂μ n) ≤ ENNReal.ofReal (D * ‖u (0+n)‖ * ‖v (0+n)‖) at hEn
  have hMf : Measurable F :=
    (measurable_fixedTotalAdjustedQuarticJetEntry A c hCharge β k hβ n u v i j).of_uncurry_left
  have hInt : Integrable F (μ n) :=
    ⟨hMf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr (hEn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  rw [integral_norm_eq_lintegral_enorm hMf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEn).trans_eq (ENNReal.toReal_ofReal (by positivity))

end QG.Scalar.Scattering

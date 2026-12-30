import QG.Scalar.Scattering.Collision.Mixed.MixedSubmass
import QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre
import QG.Scalar.Scattering.Collision.Mixed.MixedTrialPrescription
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell

/-! The invariant profile cost retains its submass until the ordered
spectator removal sum has been taken on the conserved full fibre. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_activePair_total from QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorFibre

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

def firstPairEmbedding (n : ℕ) : Fin 2 ↪ Fin (2+n) :=
  ⟨Fin.castAdd n, Fin.castAdd_injective 2 n⟩

def profileCost (c : Constants) (β γ : ℝ → ℝ) {m : ℕ}
    (a : Fin 2 ↪ Fin m) (p : Shell m) : ℝ :=
  pairSubmass c p a * |β (pairSubmass c p a) - γ (pairSubmass c p a)|

private theorem pairSubmass_activePair (c : Constants) {n : ℕ} (q : Shell (2+n)) :
    pairSubmass c q (firstPairEmbedding n) =
      c.G * invariantMass (total (activePair q)) ^ 2 / c.hbar := by
  simp [pairSubmass, firstPairEmbedding, activePair, total, Fin.sum_univ_two]

private theorem profileCost_nonneg (c : Constants) (β γ : ℝ → ℝ) {m : ℕ}
    (a : Fin 2 ↪ Fin m) (q : Shell m) : 0 ≤ profileCost c β γ a q :=
  mul_nonneg (pairSubmass_nonneg c q a) (abs_nonneg _)

private theorem measurable_profileCost (c : Constants) {β γ : ℝ → ℝ}
    (hβ : Measurable β) (hγ : Measurable γ) {m : ℕ} (a : Fin 2 ↪ Fin m) :
    Measurable (profileCost c β γ a) := by
  have hs : Measurable (fun q : Shell m => pairSubmass c q a) := by
    unfold pairSubmass invariantMass minkowski nullVec
    fun_prop
  exact hs.mul (((hβ.comp hs).sub (hγ.comp hs)).abs)

private theorem profileCost_firstPair_replace (c : Constants) (β γ : ℝ → ℝ)
    {n : ℕ} (q : Shell (2+n)) (b : Angle) (h : total (activePair q) ∈ futureCone) :
    profileCost c β γ (firstPairEmbedding n) (replacePair q b) =
      profileCost c β γ (firstPairEmbedding n) q := by
  simp only [profileCost, pairSubmass_activePair, total_activePair_replacePair _ _ h]

theorem measurable_trialPairCorrection_spectator (A : CollisionData) (c : Constants)
    {β : ℝ → ℝ} (hβ : Measurable β) (n : ℕ) (i j : Spins 2) :
    Measurable (fun z : Shell (2+n) × Shell (2+n) =>
      trialPairCorrection A c β (activePair z.1) (activePair z.2) i j) := by
  let M (z : Shell (2+n) × Shell (2+n)) :=
    trialPairCorrection A c β (activePair z.1) (activePair z.2) i j
  change Measurable M
  unfold M trialPairCorrection
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [ite_eq_left h]
    have htree' := (measurable_treeEntry c i j).comp
      (((measurable_activePair n).comp measurable_fst).prodMk
       ((measurable_activePair n).comp measurable_snd))
    have hx : Measurable (fun z : Shell (2+n) × Shell (2+n) =>
        c.G * invariantMass (total (activePair z.1)) ^ 2 / c.hbar) := by
      have h : Measurable (fun z : Shell (2+n) × Shell (2+n) => total (activePair z.1)) :=
        (measurable_activePair_total n).comp measurable_fst
      have h' : Measurable invariantMass := by unfold invariantMass minkowski; fun_prop
      exact ((h'.comp h).pow_const 2 |>.const_mul c.G).div_const c.hbar
    have hb := (measurable_pairCos i j).comp
      (((measurable_activePair n).comp measurable_fst).prodMk
       ((measurable_activePair n).comp measurable_snd))
    exact (htree'.div_const 2).mul (Complex.continuous_ofReal.measurable.comp
      ((hβ.comp hx).mul ((A.adjustment.1 0).1.continuous.measurable.comp hb)))
  · simp [h]

/-- Both marginals of the absolute trial pair kernel retain the actual
submass multiplier, for every occupation and every full conserved total. -/
theorem trialPairCorrection_spectator_weighted_marginals (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ →
      ∀ (n : ℕ) (P : Four) (i j : Spins 2) {F : Shell (2+n) → ℝ≥0∞}, Measurable F →
        let μ := pairSpectatorFibreMeasure n P
        let ν := occupationFibreMeasure n P
        let M (z : Shell (2+n) × Shell (2+n)) :=
          trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j
        let B := ENNReal.ofReal K * phaseTwo univ *
          (∫⁻ q, ENNReal.ofReal (profileCost c β γ (firstPairEmbedding n) q) * F q ∂ν)
        (∫⁻ z, ‖M z‖ₑ * F z.1 ∂μ) ≤ B ∧ (∫⁻ z, ‖M z‖ₑ * F z.2 ∂μ) ≤ B := by
  obtain ⟨K, hK, htree⟩ := trialPairCorrection_pointwise A c
  refine ⟨K, hK, ?_⟩
  intro β γ hβ hγ n P i j F hF μ ν M B
  let W (q : Shell (2+n)) := ENNReal.ofReal (profileCost c β γ (firstPairEmbedding n) q)
  have hW : Measurable W := (measurable_profileCost c hβ hγ _).ennreal_ofReal
  have hpoint :
      ∀ᵐ z ∂μ, ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.1 ∧ ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.2 := by
    have hmz : Measurable (fun z : Shell (2+n) × Angle => (z.1, replacePair z.1 z.2)) :=
      measurable_fst.prodMk (measurable_replacePair n)
    have hq : ∀ᵐ z : Shell (2+n) × Angle ∂ν.prod phaseTwo, total (activePair z.1) ∈ futureCone :=
      Measure.quasiMeasurePreserving_fst.ae (ae_occupationFibre_activePair_future n P)
    have hset : MeasurableSet {z | ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.1 ∧
        ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.2} := by
      have hM : Measurable M :=
        measurable_trialPairCorrection_spectator A c (hβ.sub hγ) n i j
      exact (measurableSet_le hM.enorm (measurable_const.mul (hW.comp measurable_fst))).inter
        (measurableSet_le hM.enorm (measurable_const.mul (hW.comp measurable_snd)))
    change ∀ᵐ z ∂Measure.map (fun z : Shell (2+n) × Angle => (z.1, replacePair z.1 z.2))
      (ν.prod phaseTwo), z ∈ {z | ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.1 ∧
        ‖M z‖ₑ ≤ ENNReal.ofReal K * W z.2}
    refine (ae_map_iff hmz.aemeasurable hset).2 ?_
    filter_upwards [hq] with z hz
    obtain ⟨a, ha⟩ := pair_has_restAngle (activePair z.1) hz
    have hB := htree (β-γ) (total (activePair z.1)) hz a z.2 i j
    have hleft : ‖M (z.1, replacePair z.1 z.2)‖ₑ ≤ ENNReal.ofReal K * W z.1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      change ‖trialPairCorrection A c (β-γ) (activePair z.1) (activePair (replacePair z.1 z.2)) i j‖ ≤ _
      rw [activePair_replacePair]
      have hentry := congrArg (fun p => ‖trialPairCorrection A c (β-γ) p
        (boostedRestPair (total (activePair z.1)) z.2) i j‖) ha
      exact hentry.le.trans (by simpa only [W, profileCost, pairSubmass_activePair, Pi.sub_apply] using hB)
    exact ⟨hleft, by simpa only [W, profileCost_firstPair_replace c β γ z.1 z.2 hz] using hleft⟩
  have hWL : (∫⁻ z, ENNReal.ofReal K * W z.1 * F z.1 ∂μ) = B := by
    have he : (∫⁻ z, W z.1 * F z.1 ∂μ) =
        phaseTwo univ * ∫⁻ q, W q * F q ∂ν :=
      lintegral_pairSpectatorFibre_left n P (hW.mul hF)
    simp only [mul_assoc]
    rw [lintegral_const_mul'' _ (show Measurable (fun z : Shell (2+n) × Shell (2+n) => W z.1 * F z.1) from (hW.comp measurable_fst).mul (hF.comp measurable_fst)).aemeasurable,
      he]
    simp only [B, W, mul_assoc]
  have hWR : (∫⁻ z, ENNReal.ofReal K * W z.2 * F z.2 ∂μ) = B := by
    have he : (∫⁻ z, W z.2 * F z.2 ∂μ) =
        phaseTwo univ * ∫⁻ q, W q * F q ∂ν :=
      lintegral_pairSpectatorFibre_right n P (hW.mul hF)
    simp only [mul_assoc]
    rw [lintegral_const_mul'' _ (show Measurable (fun z : Shell (2+n) × Shell (2+n) => W z.2 * F z.2) from (hW.comp measurable_snd).mul (hF.comp measurable_snd)).aemeasurable,
      he]
    simp only [B, W, mul_assoc]
  exact ⟨(lintegral_mono_ae (hpoint.mono fun z hz => mul_le_mul_of_nonneg_right hz.1 (by positivity))).trans_eq hWL,
    (lintegral_mono_ae (hpoint.mono fun z hz => mul_le_mul_of_nonneg_right hz.2 (by positivity))).trans_eq hWR⟩

end QG.Scalar.Scattering

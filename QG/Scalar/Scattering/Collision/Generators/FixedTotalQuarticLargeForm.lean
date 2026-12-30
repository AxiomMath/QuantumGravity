import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeCut
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticSchurMoment
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalDominatedSchur

/-! The large active scale part gives a uniform quartic form error on a
fixed incoming spin component. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability

local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)
local notation "SectorHilbert" n => fixedTotalOccupation (0+n) (1,0) unitOccupationTotal_future

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- One coefficient in the expansion of both spin transports of the quartic
integrand. The inverse square roots of both sector measures cancel the
quartic spectator Jacobian. -/
def fixedTotalQuarticCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (P : Four) (z : SpectatorShells 0 0 n) : ℂ :=
  conj (fixedTotalSpinCoeff P z.2 r (appendSpins 0 n j k)) *
    trialPrescribedBlock A c β 2 2
      (shellAt (spectatorActiveShell 0 n z.1) (invariantMass P) P)
      (shellAt (spectatorActiveShell 0 n z.2) (invariantMass P) P) i j *
    fixedTotalSpinCoeff P z.1 l (appendSpins 0 n i k)

def fixedTotalQuarticLargeCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (δ : ℝ)
    (P : Four) (z : SpectatorShells 0 0 n) : ℂ :=
  if δ < quarticActiveScale c (spectatorActiveShell 0 n z.1) then
    fixedTotalQuarticCoeff A c β n i j k l r P z else 0

theorem measurable_fixedTotalQuarticCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) (n : ℕ) (i j : Spins 2) (k : Spins n)
    (l r : Spins (2+(0+n))) {P : Four} (hP : P ∈ futureCone) :
    Measurable (fixedTotalQuarticCoeff A c β n i j k l r P) := by
  have he := (measurePreserving_quartic_shellAt (1,0) hP).measurable
  have hi := (he.comp (measurable_spectatorActiveShell 0 n)).comp (measurable_fst :
    Measurable (Prod.fst : SpectatorShells 0 0 n → _))
  have hj := (he.comp (measurable_spectatorActiveShell 0 n)).comp (measurable_snd :
    Measurable (Prod.snd : SpectatorShells 0 0 n → _))
  exact ((Complex.continuous_conj.measurable.comp
    ((measurable_fixedTotalSpinCoeff hP r _).comp measurable_snd)).mul
    ((measurable_trialPairBlock A c β hβ i j).comp (hi.prodMk hj))).mul
    ((measurable_fixedTotalSpinCoeff hP l _).comp measurable_fst)

theorem measurable_fixedTotalQuarticLargeCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (δ : ℝ)
    {P : Four} (hP : P ∈ futureCone) :
    Measurable (fixedTotalQuarticLargeCoeff A c β n i j k l r δ P) :=
  Measurable.ite (measurableSet_lt measurable_const ((measurable_quarticActiveScale c).comp
    ((measurable_spectatorActiveShell 0 n).comp measurable_fst)))
    (measurable_fixedTotalQuarticCoeff A c β hβ n i j k l r hP) measurable_const

private theorem ae_nonzero_quartic (n : ℕ) :
    ∀ᵐ z ∂μ n, (∀ l, z.1 l ≠ 0) ∧ (∀ l, z.2 l ≠ 0) :=
  ((fixedTotalSpectatorMeasure_fst_quasi 0 0 n (1,0)).ae
    (ae_occupationFibreMeasure_legs_ne_zero (0+n) (1,0))).and
    ((fixedTotalSpectatorMeasure_snd_quasi 0 0 n (1,0)).ae
      (ae_occupationFibreMeasure_legs_ne_zero (0+n) (1,0)))

private theorem ae_fixedTotalQuarticLargeCoeff_continuous (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (n : ℕ) (i j : Spins 2) (k : Spins n)
    (l r : Spins (2+(0+n))) (δ : ℝ) :
    ∀ᵐ z ∂μ n, ∀ P ∈ futureCone,
      ContinuousAt (fun Q => fixedTotalQuarticLargeCoeff A c β n i j k l r δ Q z) P := by
  filter_upwards [ae_continuousAt_trialPair_spectator A c β hβ n, ae_nonzero_quartic n] with z hk hz
  intro P hP
  by_cases hδ : δ < quarticActiveScale c (spectatorActiveShell 0 n z.1)
  · simp only [fixedTotalQuarticLargeCoeff, ite_eq_left hδ, fixedTotalQuarticCoeff]
    exact ((Complex.continuous_conj.continuousAt.comp
      (continuousAt_fixedTotalSpinCoeff hP hz.2 r _)).mul (hk P hP i j)).mul
      (continuousAt_fixedTotalSpinCoeff hP hz.1 l _)
  · simp only [fixedTotalQuarticLargeCoeff, ite_eq_right hδ, continuousAt_const]

private theorem ae_fixedTotalQuarticLargeCoeff_uniform_bound (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) {B δ L U : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (hδ : 0 < δ) (hL : 0 < L)
    (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) :
    ∃ D ≥ (0 : ℝ), ∀ᵐ z ∂μ n, ∀ P ∈ futureCone, invariantMass P ^ 2 ∈ Icc L U →
      ‖fixedTotalQuarticLargeCoeff A c β n i j k l r δ P z‖ ≤ D := by
  obtain ⟨D, hD, hbound⟩ := ae_trialQuartic_largeCut_bound A c β (U := U) hB hδ hL n
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, ae_nonzero_quartic n] with z hz hlegs
  intro P hP hmass
  by_cases hcut : δ < quarticActiveScale c (spectatorActiveShell 0 n z.1)
  · have hcap := hz P hP hmass i j
    simp only [ite_eq_left hcut] at hcap
    have hin := norm_fixedTotalSpinCoeff_le_one hP hlegs.1 l (appendSpins 0 n i k)
    have hout := norm_fixedTotalSpinCoeff_le_one hP hlegs.2 r (appendSpins 0 n j k)
    simp only [fixedTotalQuarticLargeCoeff, ite_eq_left hcut, fixedTotalQuarticCoeff, norm_mul,
      RCLike.norm_conj]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hin).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hout).trans hcap)
  · simp only [fixedTotalQuarticLargeCoeff, ite_eq_right hcut, norm_zero, hD]

/-- After the fixed positive active cut, a fixed incident occupation
component gives convergence of the Wick pairing uniformly in the output
occupation component's Hilbert norm. -/
theorem exists_fixedTotalQuarticLargeCoeff_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B δ : ℝ}
    (hB : ∀ t > 0, |β t| ≤ B) (hδ : 0 < δ)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (n : ℕ) (i j : Spins 2) (k : Spins n)
    (l r : Spins (2+(0+n))) (u : SectorHilbert n) :
    ∃ err : I → ℝ, Tendsto err f (𝓝 0) ∧ ∀ᶠ a in f, 0 ≤ err a ∧ ∀ v : SectorHilbert n,
      ‖∫ z, conj (fixedTotalOccupationWave v z.2 r) *
        (fixedTotalQuarticLargeCoeff A c β n i j k l r δ (P a) z -
          fixedTotalQuarticLargeCoeff A c β n i j k l r δ Q z) *
        fixedTotalOccupationWave u z.1 l ∂μ n‖ ≤ err a * ‖v‖ := by
  let m := invariantMass Q ^ 2
  let L := m / 2
  let U := 2 * m
  have hm : 0 < m := pow_pos (invariantMass_pos_of_future Q hQ) _
  have hL : 0 < L := half_pos hm
  have hQm : m ∈ Ioo L U := ⟨by dsimp only [L]; linarith, by dsimp only [U]; linarith⟩
  have hmc : Continuous (fun P => invariantMass P ^ 2) := by
    unfold invariantMass minkowski
    fun_prop
  have he : ∀ᶠ a in f, invariantMass (P a) ^ 2 ∈ Icc L U :=
    ((hmc.tendsto Q).comp hPQ).eventually (isOpen_Ioo.mem_nhds hQm) |>.mono
      fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨D, hD, hbound⟩ := ae_fixedTotalQuarticLargeCoeff_uniform_bound A c β (U := U)
    hB hδ hL n i j k l r
  let κ := fixedTotalQuarticLargeCoeff A c β n i j k l r δ
  let M := ENNReal.ofReal (2*D) * phaseTwo univ
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hrow (R : Four) (_ : R.1 ≤ 1) :
      ∀ᵐ p ∂occupationFibreMeasure 0 R,
        (∫⁻ _ : Shell 2, ENNReal.ofReal (2*D) ∂occupationFibreMeasure 0 R) ≤ M := by
    apply Eventually.of_forall
    intro p
    rw [lintegral_const]
    exact mul_le_mul' le_rfl (occupationFibreMeasure_zero_univ_le R)
  have hfin := fixedTotalQuartic_schur_moment_fst n (K := fun _ => ENNReal.ofReal (2*D))
    measurable_const M hrow u l
  let C := Real.sqrt M.toReal
  refine exists_schurFormError_of_dominated (K := fun a z => κ (P a) z - κ Q z)
    (H := fun _ => ENNReal.ofReal (2*D)) (fun z => fixedTotalOccupationWave u z.1 l)
    (fun v z => fixedTotalOccupationWave v z.2 r) (fun v => ‖v‖) C
    ((measurable_fixedTotalOccupationWave u l).comp measurable_fst)
    (fun v => (measurable_fixedTotalOccupationWave v r).comp measurable_snd)
    (fun _ => norm_nonneg _) (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun a =>
      (measurable_fixedTotalQuarticLargeCoeff A c β hmβ n i j k l r δ (hP a)).sub
        (measurable_fixedTotalQuarticLargeCoeff A c β hmβ n i j k l r δ hQ)
  · refine he.mono fun a ha => hbound.mono fun z hz => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
      ((add_le_add (hz (P a) (hP a) ha) (hz Q hQ ⟨hQm.1.le,hQm.2.le⟩)).trans_eq (by ring)))
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) hfin
  · intro v
    have h := fixedTotalQuartic_schur_moment_snd n (K := fun _ => ENNReal.ofReal (2*D))
      measurable_const M hrow v r
    simpa only [C, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hM] using h
  · refine (ae_fixedTotalQuarticLargeCoeff_continuous A c β hcβ n i j k l r δ).mono fun z hz => ?_
    simpa only [κ, Function.comp_apply, sub_self] using ((hz Q hQ).tendsto.comp hPQ).sub_const
      (fixedTotalQuarticLargeCoeff A c β n i j k l r δ Q z)

end QG.Scalar.Scattering

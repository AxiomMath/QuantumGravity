import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticSmallForm

/-! Remove the auxiliary active mass cut after the large-part form limit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private ae_fixedTotalQuarticLargeCoeff_uniform_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeForm
open private quarticCoeff_schur_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticSmallForm

local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)
local notation "SectorHilbert" n => fixedTotalOccupation (0+n) (1,0) unitOccupationTotal_future

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem quarticCoeff_split (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (ε : ℝ) (P : Four)
    (z : SpectatorShells 0 0 n) :
    fixedTotalQuarticCoeff A c β n i j k l r P z =
      fixedTotalQuarticLargeCoeff A c β n i j k l r ε P z +
        fixedTotalQuarticSmallCoeff A c β n i j k l r ε P z := by
  by_cases hs : quarticActiveScale c (spectatorActiveShell 0 n z.1) ≤ ε
  · simp [fixedTotalQuarticLargeCoeff, fixedTotalQuarticSmallCoeff, hs, not_lt.mpr hs]
  · simp [fixedTotalQuarticLargeCoeff, fixedTotalQuarticSmallCoeff, hs, lt_of_not_ge hs]

private theorem integrable_quarticLargeCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) {B ε : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (hε : 0 < ε)
    (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (u v : SectorHilbert n)
    {P : Four} (hP : P ∈ futureCone) :
    Integrable (fun z : SpectatorShells 0 0 n => conj (fixedTotalOccupationWave v z.2 r) *
      fixedTotalQuarticLargeCoeff A c β n i j k l r ε P z * fixedTotalOccupationWave u z.1 l) (μ n) := by
  let m := invariantMass P ^ 2
  have hm : 0 < m := pow_pos (invariantMass_pos_of_future P hP) _
  obtain ⟨D, hD, hbound⟩ := ae_fixedTotalQuarticLargeCoeff_uniform_bound A c β hB hε hm
    (U := m) n i j k l r
  let J : Shell 2 × Shell 2 → ℂ := fun _ => D
  let C := D * phaseTwo.real univ
  have hC : 0 ≤ C := mul_nonneg hD ENNReal.toReal_nonneg
  have hnorm : ‖(D : ℂ)‖ₑ = ENNReal.ofReal D := by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hD]
  have hrow (R : Four) : (∫⁻ _ : Shell 2, ‖(D : ℂ)‖ₑ ∂occupationFibreMeasure 0 R) ≤ ENNReal.ofReal C := by
    change (∫⁻ _ : Shell 2, ‖(D : ℂ)‖ₑ ∂occupationFibreMeasure 0 R) ≤
      ENNReal.ofReal (D * phaseTwo.real univ)
    rw [lintegral_const, hnorm, ENNReal.ofReal_mul hD, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact mul_le_mul' le_rfl (occupationFibreMeasure_zero_univ_le R)
  exact (quarticCoeff_schur_bound n
    (measurable_fixedTotalQuarticLargeCoeff A c β hmβ n i j k l r ε hP)
    (J := J) measurable_const
    (hbound.mono fun z hz => by
      change ‖fixedTotalQuarticLargeCoeff A c β n i j k l r ε P z‖ₑ ≤ ‖(D : ℂ)‖ₑ
      rw [hnorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hz P hP ⟨le_rfl,le_rfl⟩))
    hC (fun R _ => Eventually.of_forall fun _ => hrow R)
      (fun R _ => Eventually.of_forall fun _ => hrow R) u v l r).1

theorem integrable_fixedTotalQuarticCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (n : ℕ) (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (u v : SectorHilbert n)
    {P : Four} (hP : P ∈ futureCone) :
    Integrable (fun z : SpectatorShells 0 0 n => conj (fixedTotalOccupationWave v z.2 r) *
      fixedTotalQuarticCoeff A c β n i j k l r P z * fixedTotalOccupationWave u z.1 l) (μ n) := by
  let U := invariantMass P ^ 2
  let ε := U⁻¹
  have hU : 0 < U := pow_pos (invariantMass_pos_of_future P hP) _
  have hε : 0 < ε := inv_pos.mpr hU
  have hUε : U*ε ∈ Ioc (0 : ℝ) 1 := by
    have h : U * ε = 1 := mul_inv_cancel₀ hU.ne'
    rw [h]
    exact ⟨one_pos,le_rfl⟩
  obtain ⟨D, _, hs⟩ := fixedTotalQuarticSmallCoeff_form_bound A c β hmβ hB i j
  have hsmall := (hs U ε hε hUε hP le_rfl n k l r u v).1
  have hlarge := integrable_quarticLargeCoeff A c β hmβ hB hε n i j k l r u v hP
  simp_rw [quarticCoeff_split A c β n i j k l r ε, mul_add, add_mul]
  exact hlarge.add hsmall

theorem eventually_fixedTotalQuarticCoeff_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hmβ : Measurable β) (hcβ : ContinuousOn β (Ioi 0)) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : I → Four} {Q : Four} (hP : ∀ a, P a ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) (n : ℕ) (i j : Spins 2) (k : Spins n)
    (l r : Spins (2+(0+n))) (u : SectorHilbert n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in f, ∀ v : SectorHilbert n,
      ‖∫ z, conj (fixedTotalOccupationWave v z.2 r) *
        (fixedTotalQuarticCoeff A c β n i j k l r (P a) z -
          fixedTotalQuarticCoeff A c β n i j k l r Q z) *
        fixedTotalOccupationWave u z.1 l ∂μ n‖ ≤ η * ‖v‖ := by
  let U := invariantMass Q ^ 2 + 1
  have hUm : invariantMass Q ^ 2 < U := by dsimp only [U]; linarith
  have hU : 0 < U := (sq_nonneg _).trans_lt hUm
  obtain ⟨D, hD, hs⟩ := fixedTotalQuarticSmallCoeff_form_bound A c β hmβ hB i j
  let g (ε : ℝ) := 2 * (D * Real.sqrt (U*ε) * ‖u‖)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have hg₀ : g 0 = 0 := by simp [g]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε < η/2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hh : Iio (η/2) ∈ 𝓝 (g 0) := Iio_mem_nhds (by rw [hg₀]; exact half_pos hη)
    exact hg.tendsto.eventually hh
  have huinv : 0 < U⁻¹ := inv_pos.mpr hU
  have hcut : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 U⁻¹ := Ioc_mem_nhdsGT huinv
  obtain ⟨ε, hε, hgε⟩ := (hcut.and hev).exists
  have hUε : U*ε ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hU hε.1, (mul_le_mul_of_nonneg_left hε.2 hU.le).trans_eq (mul_inv_cancel₀ hU.ne')⟩
  obtain ⟨err, herr, hlarge⟩ := exists_fixedTotalQuarticLargeCoeff_formError A c β hmβ hcβ
    hB hε.1 hP hQ hPQ n i j k l r u
  have hmc : Continuous (fun P => invariantMass P ^ 2) := by unfold invariantMass minkowski; fun_prop
  have hmt : ∀ᶠ a in f, invariantMass (P a)^2 < U :=
    ((hmc.tendsto Q).comp hPQ).eventually (Iio_mem_nhds hUm)
  filter_upwards [hlarge, herr.eventually (Iio_mem_nhds (half_pos hη)), hmt] with a ha haerr ham
  intro v
  let F (κ : SpectatorShells 0 0 n → ℂ) (z : SpectatorShells 0 0 n) :=
    conj (fixedTotalOccupationWave v z.2 r) * κ z * fixedTotalOccupationWave u z.1 l
  let Ks := fixedTotalQuarticSmallCoeff A c β n i j k l r ε
  let Kl := fixedTotalQuarticLargeCoeff A c β n i j k l r ε
  have haS := hs U ε hε.1 hUε (hP a) ham.le n k l r u v
  have hqS := hs U ε hε.1 hUε hQ hUm.le n k l r u v
  have haL := integrable_quarticLargeCoeff A c β hmβ hB hε.1 n i j k l r u v (hP a)
  have hqL := integrable_quarticLargeCoeff A c β hmβ hB hε.1 n i j k l r u v hQ
  have hsp (z : SpectatorShells 0 0 n) :
      F (fun z => fixedTotalQuarticCoeff A c β n i j k l r (P a) z -
        fixedTotalQuarticCoeff A c β n i j k l r Q z) z =
      (F (fun z => Kl (P a) z - Kl Q z) z + (F (Ks (P a)) z - F (Ks Q) z)) := by
    simp only [F, quarticCoeff_split A c β n i j k l r ε, Kl, Ks]
    ring
  change ‖∫ z, F (fun w => fixedTotalQuarticCoeff A c β n i j k l r (P a) w -
    fixedTotalQuarticCoeff A c β n i j k l r Q w) z ∂μ n‖ ≤ _
  simp_rw [hsp]
  have hLdiff : Integrable (fun z => F (fun z => Kl (P a) z - Kl Q z) z) (μ n) := by
    simp only [F, Kl, mul_sub, sub_mul]
    exact haL.sub hqL
  have haI : Integrable (F (Ks (P a))) (μ n) := haS.1
  have hqI : Integrable (F (Ks Q)) (μ n) := hqS.1
  have hSdiff : Integrable (fun z => F (Ks (P a)) z - F (Ks Q) z) (μ n) := haI.sub hqI
  rw [integral_add hLdiff hSdiff, integral_sub haI hqI]
  refine (norm_add_le _ _).trans (add_le_add (ha.2 v) ((norm_sub_le _ _).trans
    (add_le_add haS.2 hqS.2))) |>.trans ?_
  have hgv : g ε * ‖v‖ ≤ (η/2) * ‖v‖ := mul_le_mul_of_nonneg_right hgε.le (norm_nonneg _)
  have hav : err a * ‖v‖ ≤ (η/2) * ‖v‖ := mul_le_mul_of_nonneg_right haerr.le (norm_nonneg _)
  change err a * ‖v‖ + _ ≤ _
  dsimp only [g] at hgv
  linarith only [hgv, hav]

end QG.Scalar.Scattering

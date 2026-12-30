import QG.Scalar.Integration.Splitting.RegisteredSplittingInvariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted

/-! Every leg on a high binding vacancy is outside all the splitting
annuli. The shell operators, the finite block flows and both strong
limits therefore fix the original vector where required. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open NormedSpace
open scoped Topology
open QG.Canonical.BindingRanges
open Scattering.RadialRegistration (base)
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion
open private fitted_vacancy_wave fitted_legEnergy_gt_fraction from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} {w : SplittingWindows N c}
    {Z : Unitary completedHilbert completedHilbert}

/-- The lower frequency is uniform over every vacancy in a high strip. -/
private theorem high (c : Constants) :
    ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy (base c) (stripWindow i))
      (v : completedHilbert.E), V.reads v →
      ∀ (ann : Set Space3) (ha : MeasurableSet ann),
        (∀ k ∈ ann, ‖k‖ ≤ 6) →
          ((relativeEntry_countBandNumber ann ha).spectral completedSectors).P (Iio 1) v = v := by
  have hm : 0 < c.mass := mass_pos
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (10 * (c.hbar * 6 / c.mass))
  filter_upwards [eventually_ge_atTop k₀] with i hi V v hv ann ha hann
  apply completedSectors.ext
  intro n
  filter_upwards [(relativeEntry_countBandNumber ann ha).spectral_event completedSectors (Iio 1)
    measurableSet_Iio n v, fitted_vacancy_wave V hv n] with k hp hk
  rw [hp]
  by_cases hzero : completedSectors.wave n v k = 0
  · simp only [hzero, ite_self]
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hzero
  obtain ⟨_, hI, hs⟩ := hk σ hσ
  have hE : 10 * (c.hbar * 6 / c.mass) ≤ ScalarModel.BH.Body.energy c k :=
    (hk₀.trans (Nat.cast_le.mpr hi)).trans hI.1
  have he : 0 < ScalarModel.BH.Body.energy c k :=
    lt_of_lt_of_le (by have := c.quantum; positivity) hE
  have hout (l : Fin n) : k l ∉ ann := by
    intro hl
    have hleg := fitted_legEnergy_gt_fraction he hs l
    have hu : legEnergy c (k l) ≤ c.hbar * 6 / c.mass :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hann _ hl) c.quantum.le) hm.le
    linarith only [hE, hleg, hu]
  have hvac : (relativeEntry_countBandNumber ann ha).value n k = 0 := by
    simp [relativeEntry_countBandNumber, hout]
  simp only [hvac, mem_Iio, zero_lt_one, ite_true]

/-- The result uses the exact product of the two count-truncated limits. -/
theorem fixes_vacancy (hZ : w.Rotation C R ρ completedSectors Z) :
    ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy (base c) (stripWindow i))
      (v : completedHilbert.E), V.reads v → Z v = v := by
  obtain ⟨U, Y, B, hU, hY, hB, hProduct⟩ := hZ
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  let T (i : Fin 2) (j n : ℕ) := wickVertexDyadic_projectedShell completedSectors
    c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  filter_upwards [high c] with a ha V v hv
  have h₀ (i : Fin 2) (j n : ℕ) : T i j n v = 0 := by
    have hr : 1 ≤ r n := one_le_pow₀ (by norm_num)
    have hℓ : 1 ≤ ℓ n := by
      have hlog := Real.log_nonneg (show 1 ≤ w.J n by linarith only [(w.stage n).1])
      unfold ℓ wickVertexDyadicStageLength
      linarith only [Real.log_nonneg (show 1 ≤ 1+Real.log (w.J n) by linarith only [hlog])]
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1/(24*r n*ℓ n)) (6/r n)}
    have hmeas : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    have he := ha V v hv ann hmeas (fun k hk => hk.2.trans (div_le_self (by norm_num) hr))
    have h := (wickVertexDyadic_projectedShell_annulusVacuum C c R ρ (zero_lt_one.trans_le hr) hℓ
      (w.I n) (w.meets n) completedSectors (w.cap n) (w.F n) (w.bounded n)
      (w.cutoff n) (D j) (w.C₁/r n) (w.C₂/(r n)^2) (U i j n) (hU i j n)).1
    have hh : T i j n (((relativeEntry_countBandNumber ann hmeas).spectral completedSectors).P
        (Iio 1) v) = 0 := DFunLike.congr_fun h v
    rwa [he] at hh
  have hp (i : Fin 2) (k : ℕ) (t : ℝ) : Y i k t v = v := by
    apply tendsto_nhds_unique (hY i k t v)
    refine tendsto_const_nhds.congr fun j => Eq.symm ?_
    apply exp_fixed_of_apply_zero
    change (((t : ℂ) * Complex.I) • ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i k,
      T i j n : Op completedHilbert) v = 0
    simp only [smul_apply, sum_apply, h₀, Finset.sum_const_zero, smul_zero]
  have hb (i : Fin 2) : B i 1 v = v :=
    tendsto_nhds_unique ((hB i v).tendsto_at 1)
      (tendsto_const_nhds.congr fun k => (hp i k (-1/c.hbar)).symm)
  rw [hProduct, LinearIsometryEquiv.trans_apply, hb, hb]

end QG.Scalar.Integration.RegisteredSplitting

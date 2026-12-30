import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! Strong Riesz pairing in the momentum components of the original
Hamiltonian cubic. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol
open private strongWeight strongWeight_pos shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinStrongSymbol trialRawEinsteinCubic trialRawEinsteinCubic_measurable
  trialEinsteinCubicBound trialEinsteinCubicBound_pos
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private integral_diagonal_average from QG.Boson.WhiteSymbol
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry

/-- The coefficient of the symmetric polarization of the plane-wave
primitive on its actual conserving plane, extended by zero on the
zero-radius legs. -/
def trialEinsteinPlaneCubic (c : Constants) (k : Shell 3) (a : Spins 3) : ℂ :=
  shearShell.indicator (fun q => trialEinsteinCubicCoefficient c q a) k

private def trialCommutingLeg (u : realFrameSpace) : Amp :=
  weightedAmp (frameRep u) fun k => (Real.sqrt 2 * strongWeight k)⁻¹

private def trialTestLeg (w : realFrameSpace) : Amp :=
  weightedAmp (frameRep w) fun k => ‖k‖ * strongWeight k / Real.sqrt 2

private theorem trialShearIntegrand_original (c : Constants) (u v w : realFrameSpace)
    (a : Spins 3) (p : Space3 × Space3) :
    (1 / (2 * Real.sqrt 2) : ℝ) • spinTriple (a 0) (a 1) (a 2)
      (fun k => trialEinsteinStrongSymbol c k a) (frameRep u) (frameRep v) (frameRep w) p =
      spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinPlaneCubic c k a)
        (trialCommutingLeg u) (trialCommutingLeg v) (trialTestLeg w) p := by
  let k := planeTriple p
  by_cases hk : k ∈ shearShell
  · have h₀ := (strongWeight_pos (k 0)).ne'
    have h₁ := (strongWeight_pos (k 1)).ne'
    have h₂ : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hK : trialEinsteinStrongSymbol c k a =
        (↑(‖k 2‖ * strongWeight (k 2) / (strongWeight (k 0) * strongWeight (k 1))) : ℂ) *
          trialEinsteinCubicCoefficient c k a := by
      unfold trialEinsteinStrongSymbol trialStrongShearSymbol
      exact indicator_of_mem hk _
    simp only [spinTriple]
    change _ • (trialEinsteinStrongSymbol c k a *
      frameRep u (k 0) (a 0) * frameRep v (k 1) (a 1) * frameRep w (k 2) (a 2)) =
      trialEinsteinPlaneCubic c k a * trialCommutingLeg u (k 0) (a 0) *
        trialCommutingLeg v (k 1) (a 1) * trialTestLeg w (k 2) (a 2)
    rw [hK, trialEinsteinPlaneCubic, indicator_of_mem hk]
    simp only [trialCommutingLeg, trialTestLeg, weightedAmp, Pi.smul_apply, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h₀, Complex.ofReal_ne_zero.mpr h₁,
      Complex.ofReal_ne_zero.mpr h₂]
    linear_combination (‖k 2‖ : ℂ) * (strongWeight (k 2) : ℂ) *
      trialEinsteinCubicCoefficient c k a * frameRep u (k 0) (a 0) *
      frameRep v (k 1) (a 1) * frameRep w (k 2) (a 2) * hs
  · have hK : trialEinsteinStrongSymbol c k a = 0 := by
      unfold trialEinsteinStrongSymbol trialStrongShearSymbol
      exact indicator_of_notMem hk _
    have hL : trialEinsteinPlaneCubic c k a = 0 := indicator_of_notMem hk _
    simp only [spinTriple, ← show k = planeTriple p from rfl, hK, hL, zero_mul, smul_zero]

/-- On a strong output test, the Riesz representative pairs with three
times the polarized original cubic. The two arguments are in commuting
momentum coordinates. The test carries the conjugate-output conversion. -/
theorem trialEinsteinStrongRiesz_original (c : Constants) (u v w : realFrameSpace) :
    ⟪trialEinsteinStrongRiesz c u v, w⟫_ℝ = 3 * (∑ a : Spins 3,
      ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinPlaneCubic c k a)
        (trialCommutingLeg u) (trialCommutingLeg v) (trialTestLeg w) p).re := by
  rw [trialEinsteinStrongRiesz_inner]
  simp_rw [← trialShearIntegrand_original, integral_smul, ← Finset.smul_sum]
  simp only [Complex.real_smul, Complex.re_ofReal_mul]
  ring

private theorem trialPlane_nonzero :
    ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i, planeTriple p i ≠ 0 :=
  ae_all_iff.mpr fun i : Fin 3 => (plane_leg_quasiMeasurePreserving i).ae (Measure.ae_ne
    (volume : Measure Space3) 0)

/-- On compact annular Fourier data, the polarized plane coefficient has
the actual unsymmetrized cubic density on its integrated diagonal. -/
theorem trialEinsteinPlaneCubic_diagonal (c : Constants) {lo hi : ℝ} (hlo : 0 < lo)
    {f : Amp} (hf : Amplitude f) (hs : ∀ k, ‖k‖ ∉ Icc lo hi → f k = 0) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
      (fun k => trialEinsteinPlaneCubic c k a) f f f p) =
    ∫ p : Space3 × Space3, cubicKernel c f (planeTriple p) := by
  classical
  let A := {k : Shell 3 | ∀ i, ‖k i‖ ∈ Icc lo hi}
  let C := trialEinsteinCubicBound c
  let D := C * (3 * |hi|) / lo ^ 3
  let G (k : Shell 3) (a : Spins 3) := A.indicator (fun q => trialRawEinsteinCubic c q a) k
  let M : Space3 → ℝ := (closedBall (0 : Space3) hi).indicator (fun _ => D)
  have hC := (trialEinsteinCubicBound_pos c).le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : MeasurableSet A := by
    have he : A = ⋂ i : Fin 3, (fun k : Shell 3 => ‖k i‖) ⁻¹' Icc lo hi := by
      ext k
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage
      (measurable_norm.comp (measurable_pi_apply i))
  have hM : MemLp M 2 volume := memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet
    D (Or.inr measure_closedBall_lt_top.ne)
  have hG (a : Spins 3) : Measurable (fun k => G k a) :=
    (trialRawEinsteinCubic_measurable c a).indicator hA
  have hb (k : Shell 3) (a : Spins 3) (i : Fin 3) : ‖G k a‖ ≤ M (k i) := by
    by_cases hk : k ∈ A
    · have h₀ (j : Fin 3) : k j ≠ 0 :=
        norm_pos_iff.mp (hlo.trans_le (hk j).1)
      have hB : k i ∈ closedBall (0 : Space3) hi :=
        mem_closedBall_zero_iff.mpr (hk i).2
      have hN : ∑ j, ‖k j‖ ≤ 3 * |hi| :=
        (Finset.sum_le_sum fun j _ => (hk j).2.trans (le_abs_self _)).trans_eq (by simp)
      have hP : lo ^ 3 ≤ ∏ j, ‖k j‖ := by
        simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3)))
          (f := fun _ => lo) (g := fun j => ‖k j‖) (fun _ _ => hlo.le) (fun j _ => (hk j).1)
      simp only [G, M, indicator_of_mem hk, indicator_of_mem hB]
      have hRaw := ((cubic_symbol c).choose_spec.choose_spec.2.2 k h₀).2 a
      exact hRaw.trans <| (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC)
        ((by positivity : 0 ≤ lo ^ 3).trans hP)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hP)
    · simp only [G, indicator_of_notMem hk, norm_zero]
      exact indicator_nonneg (fun _ _ => hD) _
  have hI (a : Spins 3) := spinTriple_integrable (a 0) (a 1) (a 2)
    (hG a) hM (fun k => hb k a 1) hf hf hf
  have hRot (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hM
      (fun k => rotate_bound hb σ k a 1) hf hf hf
  have hprod (a : Spins 3) {k : Shell 3} (hk : k ∉ A) :
      (∏ j, f (k j) (a j)) = 0 := by
    have he : ∃ i, ‖k i‖ ∉ Icc lo hi := not_forall.mp hk
    obtain ⟨i, hi'⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hs _ hi'])
  have hLeft (a : Spins 3) :
      (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinPlaneCubic c k a) f f f p) =
      ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => WhiteSymbol.average G k a) f f f p := by
    apply integral_congr_ae
    filter_upwards [trialPlane_nonzero] with p hp
    rw [spinTriple_slots (trialEinsteinPlaneCubic c) (fun _ => f),
      spinTriple_slots (WhiteSymbol.average G) (fun _ => f)]
    by_cases hk : planeTriple p ∈ A
    · have hz : planeTriple p ∈ shearShell := ⟨by change p.1 + p.2 + (-p.1 - p.2) = 0; abel, hp⟩
      rw [trialEinsteinPlaneCubic, indicator_of_mem hz, trialEinsteinCubicCoefficient]
      congr 1
      unfold WhiteSymbol.average
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      have hσ : planeTriple p ∘ σ ∈ A := fun i => hk (σ i)
      simp [rotate, G, indicator_of_mem hσ]
    · simp [hprod a hk]
  simp_rw [hLeft]
  rw [integral_diagonal_average G f hI hRot, ← integral_finsetSum _ (fun a _ => hI a)]
  apply integral_congr_ae
  filter_upwards [trialPlane_nonzero] with p hp
  rw [trialRawEinsteinCubic_diagonal c (planeTriple p) hp f]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spinTriple_slots G (fun _ => f)]
  by_cases hk : planeTriple p ∈ A <;> simp [G, indicator_of_mem, indicator_of_notMem, hk, hprod]

end QG.Scalar.Scattering

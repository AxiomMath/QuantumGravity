import QG.Scalar.Geometry.Radial.Evolution.RadialAnnularPhaseReading
import QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation

/-! Recover the amplitude class of an energy limit and pass its pairings
against annular entrances that converge strongly in amplitude. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

open private boundedAmplitudeWeight boundedAmplitudeMap boundedAmplitudeMap_apply
  boundedWeight_valid amplitude_of_bounded_norms xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private infraredCut infraredCutAmp toAmp_infraredCutAmp from QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private smoothEnergy_congr from QG.Scalar.Geometry.Flow.FlowSelection

/-- Uniform ordinary amplitude bounds and order-zero energy convergence
give an ordinary amplitude representative of the limit with the same bound.
The capped multipliers are continuous on the order-zero energy phase. -/
theorem radial_amplitude_of_energy_limit (c : Constants) {u : ℕ → Amp} {y : Amp}
    (hu : ∀ n, X 0 (u n)) (hy : X 0 y)
    (hEnergy : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y)))
    {M : ℝ} (hAmp : ∀ n, Amplitude (toAmp c (u n)) ∧ normAmp (toAmp c (u n)) ≤ M) :
    Amplitude (toAmp c y) ∧ normAmp (toAmp c y) ≤ M := by
  apply amplitude_of_bounded_norms c hy
  intro N
  let a (v : Amp) := weightedAmp v (boundedAmplitudeWeight c N)
  have hApprox (n : ℕ) : normAmp (a (u n)) ≤ M := by
    let v := toAmp c (u n)
    have hv : X 0 v := by simpa only [X, xWeight_zero_eq, v] using (hAmp n).1
    have hm : Measurable (infraredCut c N) := by unfold infraredCut; fun_prop
    have hd (k : Space3) : |infraredCut c N k| ≤ 1 * bracket k ^ 0 := by
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
      simp only [infraredCut, pow_zero, mul_one, abs_of_nonneg
        (le_min (mul_nonneg hN (Real.sqrt_nonneg _)) zero_le_one)]
      exact min_le_right _ _
    have hNorm := (weighted_amplitude_of_X hv hm hd).2
    rw [xNorm_zero_eq_normAmp, one_mul] at hNorm
    have he : a (u n) = weightedAmp v (infraredCut c N) := by
      change weightedAmp (u n) (fun k => min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹) = _
      rw [← toAmp_infraredCutAmp]
      funext k
      simp only [v, toAmp, infraredCutAmp, weightedAmp, smul_smul]
      rw [mul_comm]
    exact (he ▸ hNorm).trans (hAmp n).2
  have hCut : Tendsto (fun n => coordinates 0 (a (u n))) atTop (𝓝 (coordinates 0 (a y))) := by
    have h := (boundedAmplitudeMap c N).continuous.continuousAt.tendsto.comp hEnergy
    simpa only [Function.comp_def, boundedAmplitudeMap_apply c N hy,
      fun n => boundedAmplitudeMap_apply c N (hu n), a] using h
  have hLp := ampLp_tendsto_of_coordinates (boundedWeight_valid c N hy)
    (fun n => boundedWeight_valid c N (hu n)) hCut
  rw [← ampLp_norm (amplitude_norm_of_order (boundedWeight_valid c N hy)).1]
  apply le_of_tendsto hLp.norm
  exact .of_forall fun n => by
    rw [ampLp_norm (amplitude_norm_of_order (boundedWeight_valid c N (hu n))).1]
    exact hApprox n

/-- The annular pairing of the original amplitude converges under
order-zero energy convergence. The annular test restricts away from zero. -/
theorem radial_annular_pairing_of_energy_limit (c : Constants) {u : ℕ → Amp} {y b : Amp}
    (hu : ∀ n, X 0 (u n)) (hy : X 0 y) (hb : Annular b)
    (hEnergy : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y))) :
    Tendsto (fun n => (pairAmp (toAmp c (u n)) b).im) atTop (𝓝 (pairAmp (toAmp c y) b).im) := by
  have hRead (v : Amp) (hv : X 0 v) :
      (2 : ℝ)⁻¹ * annularPhase c b (coordinates 0 v) = (pairAmp (toAmp c v) b).im := by
    rw [annularPhase_coordinates c hb hv, ell, pair_toAmp_left]
    ring
  have hl := ((annularPhase c b).continuous.continuousAt.tendsto.comp hEnergy).const_mul (2 : ℝ)⁻¹
  simpa only [Function.comp_apply, fun n => hRead (u n) (hu n), hRead y hy] using hl

/-- In the mixed endpoint pairing one may vary the annular entrance
by a strong amplitude approximation. The outgoing factor only needs
a uniform amplitude bound and order-zero energy convergence. -/
theorem radial_annular_pairing_with_strong_entrance (c : Constants)
    {u : ℕ → Amp} {y b : Amp} {bBand : ℕ → Amp}
    (hu : ∀ n, X 0 (u n)) (hy : X 0 y) (hb : Annular b)
    (hEnergy : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y)))
    {M : ℝ} (hAmp : ∀ n, Amplitude (toAmp c (u n)) ∧ normAmp (toAmp c (u n)) ≤ M)
    (hB : L2Limit atTop bBand b) :
    Tendsto (fun n => (pairAmp (toAmp c (u n)) (bBand n)).im) atTop
      (𝓝 (pairAmp (toAmp c y) b).im) := by
  let F (n : ℕ) := (pairAmp (toAmp c (u n)) (bBand n)).im
  let G (n : ℕ) := (pairAmp (toAmp c (u n)) b).im
  have hDiff : Tendsto (fun n => F n - G n) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => M * normAmp (bBand n - b)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hB.2.2.const_mul M
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hUpper
    filter_upwards [hB.2.1] with n hn
    have hPair : pairAmp (toAmp c (u n)) (bBand n) - pairAmp (toAmp c (u n)) b =
        pairAmp (toAmp c (u n)) (bBand n - b) := by
      rw [← pair_conj (bBand n) (toAmp c (u n)), ← pair_conj b (toAmp c (u n)),
        ← map_sub, ← pair_sub_left hn hb.1 (hAmp n).1, pair_conj]
    rw [dist_zero_right, Real.norm_eq_abs]
    change |(pairAmp (toAmp c (u n)) (bBand n) - pairAmp (toAmp c (u n)) b).im| ≤ _
    rw [hPair]
    exact (Complex.abs_im_le_norm _).trans
      ((pair_bound (hAmp n).1 (amplitude_sub hn hb.1)).trans
        (mul_le_mul_of_nonneg_right (hAmp n).2 (Real.sqrt_nonneg _)))
  have h := hDiff.add (radial_annular_pairing_of_energy_limit c hu hy hb hEnergy)
  simpa only [zero_add, F, G, sub_add_cancel] using h

/-- At each endpoint the fixed entrance is annular. Convergence of the
outgoing solution in energy, with a uniform amplitude bound, suffices
to pass conservation to the two limiting endpoints. -/
theorem radial_endpoint_pairing_of_energy_limits (c : Constants)
    {u v : ℕ → Amp} {y z f b : Amp} {fBand bBand : ℕ → Amp}
    (hu : ∀ n, X 0 (u n)) (hv : ∀ n, X 0 (v n)) (hy : X 0 y) (hz : X 0 z)
    (hf : Annular f) (hb : Annular b)
    (hU : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y)))
    (hV : Tendsto (fun n => coordinates 0 (v n)) atTop (𝓝 (coordinates 0 z)))
    {M N : ℝ}
    (hAmpU : ∀ n, Amplitude (toAmp c (u n)) ∧ normAmp (toAmp c (u n)) ≤ M)
    (hAmpV : ∀ n, Amplitude (toAmp c (v n)) ∧ normAmp (toAmp c (v n)) ≤ N)
    (hF : L2Limit atTop fBand f) (hB : L2Limit atTop bBand b)
    (hPair : ∀ᶠ n in atTop,
      (pairAmp (toAmp c (u n)) (bBand n)).im = (pairAmp (fBand n) (toAmp c (v n))).im) :
    (pairAmp (toAmp c y) b).im = (pairAmp f (toAmp c z)).im := by
  have hLeft := radial_annular_pairing_with_strong_entrance c hu hy hb hU hAmpU hB
  have hRight := (radial_annular_pairing_with_strong_entrance c hv hz hf hV hAmpV hF).neg
  have hSwap (w q : Amp) : -(pairAmp w q).im = (pairAmp q w).im := by
    rw [← pair_conj w q, Complex.conj_im]
  simp_rw [hSwap] at hRight
  exact tendsto_nhds_unique (hLeft.congr' hPair) hRight

/-- Energy limits of the same canonical band solutions identify the
backward endpoint with the installed inverse when the forward energy
endpoint differentiates the original fixed-date entrance ray. -/
theorem radial_inverse_of_energy_endpoints
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (p : Prior) {a d : ℝ} {C : Amp → ℝ}
    (hJets : Canonical.BH.RegularFlow.Jets (A.y a) (A.flow a d) (A.tangent a d) C)
    {u : ℕ → Amp} {y f : Amp} {fBand : ℕ → Amp}
    (hu : ∀ n, X 0 (u n)) (hy : X 0 y) (hf : Annular f)
    (hU : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y)))
    {M : ℝ} (hAmpU : ∀ n, Amplitude (toAmp units (u n)) ∧ normAmp (toAmp units (u n)) ≤ M)
    (hF : L2Limit atTop fBand f)
    (hForward : ∀ b, Annular b →
      ∃ (v : ℕ → Amp) (z : Amp) (bBand : ℕ → Amp) (N : ℝ) (m : ℕ),
        (∀ n, X 0 (v n)) ∧ SmoothEnergy z ∧
        Tendsto (fun n => coordinates 0 (v n)) atTop (𝓝 (coordinates 0 z)) ∧
        (∀ n, Amplitude (toAmp units (v n)) ∧ normAmp (toAmp units (v n)) ≤ N) ∧
        L2Limit atTop bBand b ∧
        HasDerivAt (fun s => coordinates m (A.flow a d (ray (A.y a) b s)))
          (coordinates m z) 0 ∧
        ∀ᶠ n in atTop,
          (pairAmp (toAmp units (u n)) (bBand n)).im =
            (pairAmp (fBand n) (toAmp units (v n))).im) :
    toAmp units y =ᵐ[volume] (A.tangent a d).inverse f := by
  apply inverse_eq_of_annular_readings_and_symplectic_pairing A p hJets hf.1
    (radial_amplitude_of_energy_limit units hu hy hU hAmpU).1
  intro b hb
  obtain ⟨v, z, bBand, N, m, hv, hz, hV, hAmpV, hB, hDeriv, hPair⟩ := hForward b hb
  refine ⟨toAmp units z, (radial_amplitude_of_energy_limit units hv (hz 0) hV hAmpV).1, ?_, ?_⟩
  · have hEq := energy_amp_ae z
    have hSmooth := (smoothEnergy_congr hEq).mpr hz
    apply radial_installed_forward_annular_of_phase_derivative A a d hb hSmooth m
    rwa [SmallBranch.coordinates_congr (hSmooth m) (hz m) hEq]
  · exact radial_endpoint_pairing_of_energy_limits units hu hv hy (hz 0) hf hb
      hU hV hAmpU hAmpV hF hB hPair

end QG.Scalar.Geometry.Dirichlet

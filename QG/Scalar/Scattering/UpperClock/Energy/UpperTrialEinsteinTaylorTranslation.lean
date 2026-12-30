import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearTranslation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizedBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! Exact recentering of the differentiated Einstein contribution. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private pair_translate from QG.Scalar.Geometry.Dirichlet.TranslationLaw
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns

set_option maxHeartbeats 800000

private abbrev Supported (R : ℝ) (y : Amp) :=
  ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → y k = 0

private abbrev remainder (c : Constants) (R : ℝ) :=
  trialEinsteinRemainder c (trialEinsteinStrongShear c) (trialStrongCoordinates R)

private theorem supported_translate {R : ℝ} {y : Amp} (hs : Supported R y) (x : Space3) :
    Supported R (DS.translate x y) :=
  hs.mono fun k hk h => by simp [DS.translate, hk h]

private theorem remainder_physical (c : Constants) {R : ℝ} {y : Amp}
    (hy : X 2 y) (hs : Supported R y) :
    remainder c R (coordinates 0 y) =
      (einsteinStationary c).E (trialEinsteinInverse c y) - (pairAmp y y).re := by
  have ha := (amplitude_norm_of_X hy).1
  dsimp only [remainder, trialEinsteinRemainder]
  rw [trialStrongCoordinates_physical (trialAmplitude_x_zero ha) hy hs,
    ← (trialEinsteinInverse_coordinates c hy).2, trialFreeColumnEnergy_physical ha]
  rfl

private theorem remainder_translate (c : Constants) {R : ℝ} (x : Space3) {y : Amp}
    (hy : X 2 y) (hs : Supported R y)
    (hI : inBall (einsteinStationary c).radius (trialEinsteinInverse c y)) :
    remainder c R (coordinates 0 (DS.translate x y)) = remainder c R (coordinates 0 y) := by
  have hEq := Canonical.SmallBranch.coordinates_congr
    (trialEinsteinInverse_coordinates c (X_translate hy x)).1 (X_translate hI.1 x)
    (trialEinsteinInverse_translate c x hy)
  have hE : (einsteinStationary c).E (trialEinsteinInverse c (DS.translate x y)) =
      (einsteinStationary c).E (trialEinsteinInverse c y) := by
    calc
      _ = (einsteinStationary c).E (DS.translate x (trialEinsteinInverse c y)) :=
        congrArg (einsteinStationary c).e hEq
      _ = _ := by simpa only [neg_neg] using (einsteinStationary c).energy_translate hI (-x)
  rw [remainder_physical c (X_translate hy x) (supported_translate hs x),
    remainder_physical c hy hs, hE, pair_translate]

private theorem remainder_translate_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) (R : ℝ) (x : Space3) (L M : E →L[ℝ] TrialColumnSpace) (y : E → Amp)
    (h : ∀ᶠ u in 𝓝 0, X 2 (y u) ∧ Supported R (y u) ∧
      L u = coordinates 0 (y u) ∧ M u = coordinates 0 (DS.translate x (y u))) :
    remainder c R ∘ M =ᶠ[𝓝 0] remainder c R ∘ L := by
  let W := trialStrongCoordinates R ∘L L
  let S := trialEinsteinStrongShear c
  let q (u : E) := W u - S (W u) (W u)
  have hW : Continuous (fun u : E => W u) := W.continuous
  have hq : Continuous q := hW.sub (S.continuous₂.comp₂ hW hW)
  let K := Real.sqrt (Fintype.card Component)
  have hc : Continuous (fun u => K * ‖q u‖) := hq.norm.const_mul K
  have h0 : K * ‖q 0‖ < (einsteinStationary c).radius := by
    simpa [q] using (einsteinStationary c).positive
  filter_upwards [h, hc.continuousAt.eventually (gt_mem_nhds h0)] with u hu hb
  obtain ⟨hy, hs, hL, hM⟩ := hu
  obtain ⟨hX, hCoord⟩ := trialEinsteinInverse_coordinates c hy
  have hWphys : W u = coordinates 2 (y u) := by
    change trialStrongCoordinates R (L u) = _
    rw [hL, trialStrongCoordinates_physical (trialAmplitude_x_zero (amplitude_norm_of_X hy).1) hy hs]
  have hball : inBall (einsteinStationary c).radius (trialEinsteinInverse c (y u)) := by
    refine ⟨hX, (xNorm_le_coordinates hX).trans_lt ?_⟩
    rw [hCoord, ← hWphys]
    exact hb
  change remainder c R (M u) = remainder c R (L u)
  rw [hM, hL]
  exact remainder_translate c x hy hs hball

/-- Every factorial-normalized mixed Taylor form is unchanged when all
physical directions are translated together within the same Fourier support. -/
theorem trialEinsteinMixedTaylor_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Constants) (R : ℝ) (x : Space3) (L M : E →L[ℝ] TrialColumnSpace) (y : E → Amp)
    (h : ∀ᶠ u in 𝓝 0, X 2 (y u) ∧ Supported R (y u) ∧
      L u = coordinates 0 (y u) ∧ M u = coordinates 0 (DS.translate x (y u)))
    (n : ℕ) (v : Fin n → E) :
    (trialDifferentiatedTerm (remainder c R) n).form (fun i => M (v i)) =
      (trialDifferentiatedTerm (remainder c R) n).form (fun i => L (v i)) := by
  have ha := trialEinsteinRemainder_analytic c (trialEinsteinStrongShear c) (trialStrongCoordinates R)
  have hGerm := remainder_translate_germ c R x L M y h
  rw [trialDifferentiatedTerm_comp ha L hGerm, trialDifferentiatedTerm_comp ha M EventuallyEq.rfl]

/-- Recentring preserves the selected finite Taylor cutoff in each degree.
The physical amplitudes use Lebesgue measure and the order-two energy space. -/
theorem trialEinsteinTaylorCutoff_translate (c : Constants) {R : ℝ} (N : ℕ) (x : Space3)
    {y : Amp} (hy : X 2 y) (hs : Supported R y) :
    trialTaylorCutoff (remainder c R) N (coordinates 0 (DS.translate x y)) =
      trialTaylorCutoff (remainder c R) N (coordinates 0 y) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (coordinates 0 y)
  let M := ContinuousLinearMap.toSpanSingleton ℝ (coordinates 0 (DS.translate x y))
  have hFamily (t : ℝ) : X 2 (t • y) ∧ Supported R (t • y) ∧
      L t = coordinates 0 (t • y) ∧ M t = coordinates 0 (DS.translate x (t • y)) := by
    have hComm : DS.translate x (t • y) = t • DS.translate x y := by
      funext k a
      simp only [DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    refine ⟨x_smul t hy, hs.mono (fun k hk h => by simp [hk h]), ?_, ?_⟩
    · exact (coordinates_smul t (trialAmplitude_x_zero (amplitude_norm_of_X hy).1)).symm
    · rw [hComm, coordinates_smul t (trialAmplitude_x_zero (amplitude_norm_of_X (X_translate hy x)).1)]
      rfl
  have hGerm := remainder_translate_germ c R x L M (fun t => t • y)
    (Eventually.of_forall hFamily)
  have ha := trialEinsteinRemainder_analytic c (trialEinsteinStrongShear c) (trialStrongCoordinates R)
  unfold trialTaylorCutoff
  apply Finset.sum_congr rfl
  intro n _
  rw [← QG.Geometry.iteratedDeriv_ray ha, ← QG.Geometry.iteratedDeriv_ray ha]
  exact congrArg ((n.factorial : ℝ)⁻¹ • ·) (hGerm.iteratedDeriv_eq n)

/-- Both the nonlinear finite list and the stage bias may be evaluated
on the same recentered wave, with no additional error. -/
theorem trialEinsteinBiasedTaylorDensity_translate (c : Constants) {R : ℝ} (a : ℝ)
    (j N : ℕ) (x : Space3) {y : Amp} (hy : X 2 y) (hs : Supported R y) :
    trialEinsteinBiasedTaylorDensity c R a j N (DS.translate x y) =
      trialEinsteinBiasedTaylorDensity c R a j N y := by
  have hn : normAmp (DS.translate x y) = normAmp y := by
    unfold normAmp
    rw [pair_translate]
  unfold trialEinsteinBiasedTaylorDensity
  rw [hn, trialEinsteinTaylorCutoff_translate c N x hy hs]

/-- Move the position-independent density to the recentered screened wave.
The only phases in that wave act on its incoming legs. -/
theorem trialEinsteinLocalizedDensity_recenter (c : Constants) (g θ θ' : Space3 → ℝ)
    {R : ℝ} (a : ℝ) (j N : ℕ) (b : Space3) (y : Amp)
    (hX : X 2 (trialLocalizedWave g θ θ' b y))
    (hs : Supported R (trialLocalizedWave g θ θ' b y)) :
    trialEinsteinBiasedTaylorDensity c R a j N (trialLocalizedWave g θ θ' b y) =
      trialEinsteinBiasedTaylorDensity c R a j N
        (fun p d => ∑ e, ∫ k, trialLocalizedColumn g θ θ' d e p k * (cis ⟪b,k⟫_ℝ * y k e)) := by
  have he : DS.translate (-b) (trialLocalizedWave g θ θ' b y) =
      fun p d => ∑ e, ∫ k, trialLocalizedColumn g θ θ' d e p k * (cis ⟪b,k⟫_ℝ * y k e) := by
    funext p d
    simpa only [DS.translate, inner_neg_right, neg_neg, real_inner_comm p b,
      Pi.smul_apply, smul_eq_mul] using trialLocalizedWave_center g θ θ' b p y d
  rw [← he, trialEinsteinBiasedTaylorDensity_translate c a j N (-b) hX hs]

/-- Keep the original center intensity and evaluate the full degree-`j^4`
biased list on the centered Fourier columns. -/
theorem trialEinsteinLocalizedMass_recenter (c : Constants) (g θ θ' : Space3 → ℝ)
    (R a : ℝ) (j : ℕ) (y : Amp) (ρ : Space3 → ℝ)
    (hX : ∀ b, X 2 (trialLocalizedWave g θ θ' b y))
    (hs : ∀ b, Supported R (trialLocalizedWave g θ θ' b y)) :
    trialEinsteinLocalizedMass c R a j ρ (fun b => trialLocalizedWave g θ θ' b y) =
      ∫ b, ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4)
        (fun p d => ∑ e, ∫ k, trialLocalizedColumn g θ θ' d e p k * (cis ⟪b,k⟫_ℝ * y k e)) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun b =>
    congrArg (ρ b * ·) (trialEinsteinLocalizedDensity_recenter c g θ θ' a j _ b y (hX b) (hs b))

end QG.Scalar.Scattering

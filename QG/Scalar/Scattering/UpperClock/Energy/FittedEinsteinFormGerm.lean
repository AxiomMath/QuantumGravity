import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearSupport
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! Restrict the actual Einstein Taylor germ to the real linear combinations
of finitely many screened directions in the Fourier support ball. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Scattering.FittedEinsteinForm
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

abbrev Supported (R : ℝ) (y : Amp) :=
  ∀ᵐ k ∂(volume : Measure Space3), k ∉ closedBall (0 : Space3) R → y k = 0

abbrev remainder (c : Constants) (R : ℝ) :=
  trialEinsteinRemainder c (trialEinsteinStrongShear c) (trialStrongCoordinates R)

private theorem remainder_physical (c : Constants) {R : ℝ} {y : Amp}
    (hy : X 2 y) (hs : Supported R y) :
    remainder c R (coordinates 0 y) =
      (einsteinStationary c).E (trialEinsteinInverse c y) - (pairAmp y y).re := by
  have h₀ := (lower_X (by decide : 0 ≤ 2) hy).1
  dsimp only [remainder, trialEinsteinRemainder]
  rw [trialStrongCoordinates_physical h₀ hy hs, ← (trialEinsteinInverse_coordinates c hy).2]
  rw [trialFreeColumnEnergy_physical (amplitude_norm_of_X hy).1]
  rfl

private def family {n : ℕ} (y : Fin n → Amp) (t : Fin n → ℝ) : Amp :=
  ∑ i, t i • y i

private def coordinateFamily {n : ℕ} (m : ℕ) (y : Fin n → Amp) :
    (Fin n → ℝ) →L[ℝ] TrialColumnSpace :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
    (coordinates m (y i))

private theorem coordinateFamily_apply {n : ℕ} (m : ℕ) (y : Fin n → Amp) (t : Fin n → ℝ) :
    coordinateFamily m y t = ∑ i, t i • coordinates m (y i) := by
  simp [coordinateFamily]

private theorem family_coordinates {n m : ℕ} {y : Fin n → Amp} (hy : ∀ i, X m (y i))
    (t : Fin n → ℝ) : X m (family y t) ∧ coordinates m (family y t) = coordinateFamily m y t := by
  obtain ⟨hX, hc, _⟩ := coordinates_sum Finset.univ (fun i => x_smul (t i) (hy i))
  exact ⟨hX, hc.trans (by simp only [coordinateFamily_apply, coordinates_smul _ (hy _)])⟩

private theorem family_supported {n : ℕ} {R : ℝ} {y : Fin n → Amp}
    (hs : ∀ i, Supported R (y i)) (t : Fin n → ℝ) : Supported R (family y t) := by
  filter_upwards [ae_all_iff.mpr hs] with k hk
  intro hout
  simp [family, Finset.sum_apply, Pi.smul_apply, fun i => hk i hout]

private theorem family_map {n : ℕ} (U : Amp →ₗ[ℝ] Amp) (y : Fin n → Amp) (t : Fin n → ℝ) :
    family (fun i => U (y i)) t = U (family y t) := by
  simp only [family, map_sum, map_smul]

private theorem coordinateFamily_single {n : ℕ} (m : ℕ) (y : Fin n → Amp) (i : Fin n) :
    coordinateFamily m y (Pi.single i 1) = coordinates m (y i) := by
  rw [coordinateFamily_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- An action on physical amplitudes preserving the two-derivative space,
Fourier support, and the Einstein inverse energy germ also preserves each
of the mixed Taylor forms evaluated on those amplitudes. -/
theorem differentiated_invariant (c : Constants) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (U : Amp →ₗ[ℝ] Amp)
    (hX : ∀ {y}, X 2 y → X 2 (U y))
    (hS : ∀ {y}, Supported R y → Supported R (U y))
    (hInv : ∀ {y}, X 2 y →
      trialEinsteinInverse c (U y) =ᵐ[volume] U (trialEinsteinInverse c y))
    (hE : ∀ z, SmoothEnergy z → inBall r z →
      (einsteinStationary c).E (U z) = (einsteinStationary c).E z)
    (hFree : ∀ {y}, X 2 y → (pairAmp (U y) (U y)).re = (pairAmp y y).re)
    {n : ℕ} (y : Fin n → Amp) (hy : ∀ i, X 2 (y i)) (hs : ∀ i, Supported R (y i)) :
    (trialDifferentiatedTerm (remainder c R) n).form (fun i => coordinates 0 (U (y i))) =
      (trialDifferentiatedTerm (remainder c R) n).form (fun i => coordinates 0 (y i)) := by
  let L := coordinateFamily 0 y
  let M := coordinateFamily 0 (fun i => U (y i))
  have hBall := trialEinsteinInverse_eventually_inBall c hr (coordinateFamily 2 y) (family y)
    (Eventually.of_forall (family_coordinates hy))
  have hGerm : remainder c R ∘ M =ᶠ[𝓝 0] remainder c R ∘ L := by
    filter_upwards [hBall] with t hb
    let z := family y t
    have hz : X 2 z := (family_coordinates hy t).1
    have hsz : Supported R z := family_supported hs t
    have hL : L t = coordinates 0 z :=
      (family_coordinates (fun i => (lower_X (by decide : 0 ≤ 2) (hy i)).1) t).2.symm
    have hM : M t = coordinates 0 (U z) := by
      refine ((family_coordinates (fun i => (lower_X (by decide : 0 ≤ 2) (hX (hy i))).1) t).2.symm).trans ?_
      rw [family_map]
    have hSmooth : SmoothEnergy (trialEinsteinInverse c z) :=
      trialEinsteinInverse_smoothEnergy c hR hz <|
        hsz.mono fun k hk h => hk (fun hmem => (not_le_of_gt h) (mem_closedBall_zero_iff.mp hmem))
    have hEq := Canonical.SmallBranch.coordinates_congr
      (trialEinsteinInverse_coordinates c (hX hz)).1 (hX hb.1) (hInv hz)
    have hEnergy : (einsteinStationary c).E (trialEinsteinInverse c (U z)) =
        (einsteinStationary c).E (trialEinsteinInverse c z) :=
      (congrArg (einsteinStationary c).e hEq).trans (hE _ hSmooth hb)
    change remainder c R (M t) = remainder c R (L t)
    rw [hM, hL, remainder_physical c (hX hz) (hS hsz), remainder_physical c hz hsz,
      hEnergy, hFree hz]
  have ha := trialEinsteinRemainder_analytic c (trialEinsteinStrongShear c) (trialStrongCoordinates R)
  let v : Fin n → Fin n → ℝ := fun i => Pi.single i 1
  have hTaylor :
      (trialDifferentiatedTerm (remainder c R) n).form (fun i => M (v i)) =
        (trialDifferentiatedTerm (remainder c R) n).form (fun i => L (v i)) := by
    rw [trialDifferentiatedTerm_comp ha L hGerm, trialDifferentiatedTerm_comp ha M EventuallyEq.rfl]
  have hLv : (fun i => L (v i)) = fun i => coordinates 0 (y i) :=
    funext (coordinateFamily_single 0 y)
  have hMv : (fun i => M (v i)) = fun i => coordinates 0 (U (y i)) :=
    funext (coordinateFamily_single 0 (fun i => U (y i)))
  let A : TrialTaylorForm n := (trialDifferentiatedTerm (remainder c R) n).form
  exact (congrArg A hMv).symm.trans (hTaylor.trans (congrArg A hLv))

end QG.Scalar.Scattering.FittedEinsteinForm

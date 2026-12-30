import QG.Scalar.Fields.Newton.Angular.HighTrialEstimate
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! The finite-row derivative in the actual closing tests. For an
energy input without a physical label, all variations of the test
stay outside the domain of the Wick evaluation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Canonical Canonical.RadialDelay Canonical.BH.RegularFlow
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Geometry (x_zero xNorm_zero coordinates_add coordinates_smul x_add x_smul)
open private amplitude_ae X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {k : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a k} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The Wick and Gram entries vanish together. The selected saturation
polynomial has zero constant term. -/
theorem high_signed_not_amplitude {L : ℝ} (hL : 0 < L) (i : ℕ) {f : Amp} (hf : ¬Amplitude f) :
    newtonSignedValue d P f L i = 0 := by
  have hs : 0 < L / scale i := div_pos hL (by unfold scale; positivity)
  have hShell : ¬Amplitude (newtonShellLabel f L (scale i)) := by
    intro h
    have h' := line_valid h (L / scale i)⁻¹
    rw [newtonShellLabel, inv_smul_smul₀ hs.ne'] at h'
    have hBack := dilate_valid (inv_pos.mpr hs) h'
    have hInv := dilate_inverse (inv_pos.mpr hs) f
    rw [inv_inv] at hInv
    rw [hInv] at hBack
    exact hf hBack
  have hWick (q : ℝ) : newtonDyadWick d a (fun j => b j) ℓ f L i q = 0 := by
    unfold newtonDyadWick newtonWickValues
    exact dite_eq_right (fun h => hShell h.2.2)
  rw [newtonSignedValue, newtonDyadValue]
  split
  · simp [newtonGramTerm,newtonGramSoftValue,newtonOrderedCopyValue,
      newtonBiasedCopyValue,newtonCopyValue,hWick,TrialOrderedGramStageData.saturation_zero]
  · rfl

/-- Pass from the strong phase derivative to the energy-coordinate
directions, with no pointwise choice of representatives at zero momentum. -/
theorem high_physical_slope {V : E → ℝ} {F : Amp → ℝ} (hV : NewtonKernelPair V)
    (hValue : ∀ {f : Amp}, Amplitude f → ∀ hy : X 2 (toEnergy c f),
      V (trialStrongPoint hy) = F f)
    {y g : Amp} (hy : X 2 y) (hf : Amplitude (toAmp c y)) (hg : X 2 g)
    (hGradient : newtonPoint g = newtonGradient V (newtonPoint y))
    {u : Amp} (hu : X 2 u) (ht : Amplitude (toAmp c u)) :
    HasDerivAt (fun r : ℝ => F (toAmp c (y + r • u))) (2 * (pairAmp g u).re) 0 := by
  have hd := hV (newtonPoint y)
  rw [← hGradient,newton_point_eq hg] at hd
  let v := trialStrongPoint hu
  have hLine : HasDerivAt (fun r : ℝ => newtonPoint y + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (newtonPoint y)
  have h : HasDerivAt (fun r : ℝ => V (newtonPoint y + r • v))
      (trialWeakPhasePair (trialStrongPoint hg) (trialStrongPoint hu)) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hLine (by simp)
  rw [trialWeakPhasePair_physical] at h
  apply h.congr_of_eventuallyEq
  refine Eventually.of_forall fun r => ?_
  have hSum : toAmp c (y + r • u) = toAmp c y + r • toAmp c u := by
    funext k
    simp only [toAmp,weightedAmp,Pi.add_apply,Pi.smul_apply,smul_add]
    rw [smul_comm]
  have hw : Amplitude (toAmp c (y + r • u)) := hSum.symm ▸ amplitude_add hf (line_valid ht r)
  have hX := x_add hy (x_smul r hu)
  have hRound := toEnergy_toAmp c (y + r • u)
  have hY := X_ae hX hRound.symm
  have hPoint : trialStrongPoint hY = newtonPoint y + r • v := by
    rw [newton_point_eq hy]
    apply Subtype.ext
    exact (SmallBranch.coordinates_congr hY hX hRound).trans
      ((coordinates_add hy (x_smul r hu)).trans (congrArg (coordinates 2 y + ·) (coordinates_smul r hu)))
  exact (hValue hw hY).symm.trans (congrArg V hPoint)

/-- The whole quadratic estimate on a single signed row, in the
directions used by BroadTrialGradient, for arbitrary smooth energy input. -/
theorem high_trial_slope (hP : P.controls) (hC₀ : 0 < C₀)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    (hWidth : Tendsto ℓ atTop atTop)
    (hScale : ∀ᶠ j : ℕ in atTop, (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 ≤ ℓ j)
    (hAngular : HighTrialAngular d P) {m : ℕ} (hm : 6 ≤ m) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ}, 0 < L →
      1 ≤ L / scale i → ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ δ →
      ∃ g : Amp, SmoothEnergy g ∧ xNorm m g ≤ D * xNorm m y ^ 2 ∧
        ∀ v : Amp, Amplitude v → (∀ p, Amplitude (weightAmp (labelWeight p) v)) →
          HasDerivAt (fun r : ℝ => newtonSignedValue d P (toAmp c (y + r • toEnergy c v)) L i)
            (2 * (pairAmp g (toEnergy c v)).re) 0 := by
  obtain ⟨δ,D,hδ,hD,hRows⟩ :=
    high_trial_estimate d P hP hC₀ hRadius hWidth hScale hAngular hm
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [hRows] with i hRow
  intro L hL hs y hy hSmall
  by_cases hf : Amplitude (toAmp c y)
  · obtain ⟨hPrice,hValue,hEstimate⟩ := hRow hL hs
    obtain ⟨R,hR,hEq,hTwo⟩ := high_row_scale (by omega : 2 ≤ m) hy
    obtain ⟨g,hg,hRep,_,hTop,_⟩ := (hEstimate hy hSmall hR hEq hTwo).1
    refine ⟨g,hg,hTop,?_⟩
    intro v hv hw
    exact high_physical_slope (c := c) (F := fun f => newtonSignedValue d P f L i)
      hPrice.1 hValue (hy 2) hf (hg 2) hRep (newton_energy_label c 2 hv (hw 3)).1
      (amplitude_ae hv (toAmp_toEnergy c v).symm)
  refine ⟨0,x_zero,by rw [xNorm_zero]; positivity,?_⟩
  intro v hv _
  have hV := amplitude_ae hv (toAmp_toEnergy c v).symm
  have hZero (r : ℝ) : newtonSignedValue d P (toAmp c (y + r • toEnergy c v)) L i = 0 := by
    apply high_signed_not_amplitude d P hL i
    intro h
    have hEq : toAmp c (y + r • toEnergy c v) = toAmp c y + r • toAmp c (toEnergy c v) := by
      funext k
      simp only [toAmp,weightedAmp,Pi.add_apply,Pi.smul_apply,smul_add]
      rw [smul_comm]
    rw [hEq] at h
    exact hf (by simpa only [add_sub_cancel_right] using amplitude_sub h (line_valid hV r))
  simp only [hZero,show pairAmp 0 (toEnergy c v) = 0 by simp [pairAmp],Complex.zero_re,mul_zero]
  exact hasDerivAt_const _ _

end QG.Scalar.Fields

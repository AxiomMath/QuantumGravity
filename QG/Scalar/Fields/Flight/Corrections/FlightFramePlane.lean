import QG.Scalar.Fields.Flight.Corrections.FlightFrameCut
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Flow.Duhamel

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry

set_option autoImplicit false

open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_plane (c : Constants) {l : ℝ} (hl : 1 ≤ l) :
    let cut := fun z : Amp => toEnergy c ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator z)
    (∀ {z : Amp}, Amplitude z → SmoothEnergy (cut z) ∧
      normAmp (cut z) ≤ Real.sqrt c.hbar * l^2 * normAmp z) ∧
    ∀ m, ∃ P : amplitudeSpace →L[ℝ] Phase,
      ∀ {z : Amp} (hz : Amplitude z), P (amplitudePoint hz) = coordinates m (cut z) := by

  intro cut
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let w (m : ℕ) : Space3 → ℝ :=
    S.indicator fun k => bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
  let B (m : ℕ) : ℝ := Real.sqrt (1 + (l^4)^2) ^ m * (Real.sqrt c.hbar * l^2)
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hw (m : ℕ) : Measurable (w m) := by
    apply Measurable.indicator _ hS
    unfold bracket
    fun_prop
  have hB (m : ℕ) : 0 ≤ B m := by dsimp only [B]; positivity
  have hBound (m : ℕ) (k : Space3) : |w m k| ≤ B m := by
    change |S.indicator (fun p => bracket p ^ m * Real.sqrt (c.hbar * ‖p‖)) k| ≤ B m
    by_cases hk : k ∈ S
    · have hk' : ‖k‖ ≤ l^4 := hk.2
      have hBracket : bracket k ≤ Real.sqrt (1 + (l^4)^2) :=
        Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hk' 2) 1)
      have hRoot : Real.sqrt (c.hbar * ‖k‖) ≤ Real.sqrt c.hbar * l^2 := by
        calc
          _ ≤ Real.sqrt (c.hbar * l^4) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk' c.quantum.le)
          _ = _ := by
            rw [Real.sqrt_mul c.quantum.le, show l ^ 4 = (l ^ 2) ^ 2 by ring,
              Real.sqrt_sq (pow_nonneg (zero_le_one.trans hl) _)]
      rw [indicator_of_mem hk, abs_of_nonneg (by unfold bracket; positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m) hRoot
        (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
    · simpa only [indicator_of_notMem hk, abs_zero] using hB m
  have hWeighted (m : ℕ) (z : Amp) : xWeight m (cut z) = weightedAmp z (w m) := by
    funext k
    change bracket k ^ m • (Real.sqrt (c.hbar * ‖k‖) • S.indicator z k) = w m k • z k
    by_cases hk : k ∈ S <;> simp [w, hk, smul_smul]
  have hZero (z : Amp) : xWeight 0 z = z := by
    funext k
    simp [xWeight, weightedAmp]
  have hCutWeight (z : Amp) : cut z = weightedAmp z (w 0) := by
    rw [← hWeighted, hZero]
  have hOrder {z : Amp} (hz : Amplitude z) (m : ℕ) :
      X m (cut z) ∧ xNorm m (cut z) ≤ B m * normAmp z := by
    rw [X, xNorm, hWeighted]
    exact ⟨weighted_amp_of_bound hz (hw m) (hB m) (hBound m),
      normAmp_weighted_le hz (hw m) (hB m) (hBound m)⟩
  have hSmooth {z : Amp} (hz : Amplitude z) : SmoothEnergy (cut z) :=
    fun m => (hOrder hz m).1
  refine ⟨fun {z} hz => ⟨hSmooth hz, ?_⟩, ?_⟩
  · simpa only [xNorm, hZero, B, pow_zero, one_mul] using (hOrder hz 0).2
  intro m
  have hCutCongr {x y : Amp} (he : x =ᵐ[volume] y) : cut x =ᵐ[volume] cut y := by
    rw [hCutWeight x, hCutWeight y]
    exact he.mono fun k hk => congrArg (w 0 k • ·) hk
  have hCutAdd (x y : Amp) : cut (x+y) = cut x + cut y := by
    simp only [hCutWeight]
    funext k
    exact smul_add (w 0 k) (x k) (y k)
  have hCutSmul (a : ℝ) (x : Amp) : cut (a • x) = a • cut x := by
    simp only [hCutWeight]
    funext k
    exact smul_comm (w 0 k) a (x k)
  let repr (u : amplitudeSpace) : Amp := frameRep (u : RealFrameAmbient)
  have hRep (u : amplitudeSpace) : Amplitude (repr u) :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp
      (u : RealFrameAmbient), u.2⟩
  have hNorm (u : amplitudeSpace) : normAmp (repr u) = ‖u‖ := by
    rw [← ampLp_norm (hRep u)]
    exact congrArg norm (frameRep_ext (frameRep_ampLp (hRep u)))
  let A : amplitudeSpace →ₗ[ℝ] Phase :=
    { toFun := fun u => coordinates m (cut (repr u))
      map_add' := fun u v => by
        have he : repr (u+v) =ᵐ[volume] repr u + repr v := frameRep_add _ _
        change coordinates m (cut (repr (u+v))) =
          coordinates m (cut (repr u)) + coordinates m (cut (repr v))
        calc
          _ = coordinates m (cut (repr u + repr v)) :=
            QG.Canonical.SmallBranch.coordinates_congr (hSmooth (hRep (u+v)) m)
              (hSmooth (amplitude_add (hRep u) (hRep v)) m) (hCutCongr he)
          _ = _ := by rw [hCutAdd, coordinates_add (hSmooth (hRep u) m) (hSmooth (hRep v) m)]
      map_smul' := fun a u => by
        have he : repr (a • u) =ᵐ[volume] a • repr u := by
          change frameRep ((a : ℂ) • (u : RealFrameAmbient)) =ᵐ[volume] a • repr u
          filter_upwards [frameRep_smul (a : ℂ) (u : RealFrameAmbient)] with k hk
          exact hk.trans (Complex.coe_smul a (repr u k))
        have hReal : Amplitude (a • repr u) := by
          simpa only [Complex.coe_smul] using amplitude_smul (a : ℂ) (hRep u)
        change coordinates m (cut (repr (a • u))) = a • coordinates m (cut (repr u))
        calc
          _ = coordinates m (cut (a • repr u)) :=
            QG.Canonical.SmallBranch.coordinates_congr (hSmooth (hRep (a • u)) m)
              (hSmooth hReal m) (hCutCongr he)
          _ = _ := by rw [hCutSmul, coordinates_smul a (hSmooth (hRep u) m)] }
  let P := A.mkContinuous (B m) (fun u => by
    change ‖coordinates m (cut (repr u))‖ ≤ B m * ‖u‖
    rw [← hNorm u]
    exact (coordinates_norm_le_xNorm (hSmooth (hRep u) m)).trans (hOrder (hRep u) m).2)
  refine ⟨P, fun {z} hz => ?_⟩
  change coordinates m (cut (repr (amplitudePoint hz))) = coordinates m (cut z)
  exact QG.Canonical.SmallBranch.coordinates_congr
    (hSmooth (hRep (amplitudePoint hz)) m) (hSmooth hz m) (hCutCongr (frameRep_ampLp hz))

end QG.Scalar.Fields

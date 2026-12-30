import QG.Scalar.Fields.Slices.SliceProbeWeight
import QG.Scalar.Fields.Slices.Source

/-! The zeroth probe weight controls the ordinary physical amplitude
curve, and the complete source vanishes near each endpoint of its wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The coordinate projections of the ordinary physical amplitude. -/
def ampCoordinates : RealFrameAmbient →L[ℝ] Phase :=
  ContinuousLinearMap.pi (fun i : Component =>
    ((PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).compLpL 2
      (volume : Measure Space3)).restrictScalars ℝ)

theorem ampCoordinates_apply_ae (u : RealFrameAmbient) (i : Component) :
    ⇑(ampCoordinates u i) =ᵐ[volume] fun k => frameRep u k i :=
  (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).coeFn_compLpL u

private theorem xWeight_zero (f : Amp) : xWeight 0 f = f := by
  funext k
  simp [xWeight, weightedAmp]

theorem ampCoordinates_apply {f : Amp} (hf : Amplitude f) :
    ampCoordinates (ampLp f) = coordinates 0 f := by
  funext i
  have hx : X 0 f := by rw [X, xWeight_zero]; exact hf
  have hi : ⇑(coordinates 0 f i) =ᵐ[volume] fun k => f k i := by
    rw [coordinates, dite_eq_left (hx.1 i)]
    exact (hx.1 i).coeFn_toLp.trans (Eventually.of_forall fun k =>
      congrFun (congrFun (xWeight_zero f) k) i)
  let L := PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (ampLp f), frameRep_ampLp hf, hi] with k hL hF hiK
  exact hL.trans ((congrFun hF i).trans hiK.symm)

private def removeProbeZero (c : Constants) (k : Space3) : ℝ :=
  (1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹)⁻¹

private theorem removeProbeZero_measurable (c : Constants) : Measurable (removeProbeZero c) := by
  unfold removeProbeZero
  fun_prop

private theorem removeProbeZero_bound (c : Constants) (k : Space3) :
    |removeProbeZero c k| ≤ (1 : ℝ) * bracket k ^ 0 := by
  have hp : 0 ≤ (Real.sqrt (c.hbar * ‖k‖))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [pow_zero, mul_one, removeProbeZero, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right hp)

private theorem weightedAmp_probe_zero (c : Constants) (f : Amp) :
    weightedAmp (probeWeight c 0 f) (removeProbeZero c) = f := by
  have hp (k : Space3) : 0 < 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹ :=
    add_pos_of_pos_of_nonneg zero_lt_one (inv_nonneg.mpr (Real.sqrt_nonneg _))
  funext k
  simp only [weightedAmp, probeWeight, removeProbeZero, pow_zero, one_mul, smul_smul,
    inv_mul_cancel₀ (hp k).ne', one_smul]

/-- Smoothness in the zeroth probe weight implies smoothness in the
ordinary positive-frequency amplitude norm. -/
theorem ampLp_contDiff_of_probe_zero {c : Constants} {f : ℝ → Amp}
    (hf : ∀ t, Amplitude (probeWeight c 0 (f t)))
    (h : ContDiff ℝ ∞ (fun t => ampLp (probeWeight c 0 (f t)))) :
    ContDiff ℝ ∞ (fun t => ampLp (f t)) := by
  let v (t : ℝ) := probeWeight c 0 (f t)
  have hX (t : ℝ) : X 0 (v t) := by rw [X, xWeight_zero]; exact hf t
  have he : coordinates 0 ∘ v = ampCoordinates ∘ (fun t => ampLp (probeWeight c 0 (f t))) :=
    funext fun t => (ampCoordinates_apply (hf t)).symm
  have hv : ContDiff ℝ ∞ (coordinates 0 ∘ v) := he.symm ▸ ampCoordinates.contDiff.comp h
  have hw := ampLp_weighted_contDiffOn (I := univ) (fun t _ => hX t) hv.contDiffOn
    (removeProbeZero_measurable c) (removeProbeZero_bound c)
  apply contDiffOn_univ.mp
  exact hw.congr fun t _ => congrArg ampLp (weightedAmp_probe_zero c (f t)).symm

/-- The compact representative vanishes in a neighborhood of each endpoint,
for either orientation of the signed wait. -/
theorem compactSlice_zero_near_endpoints {d : History} {i : ℕ}
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ (interior d i) J)
    {f : ℝ → Amp} (hz : ∀ t ∉ Prod.fst '' locus J, f t = 0) :
    f =ᶠ[𝓝 0] (fun _ => 0) ∧ f =ᶠ[𝓝 (waitTime d i)] (fun _ => 0) := by
  let K := Prod.fst '' locus J
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_fst
  have hKI : K ⊆ interior d i := hJ.2.2.2.1
  have hzN (t : ℝ) (ht : t ∉ interior d i) : f =ᶠ[𝓝 t] (fun _ => 0) := by
    have htK : t ∈ Kᶜ := fun h => ht (hKI h)
    have hN : ∀ᶠ s in 𝓝 t, s ∉ K := hK.isClosed.isOpen_compl.mem_nhds htK
    exact hN.mono hz
  exact ⟨hzN 0 left_notMem_uIoo, hzN (waitTime d i) right_notMem_uIoo⟩

end QG.Scalar.Fields

import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedEvolution

/-! First-label norm growth and strong differentiation along solved Newton trajectories. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Geometry.Dirichlet
open private first_weight_toAmp from QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery
open private ampLp_real_smul pointMul_real_smul from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The first-label bound grows at most linearly in either time direction.
The coefficient is uniform over the gradient class, and the physical
amplitude has a strong first-label derivative at interior times. -/
theorem newton_first_motion (c : Constants) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ {ρ T R : ℝ} {grad : Amp → Amp} {x : Amp} {y : ℝ → Amp},
      0 ≤ T → Amplitude x → Amplitude (weightAmp (labelWeight 1) x) →
      normAmp (weightAmp (labelWeight 1) x) ≤ R → X 2 (toEnergy c x) →
      solves ρ grad (toEnergy c x) y T →
      (∀ t, |t| ≤ T → X 2 (grad (y t)) ∧ xNorm 2 (grad (y t)) ≤ B ∧
        ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad (y t))) ≤
          B * Real.sqrt u) →
      ∀ t, |t| < T → Amplitude (toAmp c (y t)) ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) (toAmp c (y t)))) ∧
        normAmp (weightAmp (labelWeight 1) (toAmp c (y t))) ≤ R + M * |t| ∧
        ∀ L : ℝ, HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • toAmp c (y s))))
          (ampLp (weightAmp (labelWeight 1) (L • toAmp c (vectorField (grad (y t)))))) t := by
  obtain ⟨M, hM, hUniform⟩ := newton_weighted_velocity c hB
  refine ⟨M, hM, ?_⟩
  intro ρ T R grad x y hT _ hxFirst hxR _ hSolve hGrad
  let w := newtonFirstWeight c
  let v (t : ℝ) := vectorField (grad (y t))
  have hw := newtonFirstWeight_measurable c
  have hw₀ := newtonFirstWeight_nonneg c
  have hSmooth (t : ℝ) (ht : |t| ≤ T) : SmoothEnergy (y t) :=
    (hSolve.2 t (abs_le.mp ht)).2.1
  have hy (t : ℝ) (ht : |t| ≤ T) : X 0 (y t) := hSmooth t ht 0
  have hv (t : ℝ) (ht : |t| ≤ T) : X 0 (v t) := vectorField_X0 (hGrad t ht).1
  have hd (t : ℝ) (ht : |t| ≤ T) :
      HasDerivAt (fun s => Canonical.BH.RegularFlow.coordinates 0 (y s))
        (Canonical.BH.RegularFlow.coordinates 0 (v t)) t :=
    solves_coordinates_hasDerivAt hSolve 0 t (abs_le.mp ht)
  have hVel (ε : ℝ) (hε : 0 < ε) : ∃ K ≥ (0 : ℝ), ∀ s, |s| ≤ T →
      Amplitude (weightAmp w (v s)) ∧ normAmp (weightAmp w (v s)) ≤ M ∧
        normAmp (weightAmp (fun k => w k - min K (w k)) (v s)) ≤ ε := by
    obtain ⟨K, hK, h⟩ := hUniform ε hε
    exact ⟨K, hK, fun s hs => h (hGrad s hs).1 (hGrad s hs).2.1 (hGrad s hs).2.2⟩
  obtain ⟨_, _, hBound⟩ := hVel 1 zero_lt_one
  have hb (s : ℝ) (hs : |s| ≤ T) :
      Amplitude (weightAmp w (v s)) ∧ normAmp (weightAmp w (v s)) ≤ M :=
    ⟨(hBound s hs).1, (hBound s hs).2.1⟩
  have hTail (ε : ℝ) (hε : 0 < ε) : ∃ K ≥ (0 : ℝ), ∀ s, |s| ≤ T →
      normAmp (weightAmp (fun k => w k - min K (w k)) (v s)) ≤ ε := by
    obtain ⟨K, hK, h⟩ := hVel ε hε
    exact ⟨K, hK, fun s hs => (h s hs).2.2⟩
  have hInitialAE : weightAmp w (y 0) =ᵐ[volume] weightAmp (labelWeight 1) x := by
    rw [show w = newtonFirstWeight c from rfl, ← first_weight_toAmp]
    filter_upwards [hSolve.1, (volume : Measure Space3).ae_ne (0 : Space3)] with k hk hne
    have hRoot := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hne))
    simp only [weightAmp, toAmp, toEnergy, weightedAmp, hk, smul_smul,
      inv_mul_cancel₀ hRoot.ne', one_smul]
  have hInitial : Amplitude (weightAmp w (y 0)) := by
    refine ⟨fun i => (hxFirst.1 i).ae_eq (hInitialAE.symm.fun_comp fun z => z i), ?_⟩
    filter_upwards [hxFirst.2, hInitialAE] with k hk he
    rwa [he]
  have hInitialNorm : normAmp (weightAmp w (y 0)) ≤ R := by
    simpa only [normAmp, realFrame_pair_congr hInitialAE hInitialAE] using hxR
  have hF (s : ℝ) (hs : |s| ≤ T) :
      Amplitude (weightAmp w (y s)) ∧ normAmp (weightAmp w (y s)) ≤ R + M * |s| := by
    obtain ⟨hAmp, hNorm⟩ := newton_weighted_increments hw hw₀ hM hy hv hd hb s hs 0 (by simpa)
    have hEq : weightAmp w (y s) = weightAmp w (y s - y 0) + weightAmp w (y 0) := by
      rw [weightAmp_sub, sub_add_cancel]
    rw [hEq]
    refine ⟨amplitude_add hAmp hInitial, ?_⟩
    rw [← ampLp_norm (amplitude_add hAmp hInitial), ampLp_add hAmp hInitial]
    refine (norm_add_le _ _).trans ?_
    rw [ampLp_norm hAmp, ampLp_norm hInitial, add_comm R]
    exact add_le_add (by simpa only [sub_zero] using hNorm) hInitialNorm
  intro t ht
  obtain ⟨hAmp, hLabels⟩ := newton_label_recovery c (hSmooth t ht.le) (hF t ht.le).1
  refine ⟨hAmp, hLabels, ?_, ?_⟩
  · rw [first_weight_toAmp]
    exact (hF t ht.le).2
  intro L
  have hScaled (f : Amp) (hf : Amplitude (weightAmp w f)) :
      ampLp (weightAmp (labelWeight 1) (L • toAmp c f)) = L • ampLp (weightAmp w f) := by
    have hComm : weightAmp (labelWeight 1) (L • toAmp c f) = L • weightAmp w f := by
      rw [show w = newtonFirstWeight c from rfl, ← first_weight_toAmp]
      exact pointMul_real_smul (fun k => (labelWeight 1 k : ℂ)) L (toAmp c f)
    rw [hComm, ampLp_real_smul L hf]
  have hOpen : IsOpen {s : ℝ | |s| < T} := isOpen_lt continuous_abs continuous_const
  have hNear : ∀ᶠ s : ℝ in 𝓝 t, |s| < T := hOpen.mem_nhds ht
  have hDer := newton_weighted_evolution hw hw₀ hM hy hv hd hb hInitial hTail t ht
  rw [hScaled (v t) (hb t ht.le).1]
  exact (hDer.const_smul L).congr_of_eventuallyEq (hNear.mono fun s hs => hScaled (y s) (hF s hs.le).1)

end QG.Scalar.Laboratory

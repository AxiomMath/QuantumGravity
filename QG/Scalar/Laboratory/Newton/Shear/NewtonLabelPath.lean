import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonFirstMotion
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Choose an actual label representative through the entrance and both
endpoints, preserving the weighted derivative in the displacement space. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private first_weight_toAmp from QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem first_label_congr {f g : Amp} (he : f =ᵐ[volume] g)
    (hg : Amplitude (weightAmp (labelWeight 1) g)) :
    ampLp (weightAmp (labelWeight 1) f) = ampLp (weightAmp (labelWeight 1) g) := by
  have hw : weightAmp (labelWeight 1) f =ᵐ[volume] weightAmp (labelWeight 1) g :=
    he.mono fun k hk => by simp only [weightAmp,hk]
  exact ampLp_congr ((amplitude_congr hw).mpr hg) hg hw

/-- The bound precedes the choice of scale, initial representative and
time margin. The velocity may use any representative of the actual
Hamiltonian vector field, in particular the signed near sum. -/
theorem newton_label_path (c : Constants) (m : ℕ) {A B R τ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (hτ : 0 ≤ τ) :
    ∃ D > (0:ℝ), ∀ {ρ T : ℝ} {grad : Amp → Amp} {x : Amp} {y : ℝ → Amp},
      τ < T → Amplitude x → Amplitude (weightAmp (labelWeight 1) x) →
      normAmp (weightAmp (labelWeight 1) x) ≤ R → X 2 (toEnergy c x) →
      solves ρ grad (toEnergy c x) y T →
      (∀ t, |t| ≤ T → X 2 (grad (y t)) ∧ xNorm 2 (grad (y t)) ≤ B ∧
        ∀ u ∈ Ioc (0:ℝ) 1, normAmp ((Metric.ball (0:Space3) u).indicator (grad (y t))) ≤
          B * Real.sqrt u) →
      (∀ t, |t| ≤ τ → xNorm m (y t) ≤ A) →
      ∃ f : ℝ → Amp, f 0 = x ∧ (∀ s, Amplitude (f s)) ∧
        (∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) ∧
        ∀ t, |t| ≤ τ → (∀ j, Amplitude (weightAmp (labelWeight j) (f t))) ∧
          normAmp (weightAmp (labelWeight m) (f t)) ≤ D ∧ toEnergy c (f t) =ᵐ[volume] y t ∧
          ∀ L : ℝ, ∀ v : Amp, v =ᵐ[volume] L • toAmp c (vectorField (grad (y t))) →
            HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
              (ampLp (weightAmp (labelWeight 1) v)) t := by
  obtain ⟨M,hM,run⟩ := newton_first_motion c hB
  obtain ⟨_,_,tails⟩ := newton_weighted_velocity c hB
  obtain ⟨_,_,vel⟩ := tails 1 zero_lt_one
  let D := (2:ℝ)^m * (R + M*τ) + 2^(m+1) / Real.sqrt c.hbar * A
  refine ⟨D,by unfold D; positivity,?_⟩
  intro ρ T grad x y hT hx hw hN hy sol hGrad high
  have path := run (hτ.trans hT.le) hx hw hN hy sol hGrad
  let g (s : ℝ) := toAmp c (y s)
  let f (s : ℝ) := if s = 0 then x else if |s| < T then g s else x
  have he (s : ℝ) (hs : |s| < T) : f s =ᵐ[volume] g s := by
    by_cases hz : s = 0
    · subst s
      rw [show f 0 = x by simp [f]]
      exact (toAmp_toEnergy c x).symm.trans
        (sol.1.symm.mono fun k hk => by simp only [g,toAmp,weightedAmp,hk])
    · rw [show f s = g s by simp [f,hz,hs]]
  have hew (s : ℝ) (hs : |s| < T) (j : ℕ) :
      weightAmp (labelWeight j) (f s) =ᵐ[volume] weightAmp (labelWeight j) (g s) :=
    (he s hs).mono fun k hk => by simp only [weightAmp,hk]
  have valid (s : ℝ) : Amplitude (f s) ∧ Amplitude (weightAmp (labelWeight 1) (f s)) := by
    by_cases hs : |s| < T
    · exact ⟨(amplitude_congr (he s hs)).mpr (path s hs).1,
        (amplitude_congr (hew s hs 1)).mpr ((path s hs).2.1 1)⟩
    · simpa only [f,ite_eq_right hs,ite_self] using
        (show Amplitude x ∧ Amplitude (weightAmp (labelWeight 1) x) from ⟨hx,hw⟩)
  refine ⟨f,by simp [f],fun s => (valid s).1,fun s => (valid s).2,?_⟩
  intro t ht
  have ht' := ht.trans_lt hT
  obtain ⟨_,hAll,hSize,hd⟩ := path t ht'
  have w (j : ℕ) := (amplitude_congr (hew t ht' j)).mpr (hAll j)
  have hE : toEnergy c (f t) =ᵐ[volume] y t :=
    EventuallyEq.trans (g := toEnergy c (g t))
      ((he t ht').mono fun k hk => by simp only [toEnergy,weightedAmp,hk]) (toEnergy_toAmp c _)
  refine ⟨w,?_,hE,?_⟩
  · have h₀ := (newton_lower_label (by decide : 0 ≤ 1) (valid t).1 (w 1)).2
    rw [normAmp_congr (hew t ht' 1)] at h₀
    exact (newton_label_norm_le_of_energy c m (w 0) (w m)
      (newton_energy_label c m (valid t).1 (w _)).1).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          (h₀.trans (hSize.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hM))))
          (by positivity)) (mul_le_mul_of_nonneg_left
            ((xNorm_eq_of_ae m hE).trans_le (high t ht)) (by positivity)))
  intro L v hv
  have hvw : Amplitude (weightAmp (labelWeight 1) (L • toAmp c (vectorField (grad (y t))))) := by
    rw [weightAmp_real_smul,first_weight_toAmp]
    obtain ⟨hg,hgB,hgU⟩ := hGrad t ht'.le
    exact line_valid (vel hg hgB hgU).1 L
  rw [first_label_congr hv hvw]
  apply (hd L).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt_const ht'] with s hs
  apply first_label_congr ((he s hs).const_smul L)
  rw [weightAmp_real_smul]
  exact line_valid ((path s hs).2.1 1) L

end QG.Scalar.Laboratory

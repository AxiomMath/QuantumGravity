import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

/-! The bilinear estimate after summation over any finite set of radii.
At strength at most the inverse square root of the stage the speed is
small relative to the undifferentiated input. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

open private normAmp_finset_le from QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed

theorem middle_polar_sum (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) (hL : 1 ≤ L)
      {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight m) f) → Amplitude (weightAmp (labelWeight 2) g) →
      normAmp (weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg)) ≤
        (L * ε * Real.sqrt (1+(W.stage (L^5) : ℝ))) *
          normAmp (weightAmp (labelWeight m) f) * normAmp (weightAmp (labelWeight 2) g) := by
  obtain ⟨K,hK,shell⟩ := middle_polar C w m
  let δ := ε / (1+K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hSmall : K*δ ≤ ε := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))
  filter_upwards [middle_dyadic_price hw (125+m) hδ] with L hPrice
  intro I hL f g hf hg hfW hgW
  let v (i : ℕ) := weightAmp (labelWeight m) (middlePolar C w i hL hf hg)
  let a (i : ℕ) := wickVertexDyadicStageLength (w.J i)^(125+m) *
    min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L)
  let F := normAmp (weightAmp (labelWeight m) f)
  let G := normAmp (weightAmp (labelWeight 2) g)
  let S := Real.sqrt (1+(W.stage (L^5) : ℝ))
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hEach (i : ℕ) : Amplitude (v i) ∧ normAmp (v i) ≤ K*L*F*G*a i := by
    obtain ⟨hi,hvi⟩ := shell hL i hf hg hfW hgW
    exact ⟨hi,hvi.trans_eq (by dsimp only [a,F,G]; ac_rfl)⟩
  have hSum : weightAmp (labelWeight m) (middlePolarSpeed C w I hL hf hg) = ∑ i ∈ I, v i := by
    funext k
    simp only [v,middlePolarSpeed,weightAmp,Finset.sum_apply,Finset.smul_sum]
  rw [hSum]
  calc
    _ ≤ ∑ i ∈ I, normAmp (v i) := normAmp_finset_le I v (fun i _ => (hEach i).1)
    _ ≤ ∑ i ∈ I, K*L*F*G*a i := Finset.sum_le_sum (fun i _ => (hEach i).2)
    _ = K*L*F*G*(∑ i ∈ I, a i) := (Finset.mul_sum ..).symm
    _ ≤ K*L*F*G*(δ*S) := mul_le_mul_of_nonneg_left (hPrice I) (by positivity)
    _ = L * (K*δ) * S * F * G := by ring
    _ ≤ L * ε * S * F * G := by gcongr

end QG.Scalar.Dynamics.Einstein

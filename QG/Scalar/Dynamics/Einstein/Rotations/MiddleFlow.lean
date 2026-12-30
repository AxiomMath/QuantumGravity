import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSum
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Fields.Newton.Cubic.NewtonArcFlow

/-! Solve the finite middle equation on the signed unit interval.
The radius of the Picard ball is proportional to the actual input
strength. The smallness condition is uniform in the finite shell set. -/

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

theorem middle_speed_small (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (m : ℕ) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) (hL : 1 ≤ L) {b : ℝ}, b ≤ openingRadius W 1 L →
      ∀ {f : Amp} (hf : Amplitude f), Amplitude (weightAmp (labelWeight m) f) →
        Amplitude (weightAmp (labelWeight 2) f) → normAmp (weightAmp (labelWeight 2) f) ≤ D*b →
        normAmp (weightAmp (labelWeight m) (middleSpeed C w I hL hf)) ≤
          L * ε * normAmp (weightAmp (labelWeight m) f) := by
  filter_upwards [middle_polar_sum C hw m (div_pos hε hD)] with L hPrice
  intro I hL b hb f hf hfm hf₂ hn
  let S := Real.sqrt (1+(W.stage (L^5) : ℝ))
  let K := L * (ε/D) * S
  have hS : 0 < S := by unfold S; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hCap : K * normAmp (weightAmp (labelWeight 2) f) ≤ L * ε := by
    apply (mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_left hb hD.le)) hK).trans_eq
    change L * (ε / D) * S * (D * (1 / S)) = L * ε
    field_simp
  have hBound := middle_speed_price C w I hL m hK (hPrice I hL) hf hfm hf₂
  rw [mul_right_comm] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_right hCap (Real.sqrt_nonneg _))

/-- At order two a single ball contains the signed flow and its
Picard iterates. The derivatives are in the actual comoving frame. -/
theorem middle_flow (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) (hL : 1 ≤ L) {b : ℝ}, 0 < b →
      b ≤ openingRadius W 1 L → ∀ {x : Amp}, Amplitude x →
      (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      normAmp (weightAmp (labelWeight 2) x) ≤ D*b →
      ∃ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)), f 0 = x ∧
        (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧
        ∀ t ∈ Icc (-1:ℝ) 1, normAmp (weightAmp (labelWeight 2) (f t)) ≤ 2*D*b ∧
          ∀ m, HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L • f u)))
            (ampLp (weightAmp (labelWeight m) (middleSpeed C w I hL (hf t)))) t := by
  filter_upwards [middle_speed_small C hw 2 (show 0 < 2*D by positivity)
    (show (0:ℝ) < 1/4 by norm_num),middle_polar_sum C hw 2 one_pos] with L hSpeed hLip
  intro I hL b hb hSmall x hx hW hX
  let F : ∀ {f : Amp}, Amplitude f → Amp := fun {_} hf => middleSpeed C w I hL hf
  have hRate : 0 ≤ L * 1 * Real.sqrt (1+(W.stage (L^5) : ℝ)) := by positivity
  have hCap : 0 ≤ 2*D*b := by positivity
  have hK := mul_nonneg hRate (add_nonneg hCap hCap)
  have hSize {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
      (hfN : normAmp (weightAmp (labelWeight 2) f) ≤ 2*D*b) :
      normAmp (weightAmp (labelWeight 2) (F hf)) ≤ L * (D*b / 2) := by
    exact (hSpeed I hL hSmall hf (hfW 2) (hfW 2) hfN).trans
      ((mul_le_mul_of_nonneg_left hfN (by positivity : 0 ≤ L*(1/4))).trans_eq (by ring))
  have lip {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :=
    middle_speed_lip C w I hL hRate (hLip I hL) hCap hf hg
  obtain ⟨f,hf,start,weighted,path⟩ := newton_arc_flow 2 (mul_pos hD hb) hK
    (show 0 < 6*L by positivity) hL F (fun {_} h _ => middle_support C w I hL h)
    (fun {_} h => hSize h)
    (fun {_ _} ha hb' wa wb => lip ha hb' (wa 2) (wb 2))
    hx hW (by linarith only [hX])
  exact ⟨f,hf,start,weighted,fun t ht => (path t ht).2⟩

end QG.Scalar.Dynamics.Einstein

import QG.Scalar.Laboratory.Newton.Shear.NewtonDriftBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadTest

/-! Transport of a displaced energy ball by the temporal marginal of the fitted clock. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {H : Hilbert} {c : Constants} {S : Sectors H}
    {a : ℝ} {O : ℕ → Op H}

/-- Local expansion data on the fitted orbit. The velocity is that of
the scaled displacement. Only test the order-p graph ball in a single
bounded spectral window, separately at each date. -/
def NewtonDyadMotion (c : Constants) (S : Sectors H) (a : ℝ) (O : ℕ → Op H)
    (P : Set Amp) (r L t p M K : ℝ) (f : ℝ → Amp)
    (weight : NewtonWeight := .energy) : Prop :=
  (∀ s, Amplitude (f s)) ∧ (∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) ∧
  ∀ s ∈ uIcc 0 t,
    Amplitude (toEnergy c (f s)) ∧ (∃ h ∈ P, normAmp (toEnergy c (f s) - h) ≤ r) ∧
    (∀ j, Amplitude (weightAmp (labelWeight j) (f s))) ∧
    normAmp (weightAmp (labelWeight 4) (f s)) ≤ L^(1/4:ℝ) ∧
    normAmp (weightAmp (labelWeight 17) (f s)) ≤ L^(1/4:ℝ) ∧
    ∃ g : Amp, Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
      Amplitude (weightAmp (labelWeight 17) g) ∧ normAmp (weightAmp (labelWeight 17) g) ≤ L^2 ∧
      HasDerivAt (fun b => ampLp (L • f b)) (ampLp g) s ∧
      HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (L • f b)))
        (ampLp (weightAmp (labelWeight 1) g)) s ∧
      let E := weight.spectrum c S
      ∀ v y, E.P (Iic (L^(1/8:ℝ))) v = v → Graph (E.power p) v y → ‖y‖ ≤ K →
        NewtonDyadTest c S a O L p M (f s) g v y weight

/-- Either full or ordinary row tests suffice. The propagated vector is
compared directly with the bounded temporal evolution. Its scalar phase
is absorbed into the final free column. -/
theorem NewtonDyadResidual.transport {flat : Spectral H Four} {pulse : Unitary H H}
    {weight : NewtonWeight} (h : NewtonDyadResidual c S flat pulse a O weight)
    {P : Set Amp} (hP : ∀ h ∈ P, Amplitude h ∧ 0 < normAmp h)
    (hc : IsCompact (ampLp '' P)) :
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {t p M A : ℝ}, 17 ≤ p → 0 ≤ M → 0 < A →
      A * Real.exp (|t| * M + 1) ≤ L/4 →
      ∀ {f : ℝ → Amp},
      NewtonDyadMotion c S a O P r L t p M (A * Real.exp (|t| * M + 1)) f weight →
      let E := weight.spectrum c S
      let U (s : ℝ) := (S.displacement (L • f s)).trans (S.scaling L)
      ∀ (x : H.E) {v : H.E}, E.graphBound p v A →
        ∃ w, E.P (Iic (L^(1/8:ℝ))) w = w ∧ E.graphBound p w (A * Real.exp (|t| * M + 1)) ∧
          ‖flat.bounded (fun b => forward c.hbar (L*t) b.1) (pulse x) - pulse (U t w)‖ ≤
            ‖x - U 0 v‖ + L⁻¹ + |t| * (c.hbar⁻¹ * (L^(-31/32:ℝ) + L⁻¹)) := by
  obtain ⟨r,hr,hLocal⟩ := h P hP hc
  let B : Spectrum H := (marginal flat measurable_fst).spectral
  have hMarginal (u w : H.E) : Graph B.operator u w ↔
      Graph (flat.mult fun b => (b.1 : ℂ)) u w :=
    marginalGraph flat measurable_fst freqMeas u w
  refine ⟨r,hr,?_⟩
  filter_upwards [hLocal, eventually_gt_atTop (0:ℝ)] with L hTest hL
  intro t p M A hp hM hA hBound f hMotion E U x v hv
  obtain ⟨hf,hfw,hMotion⟩ := hMotion
  have hAL : A ≤ L := by
    have hOne : 1 ≤ Real.exp (|t| * M + 1) := Real.one_le_exp (by positivity)
    linarith only [le_mul_of_one_le_right hA.le hOne, hBound, hL]
  let T := (S.scaling L).trans pulse
  have hw (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (L • f s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfw s) L
  have hTime : B.bounded (forward c.hbar (L*t)) =
      flat.bounded (fun b => forward c.hbar (L*t) b.1) :=
    marginalBounded flat measurable_fst (forwardBB _ _)
  rw [← hTime, ← pulse.norm_map (x - U 0 v), map_sub]
  refine newton_weight_drift weight c S T B t hL hL (by linarith : 16 ≤ p) hA hAL hM
    (fun s => L • f s) (fun s => line_valid (hf s) L) hw (pulse x) hv ?_
  intro s hs
  obtain ⟨hE,⟨b,hb,hDist⟩,hw',h₄,h₁₇,g,hg,hg₁,hg₁₇,hgN,hd,hdw,test⟩ := hMotion s hs
  refine ⟨g,hg,hg₁,hd,hdw,?_⟩
  intro F u y hu hy hyN G hG z hz
  obtain ⟨d,K,w,hK,hForm,hGraph,hError⟩ :=
    hTest b hb hE hDist (hf s) hw' h₄ h₁₇ hg hg₁₇ hgN hp hy (hyN.trans hBound)
      (test u y hu hy hyN) G hG z hz
  exact ⟨d,K,w,hK,hForm,(hMarginal _ _).mpr hGraph,hError⟩

end QG.Scalar.Laboratory

import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialPath
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialSpeed
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialWeight

/-! Consequences of the radial and annular parts of the velocity in `sp:II:dy:fit`. Retain
the column data at the very same velocity. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

/-- Only three label orders of the nonradial part are used. The
radial part itself may grow quadratically in frequency. -/
def NewtonArcVelocity (c : Constants) (L δ : ℝ) (f g : Amp) : Prop :=
  ∃ (v : Amp) (r : Space3 → ℝ),
    (∀ᵐ k ∂volume, g k = v k + (Complex.I * (r k : ℂ)) • f k) ∧
    (∀ᵐ k ∂volume, |r k| ≤ L * δ * (1 + ‖k‖)^2) ∧
    Amplitude (toEnergy c v) ∧ normAmp (toEnergy c v) ≤ L * normAmp (toEnergy c f) / 4000 ∧
    ∀ j : ℕ, j = 0 ∨ j = 17 ∨ j = 70 →
      Amplitude (weightAmp (labelWeight j) v) ∧
      normAmp (weightAmp (labelWeight j) v) ≤ L * δ * normAmp (weightAmp (labelWeight j) f)

/-- The scaled centre equation and its moving column test. The norm
at order 70 need only be continuous on the signed interval. -/
def NewtonRadialArc (c : Constants) (L t δ : ℝ) (f : ℝ → Amp) (column : ℝ → Amp → Prop) : Prop :=
  (∀ u, Amplitude (f u)) ∧ (∀ u, Amplitude (weightAmp (labelWeight 1) (f u))) ∧
  ContinuousOn (fun u => normAmp (weightAmp (labelWeight 70) (f u))) (uIcc 0 t) ∧
  ∀ u ∈ uIcc 0 t, (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧
    ∃ g : Amp, Amplitude g ∧ NewtonArcVelocity c L δ (f u) g ∧
      HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
        (ampLp (weightAmp (labelWeight 1) g)) u ∧ column u g

/-- A single rate threshold, independent of the graph order, row,
orientation and incident scale, pays all the centre estimates on
a unit arc. -/
theorem newton_radial_controls (c : Constants) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {L t : ℝ} {f : ℝ → Amp} {column : ℝ → Amp → Prop},
      1 ≤ L → |t| ≤ 1 → normAmp (weightAmp (labelWeight 70) (f 0)) ≤ R →
      NewtonRadialArc c L t δ f column →
      ∀ u ∈ uIcc 0 t,
        (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧ X 2 (toEnergy c (f u)) ∧
        normAmp (weightAmp (labelWeight 70) (f u)) ≤
          2 * normAmp (weightAmp (labelWeight 70) (f 0)) ∧
        normAmp (weightAmp (labelWeight 0) (f u)) ≤
          2 * normAmp (weightAmp (labelWeight 0) (f 0)) ∧
        xNorm 2 (toEnergy c (f u) - toEnergy c (f 0)) ≤ ε ∧
        |L * normAmp (toEnergy c (f u))^2 - L * normAmp (toEnergy c (f 0))^2| ≤
          L * normAmp (toEnergy c (f 0))^2 / 1000 ∧
        ∃ g : Amp, Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
          Amplitude (weightAmp (labelWeight 17) g) ∧
          normAmp (weightAmp (labelWeight 17) g) ≤ L^2 ∧
          HasDerivAt (fun r => ampLp (L • f r)) (ampLp g) u ∧
          HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
            (ampLp (weightAmp (labelWeight 1) g)) u ∧ column u g := by
  let δ := min (1/4000) (min 1 (ε / Real.sqrt c.hbar) / (4*R))
  have hbar := Real.sqrt_pos.mpr c.quantum
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₀ : δ ≤ 1/4000 := min_le_left _ _
  have hδ₁ : 2 * δ * (2*R) ≤ min 1 (ε / Real.sqrt c.hbar) := by
    rw [show 2 * δ * (2*R) = δ * (4*R) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 4*R)).mp (min_le_right _ _)
  have hSpeed : Real.sqrt c.hbar * (2 * δ * (2*R)) ≤ ε :=
    (le_div_iff₀' hbar).mp (hδ₁.trans (min_le_right _ _))
  refine ⟨δ,hδ,?_⟩
  intro L t f column hL ht hStart arc
  have hL₀ := zero_lt_one.trans_le hL
  have small {z : Amp} : L * δ * normAmp z ≤ L * normAmp z / 4000 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₀ hL₀.le)
      (show 0 ≤ normAmp z from Real.sqrt_nonneg _)).trans_eq (by ring)
  obtain ⟨hf,hw,hCont,path⟩ := arc
  have hWeight := newton_radial_weight 70 (by decide) hL₀ ht f
    (fun u hu => (path u hu).1) hCont (by
      intro u hu
      obtain ⟨hW,g,hg,⟨v,r,he,hr,_,_,hv⟩,hd,_⟩ := path u hu
      obtain ⟨hvW,hvN⟩ := hv 70 (Or.inr (Or.inr rfl))
      have hgW := (newton_radial_speed 70 hL₀ hδ.le (hf u) hg (hW 72) hvW he hr hvN).1
      exact ⟨g,(newton_lower_label (by decide : 1 ≤ 70) hg hgW).1,hgW,hd,
        newton_radial_pairing_bound _ _ (hW 70) hgW hvW he (hvN.trans small)⟩)
  have speed (u : ℝ) (hu : u ∈ uIcc 0 t) :
      ∃ g : Amp, Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
        Amplitude (weightAmp (labelWeight 17) g) ∧
        normAmp (weightAmp (labelWeight 17) g) ≤ L^2 ∧
        HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
          (ampLp (weightAmp (labelWeight 1) g)) u ∧ column u g ∧
        NewtonRadialVelocity c L (f u) g ∧ X 2 (toEnergy c g) ∧ xNorm 2 (toEnergy c g) ≤ L*ε := by
    obtain ⟨hW,g,hg,⟨v,r,he,hr,hvE,hE,hv⟩,hd,test⟩ := path u hu
    obtain ⟨hv₁₇,hN₁₇⟩ := hv 17 (Or.inr (Or.inl rfl))
    have hg₁₇ := (newton_radial_speed 17 hL₀ hδ.le (hf u) hg (hW 19) hv₁₇ he hr hN₁₇).1
    have hg₁ := (newton_lower_label (by decide : 1 ≤ 17) hg hg₁₇).1
    have h₁₉ := (newton_lower_label (by decide : 19 ≤ 70) (hf u) (hW 70)).2.trans
      ((hWeight u hu).trans (mul_le_mul_of_nonneg_left hStart (by norm_num)))
    obtain ⟨hX,hN,hgN⟩ := newton_radial_speed_17 c hL₀ hδ.le (hf u) hg (hW 19) hv₁₇ he
      hr hN₁₇ h₁₉ (hδ₁.trans (min_le_left _ _)) hSpeed hL
    obtain ⟨hv₀,hN₀⟩ := hv 0 (Or.inl rfl)
    exact ⟨g,hg,hg₁,hg₁₇,hgN,hd,test,⟨v,r,he,hvE,hv₀,hE,hN₀.trans small⟩,hX,hN⟩
  have drift := newton_radial_path c ht hL₀ hε.le f hf hw (by
    intro u hu
    obtain ⟨g,hg,hg₁,_,_,hd,_,velocity⟩ := speed u hu
    exact ⟨(path u hu).1,g,hg,hg₁,hd,velocity⟩)
  intro u hu
  obtain ⟨hDrift,hIR,hDist⟩ := drift u hu
  obtain ⟨g,hg,hg₁,hg₁₇,hN,hd,test,_⟩ := speed u hu
  have hW := (path u hu).1
  exact ⟨hW,(newton_energy_label c 2 (hf u) (hW 3)).1,hWeight u hu,hIR,hDist,hDrift,
    g,hg,hg₁,hg₁₇,hN,(newton_label_derivative c hf hw hg hg₁ hd).1,hd,test⟩

end QG.Scalar.Laboratory

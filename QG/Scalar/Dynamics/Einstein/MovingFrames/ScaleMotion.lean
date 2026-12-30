import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleJet
import QG.Scalar.Dynamics.Einstein.MovingFrames.ExpansionCalculus

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert}

/-- A single line preserves the input price at zero and pays one annulus
factor for each variation. -/
def ScaleMotion (E : Spectrum H) (s : ResponseScale) (A : ℕ → ℝ → Op H) : Prop :=
  (∀ᶠ n in atTop, ResponseStrong (A n)) ∧
    ∀ p u, ScaleColumn E s p u →
      ∃ d y, ScaleColumn E s p (fun n => A n 0 (u n)) ∧
        ScaleColumn E s (s.R * p) d ∧ ScaleColumn E s (s.R * (s.R * p)) y ∧
        ∀ᶠ n in atTop, ResponseExpansion (fun t => A n t (u n)) (d n) (y n)

variable {E : Spectrum H} {s : ResponseScale} {A : ℕ → ℝ → Op H}

/-- The column calculation also applies before centring the moving
displacements, where each variation still carries the factor L. -/
theorem ScaleJet.of_column {k : ℕ → ℝ} (hk : ∀ᶠ n in atTop, 0 ≤ k n)
    (hStrong : ∀ᶠ n in atTop, ResponseStrong (A n))
    (h : ∀ p u, ScaleColumn E s p u →
      ∃ d y, ScaleColumn E s p (fun n => A n 0 (u n)) ∧
        ScaleColumn E s (k * p) d ∧ ScaleColumn E s (k * (k * p)) y ∧
        ∀ᶠ n in atTop, ResponseExpansion (fun t => A n t (u n)) (d n) (y n)) :
    ScaleJet E s k 1 1 A A := by
  refine ⟨hk, hStrong.and hStrong, ?_⟩
  intro p u v hp
  obtain ⟨d, y, hu₀, hu₁, hu₂, hu⟩ := h p u hp.actual
  obtain ⟨e, z, hv₀, hv₁, hv₂, hv⟩ := h p v hp.ideal
  obtain ⟨b, c, hg₀, hg₁, hg₂, hg⟩ := h _ _ hp.gap
  have hCoeffs : ∀ᶠ n in atTop, b n = d n - e n ∧ c n = y n - z n := by
    filter_upwards [hu, hv, hg] with n hu hv hg
    have hSub : ResponseExpansion (fun t => A n t (u n) - A n t (v n)) (b n) (c n) := by
      simpa only [map_sub] using hg
    exact hSub.unique (hu.sub hv)
  have hFirstPrice : k * (s.clock * p) = s.clock * (k * p) :=
    mul_left_comm _ _ _
  have hSecondPrice : k * (k * (s.clock * p)) = s.clock * (k * (k * p)) := by
    rw [hFirstPrice, mul_left_comm k s.clock]
  simp only [one_mul]
  exact ⟨d, e, y, z, ⟨hu₀, hv₀, by simpa only [map_sub] using hg₀⟩,
    ⟨hu₁, hv₁, hFirstPrice ▸ hg₁.congr (hCoeffs.mono fun _ hn => hn.1)⟩,
    ⟨hu₂, hv₂, hSecondPrice ▸ hg₂.congr (hCoeffs.mono fun _ hn => hn.2)⟩,
    hu.and hv⟩

theorem ScaleMotion.jet (h : ScaleMotion E s A) : ScaleJet E s s.R 1 1 A A :=
  ScaleJet.of_column (s.range.mono (fun _ hn => zero_le_one.trans hn.1)) h.1 h.2

theorem ScaleJet.motion (h : ScaleJet E s s.R 1 1 A A) : ScaleMotion E s A := by
  refine ⟨h.strong.mono (fun _ hn => hn.1), ?_⟩
  intro p u hu
  obtain ⟨d, _, y, _, h₀, h₁, h₂, hExp⟩ := h.expand (ScalePair.same hu)
  exact ⟨d, y, by simpa only [one_mul] using h₀.actual,
    by simpa only [one_mul] using h₁.actual,
    by simpa only [one_mul] using h₂.actual, hExp.mono fun _ hn => hn.1⟩

end QG.Scalar.Fields

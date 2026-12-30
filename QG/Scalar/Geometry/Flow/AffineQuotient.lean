import QG.Scalar.Geometry.Flow.CurveQuotientFamily

/-! Square-root Cauchy control of Hamiltonian difference quotients along affine data. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants}

/-- On a common solved interval, uniform order-three and order-eight bounds
control the difference of the affine data quotients in physical L². -/
theorem HamiltonianBranch.affine_quotient (H : HamiltonianBranch c) :
    ∃ r > 0, r ≤ H.radius ∧
      ∀ {T ρ L : ℝ} {x w : Amp} {u : ℝ → ℝ → Amp},
        0 ≤ T → 0 < ρ → 0 ≤ L → SmoothEnergy x → SmoothEnergy w →
        (∀ h : ℝ, |h| ≤ ρ →
          solves r H.gradient.grad (x + h • w) (u h) T) →
        (∀ h : ℝ, |h| ≤ ρ → ∀ t, |t| ≤ T →
          ∀ m ∈ ({3, 8} : Finset ℕ), xNorm m (u h t) ≤ L) →
        ∃ C > 0, ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
          ∀ t, |t| ≤ T →
            normAmp (variationQuotient a (u a t) (u 0 t) -
              variationQuotient b (u b t) (u 0 t)) ≤
              C * (Real.sqrt |a| + Real.sqrt |b|) := by
  obtain ⟨r, hr, hrH, hfamily⟩ := H.family_quotient (ι := Unit)
  refine ⟨r, hr, hrH, ?_⟩
  intro T ρ L x w u hT hρ hL hx hw hu hb
  have hL' : 0 ≤ max L (normAmp w) := hL.trans (le_max_left _ _)
  obtain ⟨C, hC, h⟩ := hfamily (S := univ) (x := fun _ => x)
    (w := fun _ => w) (u := fun a _ => u a) hT hρ hL'
    (fun _ _ => hx) (fun _ _ => hw) (fun _ _ => le_max_right _ _)
    (fun _ _ => hu)
    (fun _ _ a ha t ht m hm => (hb a ha t ht m hm).trans (le_max_left _ _))
  exact ⟨C, hC, h () (mem_univ _)⟩

end QG.Scalar.Geometry

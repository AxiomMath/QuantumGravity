import QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeMonotone
import QG.Scalar.Measurements.Area.Modular.AreaFrameMenuLimits

/-! The positive-entry relative limits on a fixed physical menu. -/

noncomputable section

open Filter QG.ScalarModel QG.Canonical.AreaSource
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

/-- At fixed dilation and priors, all positive-weight entries have finite
relative limits against the one mixture on the supplied physical frames. -/
theorem sameFrame_menu_positive_limits {K : Hilbert} {M : Algebra K} {m : ℕ}
    (F : Corners K M) (entry : Option (Fin m) → State K) (ρ : State K)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i)) :
    ∃ a : Option (Fin m) → ℝ≥0∞, ∀ i, 0 < menuWeight p i →
      a i ≤ ENNReal.ofReal (Real.log (menuWeight p i)⁻¹) ∧
        Tendsto (fun n => relative (z i n) (r n)) atTop (𝓝 (a i)) := by
  refine ⟨fun i => ⨆ n, relative (z i n) (r n), fun i hi => ⟨?_, ?_⟩⟩
  · exact iSup_le (sameFrame_menuRelative_le F entry ρ hp hpSum hρ r z hr hz i hi)
  · exact tendsto_atTop_iSup (frameRelative_monotone F (entry i) ρ (z i) r (hz i) hr)

end QG.Scalar.Laboratory

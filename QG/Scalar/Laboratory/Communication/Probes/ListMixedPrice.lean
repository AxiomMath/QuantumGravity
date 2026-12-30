import QG.Scalar.Laboratory.Communication.Probes.ListMixed
import QG.Scalar.Laboratory.Communication.Probes.ListDom
import QG.Scalar.Laboratory.Communication.Probes.ListNormalize
import QG.Scalar.Fields.SplitStress.LabSplitMixedPrice

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert} (c : Constants) (S : Sectors H)

namespace SignSplit

variable (P : SignSplit a d e)

theorem mixed_price (R : Smoothing) (hu : d + e ≤ 4) (i : Fin d) (j : Fin e) :
    ∃ B ≥ (0 : ℝ), ∀ {ρ : ℝ}, 0 < ρ → ∀ {D : ℝ}, 0 < D →
      ∀ K : Modes d × Modes e → ℂ, Measurable K →
        (∀ p, ‖K p‖ ≤ D * listCore R a ρ (P.collect (p.1.1,p.2.1))) →
        JointEstimate c S K (D * (B * ρ^(-3 : ℤ))) := by
  obtain ⟨B, hB, hPrice⟩ := labSplit_mixed_price S c.quantum hu
    radialTail_measurable radialTail_measurable radialTail_integrable radialTail_mem
    (fun k => (radialTail_pos k).le)
  refine ⟨B, hB, ?_⟩
  intro ρ hρ D hD K hK hDom
  refine scaled_joint (G := fun p => listCore R a ρ (P.collect (p.1.1,p.2.1)))
    (fun L hL hBound => hPrice i j ρ hρ L hL ?_) hD hK hDom
  exact fun p => (hBound p).trans (P.mixed_core R hρ i j p)

end SignSplit

end QG.Scalar.Measurements.Laboratory

import QG.Scalar.Scattering.Clustering.ClusterCollision
import QG.Scalar.Scattering.Collision.Angular.SubleadingCollision
import QG.Scalar.Scattering.CrossingLoss
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Scattering.Products.OrderedProbability
import QG.Scalar.Scattering.Products.FieldLimits
import QG.Canonical.RadialAssignment

/-! Simultaneous assembly of the radial assignment and the book reading
using the calibrated factors, pole and ordered ends on the same fit. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z} {S : Sectors x.H}
  {T : Op x.H} {σ : Shear c} {A : CollisionData} {τ : ℝ}
  {W : RadialDelay.Windows} {start : ℝ}

theorem Calibrated.selected (D : SmoothMixedCollision c A τ)
    (h : Calibrated p (adjusted A D.adjustment) f W start)
    (hpole : PoleCorrelation w) (hT : OrderedVertex S σ T)
    (hF : x.F = S.fock c.hbar) (hm : OrderedColumns S T M)
    (hfield : AnnularFieldLimits M)
    (hd : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P)
    (hf : Canonical.FiveLegs M) (hs : SoftColumns M)
    (hp : BookPair c (adjusted A D.adjustment)) :
    RadialAssignment.Selected w f ∧ ScatteringWith true w f := by
  obtain ⟨_, _, _, hr, hrows, _⟩ := D.installation p
  have hcl := cluster_collision S hF h.core h.generator hr hrows
  have escape := D.mixedEscape h.generator
  have hsub := D.subleading h.core h.generator
  have hard := h.core.hardEstimates_of_installedPairings h.generator hr D.solution.chargePrice M hd
  have fields := hm.field_waves h.generator h.complete hfield
  have both := hm.probabilities hT hF h.complete hf
  have hr := recoil_canonical_polynomial c
  obtain ⟨R, _⟩ := h.radial
  exact ⟨⟨hr, hpole, hcl, _, p, z, M, h.generator, h.ceilings, h.separation, h.deflection,
      escape, hsub, h.complete, fields, hard, hf, forwardProbability both, hs, hp, ⟨R⟩⟩,
    ⟨hr, hpole, hcl, _, p, z, M, h.generator, h.ceilings, h.separation, h.deflection,
      escape, hsub, h.complete, fields, hard, hf, both, hs, hp⟩⟩

end QG.Scalar.Scattering.RadialRegistration

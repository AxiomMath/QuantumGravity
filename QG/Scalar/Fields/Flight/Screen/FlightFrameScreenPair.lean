import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! The pairing of a projected Cartesian amplitude with a physical test. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Scalar.Geometry
open private radialMeshFibreProjection_inner from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

set_option autoImplicit false

theorem flight_frame_screen_pair {f g : amplitudeSpace} {u v : Component → FourierLp}
    (hf : ∀ᵐ k ∂volume, frameRep f.val k = radialMeshFibreProjection k (fun a => u a k))
    (hg : ∀ a, ⇑(v a) =ᵐ[volume] fun k => frameRep g.val k a) :
    ⟪f,g⟫_ℂ = ∑ a, ∫ k, conj (u a k) * v a k := by
  have hInt (a : Component) : Integrable (fun k => conj (u a k) * v a k) :=
    (Lp.memLp (u a)).star.integrable_mul (Lp.memLp (v a))
  change ⟪f.val, g.val⟫_ℂ = _
  simp only [L2.inner_def, PiLp.inner_apply, RCLike.inner_apply']
  change (∫ k, ∑ a, conj (frameRep f.val k a) * frameRep g.val k a) = _
  rw [← integral_finsetSum Finset.univ (fun a _ => hInt a)]
  apply integral_congr_ae
  have hs : ∀ᵐ k ∂volume, Screen k (frameRep g.val k) := g.property
  filter_upwards [hf, ae_all_iff.2 hg, hs,
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hfk hgk hsk hk
  rw [hfk, radialMeshFibreProjection_inner, radialMeshFibreProjection_eq_of_screen hk hsk]
  exact Finset.sum_congr rfl fun a _ => by rw [hgk a]

end QG.Scalar.Fields

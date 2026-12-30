import QG.Scalar.Scattering.Transport.FieldPolygonPlaced
import QG.Scalar.Scattering.Transport.FieldAffineClosure

/-! The full closed span, simultaneously in all copy depths, has
finite-dimensional physical energy sections at fixed external coordinates. -/

noncomputable section

open Filter Set MeasureTheory
namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonRead

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Canonical.PolygonView.Chart s μ shape} {c : Constants} {x : Realized c}
    {b : Radius} {price : Body.Calibration b} {p : Packed s} {initial : ℕ}
    {t C : ℝ} {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}
    (D : Canonical.EmissionSpace.Copies price initial t C d M IZ)

/-- Include all depths at once to avoid any uniformity assumption
on the angular copies. -/
def fieldPolygonGenerators : Set x.H.E := ⋃ l, D.generators l

def fieldPolygonFibre (odd : Bool) (n : ℕ) (τ : Fin 16 → Axis × Axis)
    (z : FieldPolygonBase n) : Submodule ℂ (ℝ → ℂ) :=
  (fieldPolygonSpan D z.2.2.1).map (LinearMap.mulLeft ℂ
    (fun ζ => fieldPolygonWeight A odd n c τ (fieldPolygonRow z ζ)))

instance fieldPolygonFibre_finite (odd : Bool) (n : ℕ) (τ : Fin 16 → Axis × Axis)
    (z : FieldPolygonBase n) : FiniteDimensional ℂ (fieldPolygonFibre D odd n τ z) := by
  unfold fieldPolygonFibre
  infer_instance

set_option maxHeartbeats 650000 in
theorem fieldPolygonFibre_mem [SigmaFinite μ] (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd))) (σ : Spins n) (τ : Fin 16 → Axis × Axis)
    {u : x.H.E} (hu : u ∈ closure (Submodule.span ℂ (fieldPolygonGenerators D) : Set x.H.E)) :
    ∀ᵐ z ∂fieldPolygonMeasure μ odd n, ∃ b ∈ fieldPolygonFibre D odd n τ z, ∀ᵐ ζ ∂volume,
      (z,ζ) ∈ fieldPolygonDomain A odd → b ζ =
        x.F.wave _ u (fieldPolygonMap A c odd (z,ζ)) (insertSpins odd τ σ) := by
  have hD := fieldPolygonDomain_measurable A odd n
  refine fieldCut_span_fibre x (insertSpins odd τ σ) _ _ (fieldPolygonMap_measurable A c odd n)
    _ hD ((fieldPolygonMap_class A c odd n hJ).1.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    (fieldPolygonFibre D odd n τ) (fun _ => inferInstance) ?_ hu
  intro w hw
  obtain ⟨l,hl⟩ := mem_iUnion.mp hw
  obtain ⟨f,G,hf,hEq⟩ := fieldPolygonPlaced D odd n hJ hPole σ τ hl
  have hm := (fieldPolygonPack_preserving A odd n).quasiMeasurePreserving.ae hEq
  filter_upwards [Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hD).mp hm)] with z hz
  let a := G ((z.1,z.2.1),z.2.2.2.2)
  let v (ζ : ℝ) := fieldPolygonWeight A odd n c τ (fieldPolygonRow z ζ) * f ζ z.2.2.1
  have hv : v ∈ fieldPolygonFibre D odd n τ z :=
    ⟨_, hf _, rfl⟩
  refine ⟨a • v, Submodule.smul_mem _ _ hv, ?_⟩
  filter_upwards [hz] with ζ hζ hmem
  change a * v ζ = _
  rw [mul_comm]
  exact hζ hmem

end QG.Scalar.Scattering

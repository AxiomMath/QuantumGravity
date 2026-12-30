import QG.Scalar.Scattering.Transport.FieldPolygonFunctions
import QG.Scalar.Scattering.Transport.FieldPolygonSlices
import QG.Scalar.Scattering.Transport.FieldPolygonSpan

/-! Row equation for physical generators before interchanging the energy
and shape variables. Both sides are evaluated by joint representatives. -/

noncomputable section

open Set Filter MeasureTheory
namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonRead QG.Scalar.Microscopic.PhysicalPolygonJointWave
open private fieldPolygon_rows_slices from QG.Scalar.Scattering.Transport.FieldPolygonSlices

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Canonical.PolygonView.Chart s μ shape} {c : Constants} {x : Realized c}
    {b : Radius} {price : Body.Calibration b} {p : Packed s} {initial : ℕ}
    {t C : ℝ} {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}
    (D : Canonical.EmissionSpace.Copies price initial t C d M IZ)

set_option maxHeartbeats 850000 in
theorem fieldPolygonPlaced [SigmaFinite μ] (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd))) (σ : Spins n) (τ : Fin 16 → Axis × Axis)
    {l : ℕ} {u : x.H.E} (hu : u ∈ D.generators l) :
    ∃ (f : ℝ → Shape41 → ℂ) (G : (Mat3 × Space3) × Shell n → ℂ),
      (∀ y, (fun ζ => f ζ y) ∈ fieldPolygonSpan D y) ∧
      ∀ᵐ z ∂rowProduct A odd n,
        fieldPolygonWeight A odd n c τ z.1 * f z.1.energy z.1.shape *
            G ((z.1.frame,z.1.momentum),z.2) =
          x.F.wave (16 + scalarCount odd + n) u (insertMomenta c odd (A.momenta z.1) z.2)
            (insertSpins odd τ σ) := by
  obtain ⟨F,hF,slot,f,hf,hu⟩ := hu
  obtain ⟨f',hspan,he,hme⟩ := fieldPolygonSpan_inRange D hf
  obtain ⟨G,hG,hres⟩ := exists_measurable_jointWave x.F hF.1 ⟨n,σ⟩
  refine ⟨f',G,hspan,?_⟩
  have hWt := fieldPolygonWeight_aemeasurable A odd n c hJ hPole τ
  have hSh := hme.comp_quasiMeasurePreserving (fieldPolygon_shape_qmp A odd n)
  have hSp := hG.aemeasurable.comp_quasiMeasurePreserving (fieldPolygon_residual_qmp A odd n)
  have hWave := ((x.F.valid _ u).1 (insertSpins odd τ σ)).aestronglyMeasurable.aemeasurable
  have hIns := hWave.comp_quasiMeasurePreserving (fieldPolygon_insert_qmp A odd n c hJ)
  apply fieldPolygon_eq_slices A odd n ((hWt.mul hSh).mul hSp) hIns
  filter_upwards [fieldPolygon_rows_slices (hu.2 odd), Measure.ae_ae_of_ae_prod hres] with g hg hr
  filter_upwards [hg,hr] with P hP hG'
  filter_upwards [hP,he] with ζ hζ hf'
  filter_upwards [hζ,hf'] with y hy hy'
  filter_upwards [hy] with ξ hξ hD
  filter_upwards [hξ hD n,hG'] with k hk hk'
  let a : Row := (g,P,ζ,y,ξ)
  have h := hk σ τ
  change (A.factor c odd n a : ℂ) * x.F.wave _ u (insertMomenta c odd (A.momenta a) k)
      (insertSpins odd τ σ) = (A.profile odd a τ : ℂ) * (f ζ y * x.F.wave n (F (g,P)) k σ) at h
  change G ((g,P),k) = x.F.wave n (F (g,P)) k σ at hk'
  change (A.factor c odd n a : ℂ)⁻¹ * (A.profile odd a τ : ℂ) * f' ζ y * G ((g,P),k) =
    x.F.wave _ u (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ σ)
  rw [hy', hk', mul_assoc, mul_assoc, ← h, inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (chart_factor_pos A hD n).ne'

end QG.Scalar.Scattering

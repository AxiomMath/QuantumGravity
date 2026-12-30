import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardCentre
noncomputable section
open Filter Function MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.ReleasedColumn
open QG.ScalarModel.BH (K)
namespace QG.Scalar.Binding.PressureHardWindow
open private prefactor cis_norm cis_add cis_continuous affineReverse affineReverse_apply
  affineReverse_preserving from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardWindow
/-- The canonical two Fourier transforms factor into the exact window noise
at (d-eta) and the full Hilbert-valued column at (eta).
The Hilbert space can include all unfrozen spectator coordinates. -/
theorem doubleFourier_integrable {H : Hilbert} {g : ℝ → ℝ} {f : ℝ → H.E}
    (hg : Continuous g) (hgi : Integrable g) (hfi : Integrable f)
    (d η : ℝ) :
    doubleFourier g f d η = transform g (d - η) • negativeFourier f η := by
  let F (v u : ℝ) :=
    cis (-η*v) • (((g (u-v) : ℂ) * cis (-d*(u-v))) • f u)
  have hF : AEStronglyMeasurable (uncurry F) ((volume : Measure ℝ).prod volume) := by
    have hcf : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2)
        ((volume : Measure ℝ).prod volume) :=
      hfi.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h₁ : Continuous (fun z : ℝ × ℝ => cis (-η*z.1)) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ => (g (z.2-z.1) : ℂ) * cis (-d*(z.2-z.1))) := by
      fun_prop
    exact h₁.aestronglyMeasurable.smul (h₂.aestronglyMeasurable.smul hcf)
  have hn (v u : ℝ) : ‖F v u‖ = ‖g (u-v)‖ * ‖f u‖ := by
    simp [F, norm_smul, cis_norm]
  have hi : Integrable (uncurry F) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' hF).2
    have hsub (u : ℝ) : Integrable (fun v => ‖g (u - v)‖) := by
      have H := ((affineReverse_preserving u).integrable_comp_emb (affineReverse u).measurableEmbedding).2 hgi.norm
      change Integrable (fun v => ‖g (affineReverse u v)‖) at H
      simpa only [affineReverse_apply] using H
    constructor
    · exact ae_of_all _ fun u => ((hsub u).mul_const ‖f u‖).mono'
        (by
          change AEStronglyMeasurable (fun v => F v u) _
          apply Continuous.aestronglyMeasurable
          unfold F
          exact (by fun_prop : Continuous (fun v => cis (-η*v))).smul
            ((by fun_prop : Continuous (fun v => (g (u-v) : ℂ) * cis (-d*(u-v)))).smul
              (continuous_const (y := f u)))) (ae_of_all _ fun v => by
          exact (hn v u).le)
    · have he (u : ℝ) : (∫ v, ‖F v u‖) = (∫ z, ‖g z‖) * ‖f u‖ := by
        simp only [hn, integral_mul_const]
        rw [← (affineReverse_preserving u).integral_comp' (fun z => ‖g z‖)]
        simp only [affineReverse_apply]
      simpa only [uncurry_apply_pair, he] using hfi.norm.const_mul (∫ z, ‖g z‖)
  have hs (u z : ℝ) : F (affineReverse u z) u =
      ((g z : ℂ) * cis (-(d - η) * z)) • (cis (-η * u) • f u) := by
    have hz : u - (u - z) = z := by ring
    dsimp only [F]
    rw [affineReverse_apply, hz, smul_smul, smul_smul]
    congr 1
    calc
      cis (-η * (u - z)) * ((g z : ℂ) * cis (-d * z)) =
          (g z : ℂ) * (cis (-η * (u - z)) * cis (-d * z)) := by ring
      _ = _ := by
        rw [← cis_add, mul_assoc, ← cis_add]
        congr 2
        ring
  have hSep (u : ℝ) : (∫ v, F v u) =
      (∫ z, (g z : ℂ) * cis (-(d - η) * z)) • (cis (-η*u) • f u) := by
    rw [← (affineReverse_preserving u).integral_comp' (fun v => F v u), ← integral_smul_const]
    exact integral_congr_ae (ae_of_all _ (hs u))
  unfold doubleFourier negativeFourier QG.ScalarModel.BH.hardTransform
  calc
    _ = prefactor • prefactor • (∫ v, ∫ u, F v u) := by
      congr 1
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun v => by
        change cis (-η*v) • (prefactor • ∫ u, ((g (u-v) : ℂ) * cis (-d*(u-v))) • f u) =
          prefactor • ∫ u, F v u
        rw [smul_comm (cis (-η*v)) prefactor, ← integral_smul]
    _ = prefactor • prefactor • (∫ u, ∫ v, F v u) := by rw [integral_integral_swap hi]
    _ = _ := by
      let z := ∫ z, (g z : ℂ) * cis (-(d - η) * z)
      let w := ∫ u, cis (-η*u) • f u
      simp only [hSep, integral_smul, transform]
      change prefactor • prefactor • z • w = (prefactor • z) • prefactor • w
      rw [smul_assoc, smul_comm z prefactor w]

end QG.Scalar.Binding.PressureHardWindow

namespace QG.Scalar.Binding.PressureHardCentre
open QG.Scalar.Binding.PressureHardWindow (transform window)
variable {H : Hilbert}

/-- The canonical release Fourier separates the actual hard window from the
momentum analysis on every compact age and centre section in its integral domain. -/
theorem releaseFourier_integrable (g : ℝ → ℝ) (hg : Continuous g) (hgi : Integrable g)
    (b : ℝ) (f : ReleaseIndex → H.E) (p : JointIndex)
    (hw : 0 < K p.1.1)
    (hfi : ∀ᵐ X ∂volume, Integrable (fun u => f (p.1,u,X))) :
    releaseFourier g b f p =
      (cis (b*p.2.1^2/2) * transform (window g (K p.1.1)) (p.2.1 - p.2.2.1)) •
        momentumFourier (H := H)
          (fun X => negativeFourier (fun u => f (p.1,u,X)) p.2.2.1) p.2.2.2 := by
  let w := K p.1.1
  have hW : Continuous (window g w) := continuous_const.mul (hg.comp (continuous_id.div_const _))
  have hWI : Integrable (window g w) := by
    change Integrable (fun z : ℝ => (Real.sqrt w)⁻¹ * g (z / w))
    simp only [div_eq_inv_mul]
    exact (hgi.comp_mul_left' (inv_ne_zero hw.ne')).const_mul _
  unfold releaseFourier momentumFourier
  change _ • (∫ X, cis (-⟪X,p.2.2.2⟫_ℝ) •
    shiftedWindow (window g w) (fun u => f (p.1,u,X)) b p.2.1 p.2.2.1) = _
  have hEq : (fun X => cis (-⟪X,p.2.2.2⟫_ℝ) •
      shiftedWindow (window g w) (fun u => f (p.1,u,X)) b p.2.1 p.2.2.1) =ᵐ[volume]
      fun X => cis (-⟪X,p.2.2.2⟫_ℝ) • ((cis (b*p.2.1^2/2) *
        transform (window g w) (p.2.1 - p.2.2.1)) •
          negativeFourier (H := H) (fun u => f (p.1,u,X)) p.2.2.1) := by
    filter_upwards [hfi] with X hx
    simp only [shiftedWindow, PressureHardWindow.doubleFourier_integrable hW hWI hx, smul_smul]
  rw [integral_congr_ae hEq]
  simp_rw [smul_comm (cis _) (_ : ℂ) (_ : H.E), integral_smul]
  exact smul_comm (_ : ℝ) (_ : ℂ) _

end QG.Scalar.Binding.PressureHardCentre

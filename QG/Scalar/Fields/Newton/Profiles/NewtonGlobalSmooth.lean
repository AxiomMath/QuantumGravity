import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Both occupation profiles before the carrier and free energy cuts. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay

set_option autoImplicit false

/-- The two continuous factors of the global mask on the given energy dyad. -/
def newtonGlobalSmooth (c : Constants) (δ a B s l : ℝ) : Op completedHilbert :=
  ((newtonColourCharge c B (1/s)).spectral completedSectors).bounded
      (fun q => (newtonColourLogFactor δ a l q : ℂ)) *
    ((newtonColourCharge c B (l^32/s)).spectral completedSectors).bounded
      (fun q => (newtonColourAffineFactor δ l q : ℂ))

theorem newton_global_smooth_wave (c : Constants) (δ a B s l : ℝ) (n : ℕ)
    (v : completedHilbert.E) :
    ∀ᵐ k ∂volume, completedSectors.wave n (newtonGlobalSmooth c δ a B s l v) k =
      (newtonColourCut δ a l ((newtonColourCharge c B (1/s)).value n k)
        ((newtonColourCharge c B (l^32/s)).value n k) : ℂ) • completedSectors.wave n v k := by
  let A := newtonColourCharge c B (1/s)
  let C := newtonColourCharge c B (l^32/s)
  let g (q : ℝ) : ℂ := newtonColourLogFactor δ a l q
  let h (q : ℝ) : ℂ := newtonColourAffineFactor δ l q
  have hg : IsBoundedBorel g := by
    refine ⟨(newtonColourCut_measurable δ a l measurable_id measurable_const).complex_ofReal,
      1, fun q => ?_⟩
    simpa only [g, newtonColourLogFactor, Complex.norm_real, Real.norm_eq_abs] using
      newtonColourCut_bound δ a l q 0
  have hh : IsBoundedBorel h := by
    refine ⟨(newtonColourCut_measurable δ 0 l measurable_const measurable_id).complex_ofReal,
      1, fun q => ?_⟩
    simpa only [h, newtonColourAffineFactor, Complex.norm_real, Real.norm_eq_abs] using
      newtonColourCut_bound δ 0 l 0 q
  filter_upwards [A.spectral_bounded completedSectors hg n ((C.spectral completedSectors).bounded h v),
    C.spectral_bounded completedSectors hh n v] with k hx hy
  exact hx.trans (by rw [hy, smul_smul, newtonColourCut_factor, Complex.ofReal_mul])

/-- The product is a radial contraction preserving every count and energy event. -/
theorem newton_global_smooth_mask (c : Constants) (δ a B s l : ℝ) :
    NewtonColourMask c (newtonGlobalSmooth c δ a B s l) := by
  let A := newtonColourCharge c B (1/s)
  let C := newtonColourCharge c B (l^32/s)
  let D : ShellObservable ℝ := {
    value := fun n k => newtonColourCut δ a l (A.value n k) (C.value n k)
    measurable := fun n => newtonColourCut_measurable δ a l (A.measurable n) (C.measurable n)
    perm := fun n σ k => by simp only [ShellObservable.perm] }
  obtain ⟨P,hP,hWave⟩ := newton_colour_multiplier c D
    (fun n k => newtonColourCut_bound _ _ _ _ _) (fun R n k => by
      simp only [D,A,C,newtonColourCharge_isometry])
  have he : newtonGlobalSmooth c δ a B s l = P := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [newton_global_smooth_wave c δ a B s l n v, hWave n v] with k hg hp
    exact hg.trans hp.symm
  exact he.symm ▸ hP

end QG.Scalar.Fields

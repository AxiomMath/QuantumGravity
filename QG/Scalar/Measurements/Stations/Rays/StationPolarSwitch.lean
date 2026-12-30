import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! The time switch for the stationary polar wave operator. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

/-- The polar wave operator evaluated on the time and radial partials of a field. -/
def stationPolarOperator {ι : Type} [Fintype ι] (A V : ℝ × ℝ → Matrix ι ι ℝ)
    (Y : ℝ × ℝ → ι → ℝ) (p : ℝ × ℝ) : ι → ℝ :=
  let dt := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
  let dx := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
  facePolarWaveAt (A p) (V p) (Y p) (dt Y p) (dx Y p) (dt (dt Y) p) (dx (dx Y) p)

/-- Multiplying a field by a time switch produces a source involving its canonical momentum. -/
theorem stationPolarSwitch {ι : Type} [Fintype ι] (A V : ℝ × ℝ → Matrix ι ι ℝ)
    {Y : ℝ × ℝ → ι → ℝ} {χ : ℝ → ℝ} {p : ℝ × ℝ}
    (hY : ContDiffAt ℝ 2 Y p) (hχ : ContDiffAt ℝ 2 χ p.1) :
    stationPolarOperator A V (fun z => χ z.1 • Y z) p =
      χ p.1 • stationPolarOperator A V Y p +
        (2 * deriv χ p.1) • facePolarMomentum (A p) (Y p) (fderiv ℝ Y p (1,0)) +
          deriv (deriv χ) p.1 • Y p := by
  let dt := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
  let dx := fun (f : ℝ × ℝ → ι → ℝ) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
  let Z := fun z : ℝ × ℝ => χ z.1 • Y z
  have product {g : ℝ → ℝ} {f : ℝ × ℝ → ι → ℝ} {q : ℝ × ℝ}
      (hg : DifferentiableAt ℝ g q.1) (hf : DifferentiableAt ℝ f q) :
      dt (fun z => g z.1 • f z) q = deriv g q.1 • f q + g q.1 • dt f q ∧
        dx (fun z => g z.1 • f z) q = g q.1 • dx f q := by
    have hgfst := hg.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    have h := (hgfst.smul hf.hasFDerivAt).fderiv
    simp only [Pi.smul_def', Function.comp_apply] at h
    constructor
    · simpa [dt, add_comm] using
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ι → ℝ) => L (1,0)) h
    · simpa [dx] using
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ι → ℝ) => L (0,1)) h
  have hnear : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ χ q.1 ∧ DifferentiableAt ℝ Y q := by
    have htime := (continuous_fst.continuousAt (x := p)).tendsto.eventually
      (hχ.eventually (by simp))
    filter_upwards [htime, hY.eventually (by simp)] with q hg hf
    exact ⟨hg.differentiableAt (by decide), hf.differentiableAt (by decide)⟩
  have ht : dt Z =ᶠ[𝓝 p] fun q => deriv χ q.1 • Y q + χ q.1 • dt Y q :=
    hnear.mono fun _ h => (product h.1 h.2).1
  have hx : dx Z =ᶠ[𝓝 p] fun q => χ q.1 • dx Y q :=
    hnear.mono fun _ h => (product h.1 h.2).2
  have hY₀ := hY.differentiableAt (by decide)
  have hχ₀ := hχ.differentiableAt (by decide)
  have hdt : DifferentiableAt ℝ (dt Y) p :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hdx : DifferentiableAt ℝ (dx Y) p :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hχ₁ : DifferentiableAt ℝ (deriv χ) p.1 :=
    ((hχ.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have htt : dt (dt Z) p =
      (deriv (deriv χ) p.1 • Y p + deriv χ p.1 • dt Y p) +
        (deriv χ p.1 • dt Y p + χ p.1 • dt (dt Y) p) := by
    have hfirst : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv χ q.1 • Y q) p :=
      (hχ₁.comp p differentiableAt_fst).smul hY₀
    have hsecond : DifferentiableAt ℝ (fun q : ℝ × ℝ => χ q.1 • dt Y q) p :=
      (hχ₀.comp p differentiableAt_fst).smul hdt
    change fderiv ℝ (dt Z) p (1,0) = _
    rw [ht.fderiv_eq (𝕜 := ℝ), fderiv_fun_add hfirst hsecond, _root_.add_apply]
    exact congrArg₂ (· + ·) (product hχ₁ hY₀).1 (product hχ₀ hdt).1
  have hxx : dx (dx Z) p = χ p.1 • dx (dx Y) p := by
    change fderiv ℝ (dx Z) p (0,1) = _
    rw [hx.fderiv_eq (𝕜 := ℝ)]
    exact (product hχ₀ hdx).2
  change facePolarWaveAt (A p) (V p) (χ p.1 • Y p)
      (dt Z p) (dx Z p) (dt (dt Z) p) (dx (dx Z) p) = _
  rw [ht.self_of_nhds, hx.self_of_nhds, htt, hxx]
  ext i
  simp only [stationPolarOperator, facePolarWaveAt, facePolarMomentum, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dt, dx]
  ring

end QG.Scalar.Measurements.Stations

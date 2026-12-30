import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadMovingDifferential

/-! A signed orbit comparison on a moving displaced column. -/

noncomputable section

open Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private group_zero from QG.Boson.Propagation
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The residual on a differentiable displaced column bounds the signed
evolution error. The weighted derivative only concerns the label increments. -/
theorem broad_moving_orbit {c : Constants} (x : Realized c) (S : Sectors x.H)
    (T : Unitary x.H x.H) {E : Spectrum x.H} {V : ℝ → Unitary x.H x.H} (hV : Stone E V)
    (κ t : ℝ) {θ θ' : ℝ → ℝ} {f g : ℝ → Amp} {v v' : ℝ → x.H.E}
    (hf : ∀ s, Amplitude (f s))
    (hg : ∀ s ∈ uIcc 0 t, Amplitude (g s) ∧ Amplitude (weightAmp (labelWeight 1) (g s)))
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun b => ampLp (f b)) (ampLp (g s)) s)
    (hw : ∀ s ∈ uIcc 0 t, ∀ b, Amplitude (weightAmp (labelWeight 1) (f b - f s)))
    (hdw : ∀ s ∈ uIcc 0 t, HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b - f s)))
      (ampLp (weightAmp (labelWeight 1) (g s))) s)
    (hθ : ∀ s ∈ uIcc 0 t, HasDerivAt θ (θ' s) s)
    (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (v' s) s)
    {C : ℝ} (hC : ∀ s ∈ uIcc 0 t, ∃ (A : Spectrum x.H) (z y a : x.H.E),
      Stone A (fun b => S.displacement (b • g s)) ∧
      Graph ((S.fock c.hbar).energy.power 1) (v s) z ∧
      Graph A.operator (v s) y ∧
      Graph E.operator (T (S.displacement (f s) (v s))) (T (S.displacement (f s) a)) ∧
      ‖v' s + Complex.I • (y + (pairAmp (f s) (g s)).im • v s) +
        (Complex.I * (θ' s : ℂ)) • v s - (Complex.I * (κ : ℂ)) • a‖ ≤ C) :
    ‖cis (θ t) • T (S.displacement (f t) (v t)) -
      V (κ*t) (cis (θ 0) • T (S.displacement (f 0) (v 0)))‖ ≤ |t| * C := by
  let frame (s : ℝ) (u : x.H.E) := cis (θ s) • T (S.displacement (f s) u)
  let rate (s : ℝ) := κ * (t - s)
  let F (s : ℝ) := V (rate s) (frame s (v s))
  have hGroup := response_stone_group hV
  have hStep (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ d, HasDerivAt F d s ∧ ‖d‖ ≤ C := by
    obtain ⟨A, z, y, a, hA, hz, hy, ha, hPrice⟩ := hC s hs
    have hdF := broad_moving_differential x S T hV κ t s hf (hg s hs).1 (hg s hs).2
      (hd s hs) (hw s hs) (hdw s hs) (hθ s hs) (hv s hs) hA hz hy ha
    refine ⟨_, hdF, ?_⟩
    simpa only [norm_smul, LinearIsometryEquiv.norm_map, cis,
      Complex.norm_exp_I_mul_ofReal, one_mul] using hPrice
  have hBound := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := deriv F)
    (fun s hs => (hStep s hs).choose_spec.1.deriv ▸ (hStep s hs).choose_spec.1.hasDerivWithinAt)
    (fun s hs => by
      obtain ⟨d, hd, hnorm⟩ := hStep s hs
      rwa [hd.deriv])
    left_mem_uIcc right_mem_uIcc
  simpa only [F, rate, sub_self, mul_zero, sub_zero, group_zero hGroup,
    frame, Real.norm_eq_abs, mul_comm C |t|] using hBound

end QG.Scalar.Dynamics.Radiation

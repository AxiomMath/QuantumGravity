import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellContinuous

noncomputable section

open scoped BigOperators Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation

set_option autoImplicit false

/-- At fixed dilation, the finite sum of shell phase rates is continuous along
an amplitude path that is continuous in `ampLp`. -/
theorem middle_scalar_continuous {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (I : Finset ℕ)
    {l : ℝ} (hl : 1 ≤ l) {f : ℝ → Amp} {T : Set ℝ}
    (hf : ∀ s, Amplitude (f s)) (hc : ContinuousOn (fun s => ampLp (f s)) T) :
    ContinuousOn (fun s => ∑ i ∈ I,
      -(l^2 * (newtonCubicScalar C w i l (f s) / l^2) / c.hbar)) T := by
  refine continuousOn_finsetSum I fun i _ => ?_
  have hScalar := (broad_shell_continuous C w hl i hf hc).1
  exact ((continuousOn_const.mul (hScalar.div_const (l^2))).div_const c.hbar).neg

end QG.Scalar.Dynamics.Einstein

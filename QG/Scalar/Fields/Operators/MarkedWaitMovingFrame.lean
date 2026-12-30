import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel

/-! The actual signed-wait error measured in the ordinary moving frame. -/

noncomputable section

open Set
open scoped Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} (x : Realized c) (S : Sectors x.H)

private theorem marked_frame_derivative (T : Unitary x.H x.H) {θ : ℝ → ℝ}
    {f : ℝ → Amp} {v : ℝ → x.H.E} {s q : ℝ} {z : x.H.E}
    (hθ : HasDerivAt θ q s)
    (hv : HasDerivAt (fun b => S.displacement (f b) (v b)) (S.displacement (f s) z) s) :
    HasDerivAt (fun b => cis (θ b) • T (S.displacement (f b) (v b)))
      (cis (θ s) • T (S.displacement (f s) (z + (Complex.I * (q : ℂ)) • v s))) s := by
  have hPhase : HasDerivAt (fun b => cis (θ b)) (cis (θ s) * (Complex.I * (q : ℂ))) s := by
    simpa only [cis, mul_comm] using (hθ.ofReal_comp.const_mul Complex.I).cexp
  have hT := ((unitaryOp T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hv
  change HasDerivAt (fun b => T (S.displacement (f b) (v b))) (T (S.displacement (f s) z)) s at hT
  have hp := hPhase.smul hT
  change HasDerivAt (fun b => cis (θ b) • T (S.displacement (f b) (v b))) _ s at hp
  simpa only [map_add, map_smul, smul_add, smul_smul] using hp

/-- For the physical wait, remove the scalar phase, fixed scale map and
ordinary displacement at each date. The residual comprises the comoving
column derivative, velocity Stone column, Weyl and external phase rates,
and the actual energy graph in that frame. A uniform residual price pays
only the absolute time span on either orientation. -/
theorem marked_wait_moving_frame_bound (T : Unitary x.H x.H) (L r t : ℝ)
    {θ θ' : ℝ → ℝ} {f g : ℝ → Amp} {v v' z a y : ℝ → x.H.E}
    (hf : ∀ s, Amplitude (f s)) (hw : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s)))
    (hg : ∀ s ∈ uIcc r t, Amplitude (g s) ∧ Amplitude (weightAmp (labelWeight 1) (g s)))
    (hd : ∀ s ∈ uIcc r t, HasDerivAt (fun b => ampLp (f b)) (ampLp (g s)) s)
    (hdw : ∀ s ∈ uIcc r t, HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) (g s))) s)
    (hθ : ∀ s ∈ uIcc r t, HasDerivAt θ (θ' s) s)
    (hv : ∀ s ∈ uIcc r t, HasDerivAt v (v' s) s)
    (hz : ∀ s ∈ uIcc r t, Graph ((S.fock c.hbar).energy.power 1) (v s) (z s))
    (A : ℝ → Spectrum x.H)
    (hA : ∀ s ∈ uIcc r t, Stone (A s) (fun b => S.displacement (b • g s)))
    (hy : ∀ s ∈ uIcc r t, Graph (A s).operator (v s) (y s))
    (ha : ∀ s ∈ uIcc r t,
      Graph x.D.energy.operator (T (S.displacement (f s) (v s))) (T (S.displacement (f s) (a s))))
    {C : ℝ} (hC : ∀ s ∈ uIcc r t,
      ‖v' s + Complex.I • (y s + (pairAmp (f s) (g s)).im • v s) +
        (Complex.I * (θ' s : ℂ)) • v s + (Complex.I * (L / c.hbar : ℝ)) • a s‖ ≤ C) :
    ‖cis (θ t) • T (S.displacement (f t) (v t)) -
      x.wait (L*(t-r)) (cis (θ r) • T (S.displacement (f r) (v r)))‖ ≤ |t-r| * C := by
  let frame (s : ℝ) (u : x.H.E) := cis (θ s) • T (S.displacement (f s) u)
  let drift (s : ℝ) := v' s + Complex.I • (y s + (pairAmp (f s) (g s)).im • v s) +
    (Complex.I * (θ' s : ℂ)) • v s
  have hP (s : ℝ) (hs : s ∈ uIcc r t) :
      HasDerivAt (fun b => frame b (v b)) (frame s (drift s)) s :=
    marked_frame_derivative x S T (hθ s hs)
      (marked_moving_displacement_derivative S c.quantum hf hw (hg s hs).1 (hg s hs).2
        (hd s hs) (hdw s hs) (hv s hs) (hz s hs) (hA s hs) (hy s hs))
  apply marked_wait_residual_bound x L r t hP
    (fun s hs => graphMem.mpr (x.D.energy.operator.graph.smul_mem (cis (θ s)) (graphMem.mp (ha s hs))))
  intro s hs
  change ‖frame s (drift s) + (Complex.I * (L / c.hbar : ℝ)) • frame s (a s)‖ ≤ C
  have he : frame s (drift s) + (Complex.I * (L / c.hbar : ℝ)) • frame s (a s) =
      frame s (drift s + (Complex.I * (L / c.hbar : ℝ)) • a s) := by
    simp only [frame, map_add, map_smul, smul_add, smul_smul, mul_comm]
  rw [he]
  simpa only [frame, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_exp_I_mul_ofReal, cis, one_mul] using hC s hs

end QG.Scalar.Fields

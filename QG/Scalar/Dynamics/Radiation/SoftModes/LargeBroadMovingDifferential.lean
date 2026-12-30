import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDerivative
import QG.Scalar.Fields.Operators.MarkedWaitMovingFrame

noncomputable section

open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private marked_frame_derivative from QG.Scalar.Fields.Operators.MarkedWaitMovingFrame
open private orbit_graph from QG.Boson.Propagation
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Differentiate a phase-corrected moving displacement after transport by
the signed Stone orbit. The weighted derivative concerns only label increments. -/
theorem broad_moving_differential {c : Constants} (x : Realized c) (S : Sectors x.H)
    (T : Unitary x.H x.H) {E : Spectrum x.H} {V : ℝ → Unitary x.H x.H} (hV : Stone E V)
    (κ t s : ℝ) {θ : ℝ → ℝ} {f : ℝ → Amp} {g : Amp} {v : ℝ → x.H.E}
    {v' : x.H.E} {β : ℝ}
    (hf : ∀ q, Amplitude (f q)) (hg : Amplitude g)
    (hg' : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp g) s)
    (hw : ∀ b, Amplitude (weightAmp (labelWeight 1) (f b - f s)))
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b - f s)))
      (ampLp (weightAmp (labelWeight 1) g)) s)
    (hθ : HasDerivAt θ β s) (hv : HasDerivAt v v' s)
    {A : Spectrum x.H} {z y a : x.H.E} (hA : Stone A (fun b => S.displacement (b • g)))
    (hz : Graph ((S.fock c.hbar).energy.power 1) (v s) z)
    (hy : Graph A.operator (v s) y)
    (ha : Graph E.operator (T (S.displacement (f s) (v s))) (T (S.displacement (f s) a))) :
    let frame (q : ℝ) (u : x.H.E) := cis (θ q) • T (S.displacement (f q) u)
    let d := v' + Complex.I • (y + (pairAmp (f s) g).im • v s) +
      (Complex.I * (β : ℂ)) • v s - (Complex.I * (κ : ℂ)) • a
    HasDerivAt (fun q => V (κ * (t - q)) (frame q (v q))) (V (κ * (t - s)) (frame s d)) s := by
  intro frame d
  let rate (q : ℝ) := κ * (t - q)
  let drift := v' + Complex.I • (y + (pairAmp (f s) g).im • v s) +
    (Complex.I * (β : ℂ)) • v s
  have hCont (u : x.H.E) : ContinuousAt (fun q => V (rate q) u) s :=
    ((response_stone_continuous hV u).comp (by unfold rate; fun_prop)).continuousAt
  have hFrame : HasDerivAt (fun q => frame q (v q)) (frame s drift) s :=
    marked_frame_derivative x S T hθ
      (broad_displacement_derivative S c.quantum hf hg hg' hd hw hdw hv hz hA hy)
  have ha' : Graph E.operator (frame s (v s)) (frame s a) :=
    graphMem.mpr (E.operator.graph.smul_mem (cis (θ s)) (graphMem.mp ha))
  have hRate : HasDerivAt rate (-κ) s := by
    simpa only [rate, id_eq, mul_neg, mul_one] using
      ((hasDerivAt_id s).const_sub t).const_mul κ
  have hOrbit := (orbit_graph hV (response_stone_group hV) ha' (rate s)).1.scomp s hRate
  change HasDerivAt (fun q => V (rate q) (frame s (v s)))
    ((-κ) • (Complex.I • V (rate s) (frame s a))) s at hOrbit
  have hTotal := response_moving_clock_deriv (fun q => V (rate q)) hCont hFrame hOrbit
  have hFrameSub : frame s d = frame s drift - (Complex.I * (κ : ℂ)) • frame s a := by
    change frame s (drift - (Complex.I * (κ : ℂ)) • a) = _
    simp only [frame, map_sub, map_smul, smul_sub, smul_smul, mul_comm]
  have hResidual :
      (-κ) • (Complex.I • V (rate s) (frame s a)) + V (rate s) (frame s drift) =
        V (rate s) (frame s d) := by
    rw [hFrameSub, map_sub, (V (rate s)).map_smul (Complex.I * (κ : ℂ)) (frame s a),
      ← Complex.coe_smul, smul_smul, Complex.ofReal_neg, neg_mul, neg_smul,
      mul_comm (κ : ℂ) Complex.I, sub_eq_add_neg, add_comm]
  exact hResidual ▸ hTotal

end QG.Scalar.Dynamics.Radiation

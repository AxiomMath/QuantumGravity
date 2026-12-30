import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLiftLadders
import QG.Scalar.Fields.Operators.Translate

/-! The contraction is the scalar in the Weyl commutation law. -/

noncomputable section

open Filter ContinuousLinearMap
open QG.ScalarModel (Amp Amplitude Hilbert Spectrum Stone PartialOp Graph pairAmp)
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory

open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

private theorem graph_smul {H : Hilbert} {T : PartialOp H} (c : ℂ) {u v : H.E}
    (hu : Graph T u v) : Graph T (c • u) (c • v) :=
  graphMem.mpr (T.graph.smul_mem c (graphMem.mp hu))

private theorem graph_add {H : Hilbert} {T : PartialOp H} {u v x y : H.E}
    (hu : Graph T u x) (hv : Graph T v y) : Graph T (u+v) (x+y) :=
  graphMem.mpr (T.graph.add_mem (graphMem.mp hu) (graphMem.mp hv))

private theorem graph_sub {H : Hilbert} {T : PartialOp H} {u v x y : H.E}
    (hu : Graph T u x) (hv : Graph T v y) : Graph T (u-v) (x-y) :=
  graphMem.mpr (T.graph.sub_mem (graphMem.mp hu) (graphMem.mp hv))

private theorem ordinary_stone_commutator {H : Hilbert} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) {X Y : Spectrum H}
    (hX : Stone X (fun t : ℝ => S.displacement (t • f)))
    (hY : Stone Y (fun t : ℝ => S.displacement (t • g)))
    {v x y z : H.E} (hx : Graph X.operator v x)
    (hy : Graph Y.operator v y) (hz : Graph Y.operator x z) :
    Graph X.operator y (z + (-Complex.I * (2 * (pairAmp g f).im : ℝ)) • v) := by
  let c : ℝ := 2 * (pairAmp g f).im
  let F (t : ℝ) := S.displacement (t • g) v
  let G (t : ℝ) := S.displacement (t • g) (x + (t * c) • v)
  have hF : HasDerivAt F (Complex.I • y) 0 := (hY.2 v y).mpr hy
  have hLin : HasDerivAt (fun t : ℝ => x + (t*c) • v) (c • v) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const c).smul_const v).const_add x
  have hG : HasDerivAt G (Complex.I • z + c • v) 0 := by
    have hd := response_moving_clock_deriv (fun t : ℝ => S.displacement (t • g))
      (fun u => (ordinary_continuous S hg u).continuousAt) hLin
      (by simpa only [zero_mul, zero_smul, add_zero] using (hY.2 x z).mpr hz)
    simpa only [zero_smul, S.displacement_zero] using hd
  have hFG (t : ℝ) : Graph X.operator (F t) (G t) := by
    have hPhase : 2 * (pairAmp (t • g) f).im = t * c := by
      change 2 * (pairAmp ((t : ℂ) • g) f).im = _
      rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      unfold c
      ring
    have h := weyl_graph (W := S.displacement) (fun {_ _} ha hb u => S.displacement_mul ha hb u)
      S.displacement_zero hX hf (line_valid hg t) hx
    rw [hPhase] at h
    exact h
  have hDeriv : Graph X.operator (Complex.I • y) (Complex.I • z + c • v) := by
    apply graphMem.mpr
    apply (multClosed X freqMeas).mem_of_tendsto (hF.tendsto_slope_zero.prodMk_nhds hG.tendsto_slope_zero)
    apply Eventually.of_forall
    intro t
    simp only [zero_add]
    exact graphMem.mp (graph_smul (t⁻¹ : ℝ) (graph_sub (hFG t) (hFG 0)))
  have h := graph_smul (-Complex.I) hDeriv
  rw [smul_add, smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul] at h
  change Graph X.operator y (z + (-Complex.I) • ((c : ℂ) • v)) at h
  rw [smul_smul] at h
  exact h

/-- The normalized ladders have the exact scalar contraction whenever
both intermediate outputs lie on their two maximal Stone graphs. -/
theorem oneDateLadder_sameLabel_CCR {H : Hilbert} {S : Sectors H} {f : Amp} (hf : Amplitude f)
    (L : OneDateLadder S f) {v a b aa ba ab bb : H.E}
    (hv : L.graph v a b) (ha : L.graph a aa ba) (hb : L.graph b ab bb) :
    ab = ba + pairAmp f f • v := by
  obtain ⟨x, y, hx, hy, haX, hbX⟩ := hv
  obtain ⟨xa, ya, hxa, hya, haa, hba⟩ := ha
  obtain ⟨xb, yb, hxb, hyb, hab, hbb⟩ := hb
  have hY : y = a+b := by rw [haX, hbX]; module
  have hi (z : H.E) : Complex.I • (Complex.I • z) = -z := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hX : x = Complex.I • (a-b) := by
    rw [haX, hbX]
    simp only [smul_sub, smul_add, smul_comm Complex.I (1/2 : ℂ), hi]
    module
  have hYX : Graph L.Y.operator x (Complex.I • (ya-yb)) := by
    rw [hX]
    exact graph_smul _ (graph_sub hya hyb)
  have hXY : Graph L.X.operator y (xa+xb) := by
    rw [hY]
    exact graph_add hxa hxb
  have he := graphUnique hXY
    (ordinary_stone_commutator S hf (amplitude_smul Complex.I hf) L.horizontal L.vertical hx hy hYX)
  have hScalar : (-Complex.I * (2 * (pairAmp (Complex.I • f) f).im : ℝ)) =
      (2 * Complex.I) * pairAmp f f := by
    rw [pair_smul_left, Complex.conj_I, pair_norm_sq hf]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      neg_zero, zero_mul, zero_add, neg_one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    push_cast
    ring
  rw [hScalar] at he
  calc
    ab = ba + (1/2 : ℂ) • (yb - ya - Complex.I • (xa+xb)) := by rw [hab, hba]; module
    _ = _ := by
      rw [he]
      simp only [smul_add, hi, smul_smul]
      have hScalar' : Complex.I * (2 * Complex.I * pairAmp f f) = -2 * pairAmp f f := by
        calc
          _ = 2 * (Complex.I * Complex.I) * pairAmp f f := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      rw [hScalar']
      module

end QG.Scalar.Laboratory

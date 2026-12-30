import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeInsertion
import QG.Scalar.Fields.Operators.MarkedReachedRms
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The field reading on the true transported vacuum at every moving mark. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Recognition QG.Spectral Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

theorem JointColumn.sublinear {v : ℕ → H.E} (hv : JointColumn E L v)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) :
    Tendsto (fun n => ‖v n‖ / L n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hv 0 (1/2) (by norm_num)
  have hlim : Tendsto (fun n => C * L n ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hL).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (hp n).le) ?_ hlim
  filter_upwards [h] with n hn
  obtain ⟨u,hu,huN⟩ := hn
  rw [Nat.cast_zero, powerZero] at hu
  rw [hu, show (-(1/2) : ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub (hp n), Real.rpow_one,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right huN (hp n).le

variable {c : Constants} {x : Realized c} {w : Field x}
    {S : Sectors x.H} {A : Shear c} {B : WhiteBasis} {e : Canonical.Background x}
    {T : History → Tangent} {U : Set History}

private theorem fitted_pairing {f : Amp} (hf : Probe c f) {y z : ℕ → Amp}
    (hy : ∀ n, Amplitude (y n)) (hz : ∀ n, Amplitude (z n))
    (hl : Tendsto (fun n => normAmp (y n - z n)) atTop (𝓝 0)) :
    Tendsto (fun n => |ell c f (y n) - ell c f (z n)|) atTop (𝓝 0) := by
  have hA : Amplitude (toAmp c f) := by
    have he : toAmp c f = probeWeight c 0 f - f := by
      funext k
      simp only [probeWeight, toAmp, weightedAmp, Pi.sub_apply, pow_zero, one_mul,
        add_smul, one_smul, add_sub_cancel_left]
    exact he.symm ▸ amplitude_sub (hf.2 0) hf.1
  have hlim := (hl.mul_const (normAmp (toAmp c f))).const_mul 2
  rw [zero_mul,mul_zero] at hlim
  apply squeeze_zero (fun _ => abs_nonneg _) _ hlim
  intro n
  rw [ell, ell, ← mul_sub, ← Complex.sub_im, ← pair_sub_left (hy n) (hz n) hA,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (pair_bound (amplitude_sub (hy n) (hz n)) hA)) (by norm_num)

/-- The moving cut column itself is the input to the measured graph.
The uniform scalar error uses only the original energy norm. -/
theorem field_rms_of_transport (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (hU : Canonical.GoodFamily e U) (ht : FamilyTransport w e S T U)
    {f : Amp} (hf : Probe c f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, MarkedFieldRms w e L ε d f := by
  refine eventually_marked (U := U) Mark (fun L h =>
    rms (w.Φ (responseProbe L f)) (run w L h x.o) (ell c f (Canonical.follow e h)) ε) ?_
  intro L d h hL hp hd hm
  obtain ⟨y,V,hy,hlim,hA,hMove,_⟩ := ht L d h hL hp hd hm
  have hZ (n : ℕ) : Amplitude (Canonical.follow e (h n)) :=
    (amplitude_norm_of_X ((regular_mark_bound e
      (regular_of_goodFamily e hU (hd n)) (hm n)).1 2)).1
  have hScalar := fitted_pairing hf hy hZ hlim
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hv : JointColumn (S.jointEnergy c.hbar 1) L (fun _ => x.o) := by
    rw [ho]
    exact JointColumn.vacuum S c.hbar hL
  obtain ⟨_,b,hb,hGraph,_⟩ := cutInsertions w hx hF L hL hp f hf _ (hMove.forward _ hv)
  have hSmall := (hb.sublinear hL hp).add hScalar
  rw [zero_add] at hSmall
  filter_upwards [hGraph, hSmall.eventually_lt_const hε] with n hn hn'
  have hShift := marked_physical_displaced_graph w A S B hx (hp n) hf.1 (hA n) hn.2
  let R := run w (L n) (h n)
  let Q := cutFrame w (L n) (y n)
  have he : Q (cutRun w (L n) (h n) (y n) x.o) = R x.o := by
    simp only [cutRun, LinearIsometryEquiv.trans_apply, R, Q,
      LinearIsometryEquiv.apply_symm_apply, cutEntry_vacuum hJ (hp n)]
  change Graph _ (Q (cutRun w (L n) (h n) (y n) x.o)) (Q (b n)) at hShift
  rw [he] at hShift
  have hG : Graph (w.Φ (responseProbe (L n) f)).operator (R x.o - R x.o) 0 := by
    rw [sub_self]
    exact graphMem.mpr (Submodule.zero_mem _)
  refine marked_rms_of_comparison w (hp n) hf.1
    ((R.norm_map x.o).trans (vacuum_norm x)) hShift hG ?_
  simpa only [R, LinearIsometryEquiv.norm_map, norm_zero, add_zero, sub_self, mul_zero] using hn'

end QG.Scalar.Dynamics.Einstein

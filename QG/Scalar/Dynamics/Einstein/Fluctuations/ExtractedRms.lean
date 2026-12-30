import QG.Scalar.Dynamics.Einstein.Fluctuations.ExtractedTransport
import QG.Scalar.Dynamics.Einstein.MarkedWords.TransportRms

/-! Uniform marked field readings from transport along strict subsequences. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition QG.Spectral Geometry.Dirichlet
open private fitted_pairing from QG.Scalar.Dynamics.Einstein.MarkedWords.TransportRms

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {S : Sectors x.H} {A : Shear c} {B : WhiteBasis} {e : Canonical.Background x}
    {T : History → Tangent} {U : Set History}

/-- The transported vacuum supplies the field reading on the extracted
sequence. The failure-sequence test gives a uniform bound over marks. -/
theorem field_rms_of_extracted (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (hU : Canonical.GoodFamily e U) (ht : ExtractedTransport w e S T U)
    {f : Amp} (hf : Probe c f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, MarkedFieldRms w e L ε d f := by
  refine eventually_marked_extract (U := U) Mark (fun L h =>
    rms (w.Φ (responseProbe L f)) (run w L h x.o) (ell c f (Canonical.follow e h)) ε) ?_
  intro L d h hL hp hd hm
  obtain ⟨φ, hφ, y, V, hy, hlim, hA, hMove, _⟩ := ht L d h hL hp hd hm
  refine ⟨φ, hφ, ?_⟩
  let L' := L ∘ φ
  let h' := h ∘ φ
  have hL' : Tendsto L' atTop atTop := hL.comp hφ.tendsto_atTop
  have hp' (n : ℕ) : 0 < L' n := hp (φ n)
  have hZ (n : ℕ) : Amplitude (Canonical.follow e (h' n)) :=
    (amplitude_norm_of_X ((regular_mark_bound e
      (regular_of_goodFamily e hU (hd (φ n))) (hm (φ n))).1 2)).1
  have hScalar := fitted_pairing hf hy hZ hlim
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hv : JointColumn (S.jointEnergy c.hbar 1) L' (fun _ => x.o) := by
    rw [ho]
    exact JointColumn.vacuum S c.hbar hL'
  obtain ⟨_, b, hb, hGraph, _⟩ := cutInsertions w hx hF L' hL' hp' f hf _ (hMove.forward _ hv)
  have hSmall := (hb.sublinear hL' hp').add hScalar
  rw [zero_add] at hSmall
  filter_upwards [hGraph, hSmall.eventually_lt_const hε] with n hn hn'
  change rms (w.Φ (responseProbe (L' n) f)) (run w (L' n) (h' n) x.o)
    (ell c f (Canonical.follow e (h' n))) ε
  have hShift := marked_physical_displaced_graph w A S B hx (hp' n) hf.1 (hA n) hn.2
  let R := run w (L' n) (h' n)
  let Q := cutFrame w (L' n) (y n)
  have he : Q (cutRun w (L' n) (h' n) (y n) x.o) = R x.o := by
    simp only [cutRun, LinearIsometryEquiv.trans_apply, R, Q,
      LinearIsometryEquiv.apply_symm_apply, cutEntry_vacuum hJ (hp' n)]
  change Graph _ (Q (cutRun w (L' n) (h' n) (y n) x.o)) (Q (b n)) at hShift
  rw [he] at hShift
  have hG : Graph (w.Φ (responseProbe (L' n) f)).operator (R x.o - R x.o) 0 := by
    rw [sub_self]
    exact graphMem.mpr (Submodule.zero_mem _)
  refine marked_rms_of_comparison w (hp' n) hf.1
    ((R.norm_map x.o).trans (vacuum_norm x)) hShift hG ?_
  simpa only [R, LinearIsometryEquiv.norm_map, norm_zero, add_zero, sub_self, mul_zero] using hn'

end QG.Scalar.Dynamics.Einstein

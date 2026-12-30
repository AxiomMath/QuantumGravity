import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Fields.Reconstruction.SourceFlight

/-! Forward and return comparisons along a single signed segment.
An expansion can depend on the required accuracy. Only its leading
term is used for the limiting unitary. -/

noncomputable section
open Filter Set
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Fields Boson
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

def cutWait (w : Field x) (L t : ℝ) (y z : Amp) : Unitary x.H x.H :=
  ((cutFrame w L y).trans (x.wait (L*t))).trans (cutFrame w L z).symm

/-- Compare a path with the installed generator, keeping the two errors
of identification at the actual end dates. -/
def SegmentDefect (x : Realized c) (L t : ℝ) (u v : x.H.E) (δ : ℝ) : Prop :=
  ∃ (p p' k : ℝ → x.H.E) (R : ℝ),
    (∀ s ∈ uIcc 0 t, HasDerivAt p (p' s) s ∧ Graph x.D.energy.operator (p s) (k s) ∧
      ‖p' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
    ‖u - p 0‖ + |t| * R + ‖p t - v‖ ≤ δ

theorem SegmentDefect.wait {L t δ : ℝ} {u v : x.H.E}
    (h : SegmentDefect x L t u v δ) : ‖x.wait (L*t) u - v‖ ≤ δ := by
  obtain ⟨p, p', k, R, hPath, hBudget⟩ := h
  have hBound : ‖x.wait (L*t) (p 0) - p t‖ ≤ |t| * R := by
    rw [norm_sub_rev]
    simpa only [sub_zero] using marked_wait_residual_bound x L 0 t
      (fun s hs => (hPath s hs).1) (fun s hs => (hPath s hs).2.1)
      (fun s hs => (hPath s hs).2.2)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (p t) _).trans
  refine le_trans (add_le_add ?_ le_rfl) hBudget
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.wait (L*t) (p 0)) _).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact add_le_add le_rfl hBound

/-- Polynomial graph control on the exact cut wait, from the laboratory
orders and the unweighted amplitude moments of its two centres. -/
def WaitPowers (w : Field x) (S : Sectors x.H) (L t : ℕ → ℝ) (y z : ℕ → Amp) : Prop :=
  let E := S.jointEnergy c.hbar 1
  ∀ v, JointColumn E L v →
    PolynomialColumn E L (fun n => cutWait w (L n) (t n) (y n) (z n) (v n))

/-- The moving expansion on a signed wait in `sp:II:dy:transport` and `sp:II:faces`. An
accuracy-dependent correction to the leading unitary gives arbitrary Hilbert accuracy with
controlled coefficients, including the scalar phase. -/
def WaitExpansion (w : Field x) (S : Sectors x.H) (L t : ℕ → ℝ)
    (y z : ℕ → Amp) (V : ℕ → Unitary x.H x.H) : Prop :=
  let E := S.jointEnergy c.hbar 1
  (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) ∧
    ∀ v, JointColumn E L v → ∀ a > (0 : ℝ), ∃ u, JointColumn E L u ∧
      ∀ᶠ n in atTop, SegmentDefect x (L n) (t n)
        (cutFrame w (L n) (y n) (v n))
        (cutFrame w (L n) (z n) (V n (v n) - (L n : ℂ)⁻¹ • u n)) (L n ^ (-a))

variable {w : Field x} {S : Sectors x.H} {L t : ℕ → ℝ} {y z : ℕ → Amp}
    {V : ℕ → Unitary x.H x.H}

/-- Reverse the traversal at the reached endpoints. The graph prices
of the installed group are used in both orientations. One forward
Schrödinger expansion and the inverse leading unitary suffice. -/
theorem wait_transport (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hPower : WaitPowers w S L t y z)
    (hReturn : WaitPowers w S L (fun n => -t n) z y)
    (hFor : WaitExpansion w S L t y z V) :
    JointTransport (S.jointEnergy c.hbar 1) L
      (fun n => cutWait w (L n) (t n) (y n) (z n)) V := by
  apply transport_of_forward_expansion (S.joint_nonnegative c.quantum zero_le_one)
    hL hp hPower _ hFor.1 hFor.2.1
  · intro v hv a ha
    obtain ⟨u, hu, hPath⟩ := hFor.2.2 v hv a ha
    refine ⟨u, hu, ?_⟩
    filter_upwards [hPath] with n hn
    rw [← (cutFrame w (L n) (z n)).norm_map
      (cutWait w (L n) (t n) (y n) (z n) (v n) - _), map_sub]
    simp only [cutWait, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact hn.wait
  · intro v hv
    have he (n : ℕ) : (cutWait w (L n) (t n) (y n) (z n)).symm (v n) =
        cutWait w (L n) (-t n) (z n) (y n) (v n) := by
      change (cutFrame w (L n) (y n)).symm
        ((x.wait (L n * t n)).symm (cutFrame w (L n) (z n) (v n))) =
        (cutFrame w (L n) (y n)).symm
          (x.wait (L n * -t n) (cutFrame w (L n) (z n) (v n)))
      rw [physicalWait_symm, mul_neg]
    simp only [he]
    exact hReturn v hv

end QG.Scalar.Dynamics.Einstein

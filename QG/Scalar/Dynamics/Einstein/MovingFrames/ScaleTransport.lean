import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Dynamics.Einstein.MovingFrames.ShiftedMark
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

/-! Two orientations of the comparison between the actual clock
and the free clock in particle coordinates, on the normalized graphs. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}

structure ScaleTransport (E : Spectrum H) (s : ResponseScale)
    (U V : ℕ → Unitary H H) : Prop where
  forward : ∀ {p u v}, ScalePair E s p u v →
    ScalePair E s p (fun n => U n (u n)) (fun n => V n (v n))
  backward : ∀ {p u v}, ScalePair E s p u v →
    ScalePair E s p (fun n => (U n).symm (u n)) (fun n => (V n).symm (v n))

variable {U V U' V' : ℕ → Unitary H H}

theorem ScaleTransport.trans (h : ScaleTransport E s U V) (k : ScaleTransport E s U' V') :
    ScaleTransport E s (fun n => (U n).trans (U' n)) (fun n => (V n).trans (V' n)) :=
  ⟨fun h₀ => k.forward (h.forward h₀), fun h₀ => h.backward (k.backward h₀)⟩

theorem ScaleTransport.congr (h : ScaleTransport E s U V)
    (hu : U =ᶠ[atTop] U') (hv : V =ᶠ[atTop] V') : ScaleTransport E s U' V' := by
  constructor
  · intro p u v hp
    exact (h.forward hp).congr (hu.mono fun n e => by simp only [e]) (hv.mono fun n e => by simp only [e])
  · intro p u v hp
    exact (h.backward hp).congr (hu.mono fun n e => by simp only [e]) (hv.mono fun n e => by simp only [e])

theorem ScaleTransport.phase (E : Spectrum H) (s : ResponseScale)
    (h : ∀ᶠ n in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v, U n v = z • v) :
    ScaleTransport E s U U := by
  classical
  have hz (n : ℕ) : ∃ z : ℂ, ‖z‖ = 1 ∧
      ((∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v, U n v = a • v) → ∀ v, U n v = z • v) := by
    by_cases he : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v, U n v = a • v
    · obtain ⟨a,ha,ha'⟩ := he
      exact ⟨a,ha,fun _ => ha'⟩
    · exact ⟨1,norm_one,fun e => (he e).elim⟩
  choose z hn he using hz
  have fwd : ∀ᶠ n in atTop, ∀ v, U n v = z n • v := h.mono he
  have rev : ∀ᶠ n in atTop, ∀ v, (U n).symm v = (z n)⁻¹ • v := by
    filter_upwards [fwd] with n h v
    apply (U n).injective
    have hnz : z n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    rw [LinearIsometryEquiv.apply_symm_apply, h, smul_smul, mul_inv_cancel₀ hnz, one_smul]
  constructor
  · intro p u v hp
    exact (hp.smul (a := z) zero_le_one (.of_forall fun n => (hn n).le)).congr
      (fwd.mono fun n k => (k _).symm) (fwd.mono fun n k => (k _).symm)
  · intro p u v hp
    exact (hp.smul (a := fun n => (z n)⁻¹) zero_le_one
      (.of_forall fun n => by rw [norm_inv, hn, inv_one])).congr
      (rev.mono fun n k => (k _).symm) (rev.mono fun n k => (k _).symm)

variable {c : Constants} {x : Realized c}

/-- Frame of the chosen prefix with the fitted displacement removed. -/
def responseCutPrefix (w : Field x) (W : ℝ → Unitary x.H x.H)
    (L b : ℝ) (d : History) (y : Amp) : Unitary x.H x.H :=
  (responseClockFrame w W L b d).trans (cutFrame w L y).symm

def responseCutStep (w : Field x) (W : ℝ → Unitary x.H x.H)
    (L t : ℝ) (y z : Amp) : Unitary x.H x.H :=
  ((cutFrame w L y).trans (W (L*t))).trans (cutFrame w L z).symm

end QG.Scalar.Fields

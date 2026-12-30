import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
import QG.Scalar.Dynamics.Einstein.MovingFrames.ColumnEntry

/-! Moving-frame estimates for the incident energy balls in `sp:II:small-columns`. The
energy spectrum here is independent of the count, which can be arbitrarily large on each of
these balls. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open private run_take_step from QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_smul)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

/-- A price only along the forward signed waits of a given history.
The first centre of each wait is after adding the actual scaled impulse. -/
def ResponseFlight (w : Field x) (L b : ℕ → ℝ) (d : History)
    (Y : ℕ → History → Amp) : Prop :=
  (∀ n, Y n [] = 0) ∧
  (∀ i ≤ d.length, ∀ᶠ n in atTop, Amplitude (toAmp c (Y n (d.take i)))) ∧
  ∀ i < d.length, ∀ v, JointColumn x.F.energy L v →
    JointColumn x.F.energy L (fun n =>
      let h := scaled (b n) d
      cutWait w (L n) (waitTime h i)
        (Y n (d.take i) + energyData c (h[i]?.getD (0,0)).1)
        (Y n (d.take (i+1))) (v n))

/-- Physical incoming wave followed by the exact marked history and
the inverse frame of the fitted cut centre. -/
def responseReached (w : Field x) (L b : ℕ → ℝ) (d : History)
    (Y : ℕ → History → Amp) (n : ℕ) : Unitary x.H x.H :=
  ((x.F.scaling (L n)).trans (run w (L n) (scaled (b n) d))).trans
    (cutFrame w (L n) (Y n d)).symm

theorem ResponseFlight.reached {w : Field x} {L b : ℕ → ℝ} {d : History}
    {Y : ℕ → History → Amp} (h : ResponseFlight w L b d Y)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis} (hx : x.θ.boundary = A.boundary S B)
    (hL : Tendsto L atTop atTop) (hJ : ComovingPrice x x.J.symm)
    (v : ℕ → x.H.E) (hv : JointColumn x.F.energy L v) :
    JointColumn x.F.energy L (fun n => responseReached w L b d Y n (v n)) := by
  let u (i n : ℕ) := (cutFrame w (L n) (Y n (d.take i))).symm
    (run w (L n) ((scaled (b n) d).take i) (x.F.scaling (L n) (v n)))
  have hPrefix (i : ℕ) (hi : i ≤ d.length) : JointColumn x.F.energy L (u i) := by
    induction i with
    | zero =>
      simp only [u, List.take_zero, h.1, cutFrame_zero w A S B hx, emptyRun]
      exact response_column_entry hL hJ hv
    | succ i ih =>
      let label (n : ℕ) := ((scaled (b n) d)[i]?.getD (0,0)).1
      let after (n : ℕ) := Y n (d.take i) + energyData c (label n)
      let q (n : ℕ) := (cutFrame w (L n) (after n)).symm
        (w.W (L n • dilate (L n) (amplitude c.hbar (label n)))
          (run w (L n) ((scaled (b n) d).take i) (x.F.scaling (L n) (v n))))
      have hBefore := ih (Nat.le_of_succ_le hi)
      have hKick : JointColumn x.F.energy L q := by
        intro m p hp
        obtain ⟨C,hC,hBound⟩ := hBefore m p hp
        refine ⟨C,hC,?_⟩
        filter_upwards [hL.eventually_gt_atTop 0, h.2.1 i (Nat.le_of_succ_le hi), hBound]
          with n hn hy hu
        obtain ⟨ω,hω,he⟩ := cutFrame_kick w A S B hx hn hy (label n)
        have hq : q n = ω • u i n := by
          have hr := he (u i n)
          simp only [u, LinearIsometryEquiv.apply_symm_apply] at hr
          dsimp only [q,after]
          rw [hr, map_smul, LinearIsometryEquiv.symm_apply_apply]
        rw [hq]
        simpa only [hω,one_mul] using bound_smul ω hu
      have hWait := h.2.2 i hi q hKick
      simpa only [u, run_take_step w hx, cutWait, LinearIsometryEquiv.trans_apply, q,
        LinearIsometryEquiv.apply_symm_apply, after, label] using hWait
  have hTake (n : ℕ) : (scaled (b n) d).take d.length = scaled (b n) d :=
    List.take_of_length_le (by simp [scaled])
  simpa only [u, responseReached, LinearIsometryEquiv.trans_apply, List.take_length, hTake]
    using hPrefix d.length le_rfl

end QG.Scalar.Fields

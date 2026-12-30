import QG.Scalar.Dynamics.Einstein.Rotations.RotationCuts
import QG.Scalar.Dynamics.Einstein.Response.FreeDerivStep
import QG.Scalar.Dynamics.Einstein.Response.FitDerivStep
import QG.Scalar.Dynamics.Einstein.Rotations.FitKickCoordinates

/-! Exact first variation at vacuum. Both displaced rotations are
tangent to the identity. The signed flight is the physical free one. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_zero)

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {A : Shear c} {U : Unitary x.H x.H}
    {a : TestsAtMarks} {L r : ℕ → ℝ} {K : ℝ} {Y : ℕ → History → ℝ → Amp}

theorem ResponseRotations.first (h : ResponseRotations x A S U a L r K Y)
    (e : Canonical.Background x) (hr : ∀ᶠ n in atTop, 0 < r n)
    (mark : History × Label) (hm : mark ∈ a) :
    let Z := fun n u => coordinates 0 (Y n mark.1 u)
    let E := fun u => coordinates 0 (Canonical.follow e (scaled u mark.1))
    ∀ᶠ n in atTop, Z n 0 = E 0 ∧ deriv (Z n) 0 = deriv E 0 := by
  intro Z E
  let d := mark.1
  let z (i n : ℕ) (t : ℝ) := coordinates 0 (Y n (d.take i) t)
  let F (i : ℕ) (t : ℝ) := coordinates 0 (Canonical.follow e (scaled t (d.take i)))
  obtain ⟨hLabels,hWait⟩ := h.2 mark hm (fun _ => 0)
    (hr.mono fun _ hn => by rw [abs_zero]; exact hn.le)
  have hFirst (i : ℕ) (hi : i ≤ d.length) :
      ∀ᶠ n in atTop, z i n 0 = 0 ∧ HasDerivAt (z i n) (deriv (F i) 0) 0 := by
    induction i with
    | zero =>
      refine .of_forall fun n => ?_
      simp only [z,F,List.take_zero,h.1,scaled,List.map_nil,Canonical.follow,List.foldl_nil,
        coordinates_zero,deriv_const']
      exact ⟨trivial,hasDerivAt_const _ _⟩
    | succ i ih =>
      obtain ⟨p,hp,_,_,hIn,hOut⟩ := hWait i hi
      have hY := (hLabels i (Nat.le_of_succ_le hi)).1.smooth
      filter_upwards [ih (Nat.le_of_succ_le hi),hY,hp.smooth,hIn.1,hOut.1]
        with n hn hs hv hI hO
      have hStep : deriv (F (i+1)) 0 = phaseFreeFlight (waitTime d i)
          (deriv (F i) 0 + coordinates 0 (energyData c d[i].1)) :=
        response_free_deriv_step e d hi
      rw [hStep]
      refine response_fit_deriv_step (p := fun t => coordinates 0 (p n t)) _
        hn.1 hn.2 ?_ ?_
      · obtain ⟨C,hC⟩ := hI rfl
        refine ⟨C,?_⟩
        filter_upwards [hs,hC] with t ht hCt
        have hX : X 0 (Y n (d.take i) t) := by simpa only [zero_add] using ht 0
        rw [response_fit_kick_coordinates c hi Y n t hX] at hCt
        exact hCt
      · obtain ⟨C,hC⟩ := hO rfl
        refine ⟨C,?_⟩
        filter_upwards [hv,hC] with t ht hCt
        rw [phaseFreeFlight_coordinates _ (ht 0)]
        simpa only [z,scaleCutEnd,zero_add,d] using hCt
  filter_upwards [hFirst d.length le_rfl] with n hn
  unfold E
  rw [response_history_zero]
  simpa only [z,F,d,List.take_length,Z] using And.intro hn.1 hn.2.deriv

end QG.Scalar.Fields

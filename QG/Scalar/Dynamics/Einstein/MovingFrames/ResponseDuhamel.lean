import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLeading
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseGraphResidual
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseOrders

/-! Duhamel on the moving annuli. Endpoint estimates hold at any
two dates, including reversed dates on the signed segment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {H : Hilbert} {E J : Spectrum H} {s : ResponseScale} {p : ℕ → ℝ} {t : ℝ}

set_option quotPrecheck false in
local notation "Core" => movingEnergyCore J
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ Core
local notation "Auto" => Unitary H H


/-- Integrate a varying column on the joint core against the comparison
evolution. Free-energy graph control of the forcing suffices. -/
theorem response_duhamel (hE : E.nonnegative)
    {T : ℕ → ℝ → EndJ} {V : ℕ → ℝ → ℝ → Auto}
    (hV : ResponsePropagation E t V)
    (hT : ∀ᶠ n in atTop, ResponseEvolution J (T n) (V n))
    {r q : ℕ → ℝ} (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t)
    {x f : ℕ → ℝ → Core}
    (hx : ∀ᶠ n in atTop, x n (r n) = 0 ∧ ∀ a ∈ uIcc 0 t,
      HasDerivAt (fun b => (x n b).1) ((T n a (x n a)).1 + (f n a).1) a)
    (hf : ∀ a : ℕ → ℝ, (∀ n, a n ∈ uIcc 0 t) →
      ScaleColumn E s p (fun n => (f n (a n)).1)) :
    ScaleColumn E s p (fun n => (x n (q n)).1) := by
  have hF (a : ℕ → ℝ) (ha : ∀ n, a n ∈ uIcc 0 t) :=
    hV.apply (hf a ha) ha hq
  have hp := (hf r hr).1
  apply ScaleColumn.of_order hp
  intro m ε hε
  have hU := ScaleColumn.uniform_order (x := fun n a => V n a (q n) (f n a).1)
    hF m (half_pos hε)
  filter_upwards [hT,hx,hU,hp,s.range,((tendsto_rpow_atTop (half_pos hε)).comp
    s.large).eventually_ge_atTop |t|] with n hT hx hU hp hs hLarge
  have hSub := uIcc_subset_uIcc (hr n) (hq n)
  have hBound := response_graph_residual hE hT.identity hT.compose hT.derivative
    (x := x n) (r := r n) (t := q n) (m := m) hx.1
    (fun a ha => ⟨f n a,hx.2 a (hSub ha),hU a (hSub ha)⟩)
  refine bound_enlarge hBound ?_
  have hR := zero_le_one.trans hs.1
  have hl := (zero_lt_one.trans_le hs.1).trans_le hs.2
  have hLen : |q n - r n| ≤ |t| := by
    simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc hSub
  calc
    _ ≤ s.L n^(ε/2) * (s.L n^(ε/2) * p n * s.R n^m) :=
      mul_le_mul_of_nonneg_right (hLen.trans hLarge) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hl,add_halves]

/-- Choose the strong joint-core representative at every date. -/
theorem response_joint_orbit {T : ℕ → ℝ → EndJ} {V : ℕ → ℝ → ℝ → Auto}
    (hT : ∀ᶠ n in atTop, ResponseEvolution J (T n) (V n))
    (r : ℕ → ℝ) (v : ℕ → Core) :
    ∃ x : ℕ → ℝ → Core, ∀ᶠ n in atTop, x n (r n) = v n ∧
      ∀ a, (x n a).1 = V n (r n) a (v n).1 ∧
        HasDerivAt (fun b => (x n b).1) (T n a (x n a)).1 a := by
  choose! x he hd using fun n (hn : ResponseEvolution J (T n) (V n)) a =>
    hn.derivative (r n) a (v n)
  refine ⟨x,?_⟩
  filter_upwards [hT] with n hn
  refine ⟨Subtype.ext ((he n hn _).symm.trans (hn.identity _ _)),fun a =>
    ⟨(he n hn _).symm,?_⟩⟩
  rw [show (fun b => (x n b).1) = (fun b => V n (r n) b (v n).1) from
    funext fun b => (he n hn b).symm]
  exact hd n hn a

end QG.Scalar.Dynamics.Einstein

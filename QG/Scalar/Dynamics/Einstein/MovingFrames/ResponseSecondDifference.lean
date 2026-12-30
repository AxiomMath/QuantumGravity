import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDifference

/-! Second signed variation. The two first insertions act on
difference columns, leaving one symmetric second insertion on
the unperturbed orbit. -/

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


variable (U V W : ResponseDynamics E J t) {r q : ℕ → ℝ}
    {v : ℕ → movingEnergyCore J}

theorem ResponseDynamics.second_difference (hE : E.nonnegative)
    (hV : ResponseInsertion E J s t p (V.gen - U.gen))
    (hW : ResponseInsertion E J s t p (W.gen - U.gen))
    (hSum : ResponseInsertion E J s t (p*p) ((V.gen - U.gen) + (W.gen - U.gen)))
    (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t)
    (hv : ScaleColumn E s 1 (fun n => (v n).1)) :
    let x := fun n b => V.orbit r v n b - U.orbit r v n b
    let y := fun n b => W.orbit r v n b - U.orbit r v n b
    ScaleColumn E s (p*p) (fun n => (x n (q n) + y n (q n)).1) := by
  intro x y
  let z := U.orbit r v
  let A := V.gen - U.gen
  let B := W.gen - U.gen
  let f := fun n b => A n b (x n b) + B n b (y n b) + (A n b + B n b) (z n b)
  apply response_duhamel hE U.graphs U.strong hr hq (x := x+y) (f := f)
  · filter_upwards [U.solution r v,V.solution r v,W.solution r v] with n hu hv hw
    refine ⟨by simp only [Pi.add_apply,x,y,hu.1,hv.1,hw.1,sub_self,add_zero],fun b _ => ?_⟩
    have hEq : U.gen n b (x n b + y n b) + f n b =
        (V.gen n b (V.orbit r v n b) - U.gen n b (U.orbit r v n b)) +
        (W.gen n b (W.orbit r v n b) - U.gen n b (U.orbit r v n b)) := by
      simp only [x,y,f,z,A,B,Pi.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub]
      abel
    rw [← Submodule.coe_add]
    simp only [Pi.add_apply,hEq,Submodule.coe_add,Submodule.coe_sub]
    exact ((hv.2 b).2.sub (hu.2 b).2).add ((hw.2 b).2.sub (hu.2 b).2)
  · intro b hb
    have hx : ScaleColumn E s p (fun n => (x n (b n)).1) := by
      simpa only [mul_one, Pi.sub_apply, x] using U.difference V hE hV hr hb (v := v) hv
    have hy : ScaleColumn E s p (fun n => (y n (b n)).1) := by
      simpa only [mul_one, Pi.sub_apply, y] using U.difference W hE hW hr hb (v := v) hv
    have hz := hSum hb (v := fun n => z n (b n)) (U.price hr hb hv)
    rw [mul_one] at hz
    exact ((hV hb (v := fun n => x n (b n)) hx).add
      (hW hb (v := fun n => y n (b n)) hy)).add hz

end QG.Scalar.Dynamics.Einstein

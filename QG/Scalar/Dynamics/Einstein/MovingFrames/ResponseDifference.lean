import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDuhamel

/-! The first resolvent identity for a pair of signed evolution
families. Control at each moving date suffices for the integral. -/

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


/-- A coefficient on the joint core, acting between normalized
free-energy graphs at each choice of intermediate dates. -/
def ResponseInsertion (E J : Spectrum H) (s : ResponseScale) (t : ℝ) (p : ℕ → ℝ)
    (A : ℕ → ℝ → Module.End ℂ (movingEnergyCore J)) : Prop :=
  ∀ {q : ℕ → ℝ}, (∀ n, q n ∈ uIcc 0 t) → ∀ {a : ℕ → ℝ} {v : ℕ → movingEnergyCore J},
    ScaleColumn E s a (fun n => (v n).1) →
      ScaleColumn E s (p*a) (fun n => (A n (q n) (v n)).1)

/-- The strong joint-core equation and the free marginal belong to
one and the same two-date evolution. -/
structure ResponseDynamics (E J : Spectrum H) (t : ℝ) where
  gen : ℕ → ℝ → Module.End ℂ (movingEnergyCore J)
  flow : ℕ → ℝ → ℝ → Unitary H H
  strong : ∀ᶠ n in atTop, ResponseEvolution J (gen n) (flow n)
  graphs : ResponsePropagation E t flow

namespace ResponseDynamics

variable (U V : ResponseDynamics E J t) {r q : ℕ → ℝ}
    {v : ℕ → movingEnergyCore J} {a : ℕ → ℝ}

/-- One lift of the entire orbit, including the two endpoints. -/
def orbit (r : ℕ → ℝ) (v : ℕ → Core) : ℕ → ℝ → Core :=
  (response_joint_orbit U.strong r v).choose

theorem solution (r : ℕ → ℝ) (v : ℕ → Core) :
    ∀ᶠ n in atTop, U.orbit r v n (r n) = v n ∧
      ∀ b, (U.orbit r v n b).1 = U.flow n (r n) b (v n).1 ∧
        HasDerivAt (fun a => (U.orbit r v n a).1) (U.gen n b (U.orbit r v n b)).1 b :=
  (response_joint_orbit U.strong r v).choose_spec

theorem price (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t)
    (hv : ScaleColumn E s a (fun n => (v n).1)) :
    ScaleColumn E s a (fun n => (U.orbit r v n (q n)).1) :=
  (U.graphs.apply hv hr hq).congr ((U.solution r v).mono fun n hn => (hn.2 (q n)).1.symm)

theorem difference (hE : E.nonnegative)
    (hIns : ResponseInsertion E J s t p (V.gen - U.gen))
    (hr : ∀ n, r n ∈ uIcc 0 t) (hq : ∀ n, q n ∈ uIcc 0 t)
    (hv : ScaleColumn E s a (fun n => (v n).1)) :
    ScaleColumn E s (p*a) (fun n => ((V.orbit r v n - U.orbit r v n) (q n)).1) := by
  let x := V.orbit r v
  let y := U.orbit r v
  let f := fun n b => (V.gen n b - U.gen n b) (x n b)
  apply response_duhamel hE U.graphs U.strong hr hq (x := x - y) (f := f)
  · filter_upwards [V.solution r v,U.solution r v] with n hx hy
    refine ⟨by simp only [Pi.sub_apply,x,y,hx.1,hy.1,sub_self],fun b _ => ?_⟩
    have hEq : U.gen n b (x n b - y n b) + f n b =
        V.gen n b (x n b) - U.gen n b (y n b) := by
      rw [map_sub]
      simp only [f,LinearMap.sub_apply]
      abel
    rw [← Submodule.coe_add]
    simp only [Pi.sub_apply,hEq,Submodule.coe_sub]
    exact ((hx.2 b).2.sub (hy.2 b).2)
  · intro b hb
    exact hIns hb (v := fun n => x n (b n)) (V.price hr hb hv)

end ResponseDynamics

end QG.Scalar.Dynamics.Einstein

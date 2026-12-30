import QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
import QG.Scalar.Scattering.PhaseSpace.Fractions

/-! The actual nonzero marked window supplies the rest-frame energy and angle cuts. -/

noncomputable section
open scoped BigOperators InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

def markedZ (c : Constants) (p : Shell 2) : ℝ :=
  c.vertex * invariantMass (total p)

def markedRho (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  -minkowski (total p) (nullVec (q a)) / (invariantMass (total p))^2

def markedAngle (p : Shell 2) (v u : Space3) : ℝ :=
  1 - ⟪unitDirection (rest (total p) (nullVec v)).2,
    unitDirection (rest (total p) (nullVec u)).2⟫_ℝ

structure MarkedWindowCuts (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) : Prop where
  ceiling : markedZ c p < A.Rs
  softLower : markedZ c p ^ 6 < markedRho p q a
  softUpper : markedRho p q a < markedZ c p ^ 4
  incomingEnergy : ∀ i, invariantMass (total p) / 4 < (rest (total p) (nullVec (p i))).1
  outgoingEnergy : ∀ j, j ≠ a →
    invariantMass (total p) / 4 < (rest (total p) (nullVec (q j))).1
  incomingSoftAngle : ∀ i, 1 < (1 + Real.log (1 / markedZ c p)) * markedAngle p (q a) (p i)
  outgoingSoftAngle : ∀ j, j ≠ a →
    1 < (1 + Real.log (1 / markedZ c p)) * markedAngle p (q a) (q j)
  oppositeAngle : ∀ i j, j ≠ a →
    1 < (1 + Real.log (1 / markedZ c p)) * markedAngle p (p i) (q j)

theorem markedWindow_cuts (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (hm : 0 < invariantMass (total p))
    (hn : markedWindow A c p q a ≠ 0) : MarkedWindowCuts A c p q a := by
  let m := invariantMass (total p)
  let z := markedZ c p
  let ρ := markedRho p q a
  let angleCut := fun v u => A.χ ((1 + Real.log (1 / z)) * markedAngle p v u)
  let hardCut := fun v => A.χ (12 * (rest (total p) (nullVec v)).1 / m - 2)
  change A.zeta (z / A.Rs) * A.χ (ρ / z^6) * A.χ (z^4 / ρ) *
    (∏ i, hardCut (p i) * angleCut (q a) (p i)) *
    (∏ j ∈ Finset.univ.erase a, hardCut (q j) * angleCut (q a) (q j) *
      ∏ i, angleCut (p i) (q j)) ≠ 0 at hn
  have hleft := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hcut := left_ne_zero_of_mul hleft
  have hzeta := left_ne_zero_of_mul hcut
  have hρ₁ := right_ne_zero_of_mul hcut
  have hρ₂ := right_ne_zero_of_mul hleft
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have stepArg (x : ℝ) (hx : A.χ x ≠ 0) : 1 < x :=
    lt_of_not_ge fun h => hx (A.step.2.1 x h)
  have hmz : z < A.Rs := by
    by_contra! he
    have ht : 1 ≤ z / A.Rs := by rwa [le_div_iff₀ A.decreasing.2.2, one_mul]
    exact hzeta (by unfold CollisionData.zeta; rw [A.step.2.2 _ (by linarith), sub_self])
  have hlow : z^6 < ρ := by simpa only [one_mul] using (lt_div_iff₀ (pow_pos hz 6)).mp (stepArg _ hρ₁)
  have hhigh : ρ < z^4 := by
    have hp := (pow_pos hz 6).trans hlow
    simpa only [one_mul] using (lt_div_iff₀ hp).mp (stepArg _ hρ₂)
  have hl (i : Fin 2) : hardCut (p i) * angleCut (q a) (p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hn)) i (Finset.mem_univ _)
  have hr (j : Fin 3) (hj : j ≠ a) : hardCut (q j) * angleCut (q a) (q j) *
      ∏ i, angleCut (p i) (q j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have henergy (v : Space3) (hv : hardCut v ≠ 0) : m / 4 < (rest (total p) (nullVec v)).1 := by
    have he := stepArg _ hv
    change 1 < 12 * (rest (total p) (nullVec v)).1 / m - 2 at he
    have he' : 3 < 12 * (rest (total p) (nullVec v)).1 / m := by linarith
    have ht := (lt_div_iff₀ hm).mp he'
    linarith
  exact ⟨hmz, hlow, hhigh, fun i => henergy _ (left_ne_zero_of_mul (hl i)),
    fun j hj => henergy _ (left_ne_zero_of_mul (left_ne_zero_of_mul (hr j hj))),
    fun i => stepArg _ (right_ne_zero_of_mul (hl i)),
    fun j hj => stepArg _ (right_ne_zero_of_mul (left_ne_zero_of_mul (hr j hj))),
    fun i j hj => stepArg _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (hr j hj)) i (Finset.mem_univ _))⟩

end QG.Scalar.Scattering

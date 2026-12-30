import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Recognition.Positive
import QG.Recognition.NecessaryContinuity

/-! The pin acts in mass units on the original physical energy domain. -/

noncomputable section
open scoped ComplexOrder

namespace QG.Scalar.Records

open ScalarModel Recognition QG.Scalar.Scattering.BoundedInteraction

variable {c : Constants}

private theorem housingMass_positive (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private def housingFreeGroup (x : Realized c) : Scattering.BoundedInteraction.Group x.H where
  U t := timeGroup x.D.S (c.mass⁻¹ * t)
  add s t v := by
    unfold timeGroup
    rw [x.D.S.wait_add, ← add_mul, ← neg_add, ← mul_add]
  continuous v := (waitContinuous x.C v).comp
    (show Continuous (fun t : ℝ => -(c.mass⁻¹ * t) * c.hbar) by fun_prop)

private theorem housingFreeGroup_deriv (x : Realized c) (v w : x.H.E) :
    HasDerivAt (fun t => (housingFreeGroup x).U t v) (Complex.I • w) (0 : ℝ) ↔
      Graph x.D.energy.operator v (c.mass • w) := by
  have hm : c.mass ≠ 0 := (housingMass_positive c).ne'
  constructor
  · intro h
    have hh : HasDerivAt (fun t => (housingFreeGroup x).U t v)
        (Complex.I • w) (c.mass * (0 : ℝ)) := by simpa only [mul_zero] using h
    have ht := hh.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c.mass)
    have he : (fun t : ℝ => (housingFreeGroup x).U (c.mass * t) v) =
        fun t => timeGroup x.D.S t v := by
      funext t
      change timeGroup x.D.S (c.mass⁻¹ * (c.mass * t)) v = _
      rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
    simp only [mul_one] at ht
    change HasDerivAt (fun t : ℝ => (housingFreeGroup x).U (c.mass * t) v)
      (c.mass • (Complex.I • w)) 0 at ht
    rw [he, smul_comm c.mass Complex.I w] at ht
    exact ((energyStone x.D).2 v _).mp ht
  · intro h
    have hd : HasDerivAt (fun t => timeGroup x.D.S t v) (Complex.I • (c.mass • w))
        (c.mass⁻¹ * (0 : ℝ)) := by
      simpa only [mul_zero] using ((energyStone x.D).2 v _).mpr h
    have ht := hd.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c.mass⁻¹)
    rw [mul_one, smul_comm c.mass⁻¹ Complex.I _, smul_smul,
      inv_mul_cancel₀ hm, one_smul] at ht
    exact ht

private theorem housingFreeGroup_hasSpectrum (x : Realized c) :
    ∃ S : Spectrum x.H, Stone S (housingFreeGroup x).U :=
  Boson.stone_exists _ (housingFreeGroup x).add (housingFreeGroup x).continuous

/-- Bare energy divided by the Planck mass, on the original field carrier. -/
def housingMassSpectrum (x : Realized c) : Spectrum x.H :=
  (housingFreeGroup_hasSpectrum x).choose

private theorem housingMassSpectrum_stone (x : Realized c) :
    Stone (housingMassSpectrum x) (housingFreeGroup x).U :=
  (housingFreeGroup_hasSpectrum x).choose_spec

theorem housingMassSpectrum_graph (x : Realized c) (v w : x.H.E) :
    Graph (housingMassSpectrum x).operator v w ↔
      Graph x.D.energy.operator v (c.mass • w) :=
  ((housingMassSpectrum_stone x).2 v w).symm.trans (housingFreeGroup_deriv x v w)

/-- The tuned energy in the frozen `Housing.tune` graph, obtained by
bounded perturbation of the true physical Hamiltonian in mass units. -/
theorem exists_pinnedMassSpectrum (x : Realized c) (P : Op x.H) (hP : 0 ≤ P) :
    ∃ S : Spectrum x.H, ∀ v w, Graph S.operator v w ↔
      Graph x.D.energy.operator v (c.mass • (w - P v)) := by
  obtain ⟨S, _, hS⟩ := (housingFreeGroup x).exists_perturbedSpectrum
    (housingMassSpectrum_stone x) (IsSelfAdjoint.of_nonneg hP)
  exact ⟨S, fun v w => (hS v w).trans (housingMassSpectrum_graph x v _)⟩

end QG.Scalar.Records

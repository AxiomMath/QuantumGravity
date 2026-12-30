import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryLocal

/-! Covariance of screen projection in one distinguished occupation slot. -/

noncomputable section

open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson.TensorTests Scattering QG.Scalar.Binding
open BindingSourceRotation (spinEntry spinWeight)
open Scattering.FittedGramSymmetry (screenCoordinate_rotation)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private screenCoordinate_mate from QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetryLocal

set_option autoImplicit false

/-- Apply the screen in one slot of an ordered occupation. -/
def cubicSpinSlot {n : ℕ} (j : Fin n) (p : Space3) (f : Spins n → ℂ) (a : Spins n) : ℂ :=
  ∑ b : Component, screenCoordinate b p (a j) * f (Function.update a j b)

private def slotSwap {n : ℕ} (j : Fin n) : Equiv.Perm (Component × Spins n) :=
  Function.Involutive.toPerm (fun z => (z.2 j, Function.update z.2 j z.1)) (by
    intro z
    apply Prod.ext
    · exact Function.update_self j z.1 z.2
    · change Function.update (Function.update z.2 j z.1) j (z.2 j) = z.2
      rw [Function.update_idem, Function.update_eq_self])

private theorem cubicSpinSlot_rotation {n : ℕ} (j : Fin n) (G : VacancySO3)
    (p : Space3) (f : Spins n → ℂ) (a : Spins n) :
    cubicSpinSlot j (BindingInternalRotation.spatial G p)
      (fun t => ∑ b, spinWeight (BindingInternalRotation.spatial G) t b * f b) a =
        ∑ b, spinWeight (BindingInternalRotation.spatial G) a b * cubicSpinSlot j p f b := by
  let R := BindingInternalRotation.spatial G
  let tail (s t : Spins n) := ∏ i ∈ Finset.univ.erase j, spinEntry R (s i) (t i)
  have hWeight (s t : Spins n) : spinWeight R s t = spinEntry R (s j) (t j) * tail s t :=
    (Finset.mul_prod_erase Finset.univ (fun i => spinEntry R (s i) (t i)) (Finset.mem_univ j)).symm
  have hTailLeft (d : Component) (b : Spins n) : tail (Function.update a j d) b = tail a b := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hTailRight (d : Component) (b : Spins n) : tail a (Function.update b j d) = tail a b := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  let terms (b : Spins n) (e : Component) :=
    spinWeight R a b * (screenCoordinate e p (b j) * f (Function.update b j e))
  calc
    _ = ∑ b : Spins n, (∑ d : Component, screenCoordinate d (R p) (a j) *
        spinEntry R d (b j)) * (tail a b * f b) := by
      simp only [cubicSpinSlot, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hWeight, Function.update_self, hTailLeft]
      ring
    _ = ∑ b : Spins n, ∑ d : Component, (spinEntry R (a j) d *
        screenCoordinate (b j) p d) * (tail a b * f b) := by
      simp only [R, screenCoordinate_rotation, Finset.sum_mul]
    _ = ∑ b : Spins n, ∑ d : Component, terms (Function.update b j d) (b j) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [terms]
      rw [hWeight, Function.update_self, hTailRight, Function.update_idem, Function.update_eq_self]
      ring
    _ = ∑ d : Component, ∑ b : Spins n, terms b d := by
      rw [Finset.sum_comm]
      have hswap :
          (∑ z : Component × Spins n, terms (Function.update z.2 j z.1) (z.2 j)) =
            ∑ z : Component × Spins n, terms z.2 z.1 :=
        Equiv.sum_comp (slotSwap j) (fun z : Component × Spins n => terms z.2 z.1)
      simpa only [Fintype.sum_prod_type] using hswap
    _ = _ := by simp only [cubicSpinSlot, Finset.mul_sum, terms]; rw [Finset.sum_comm]

private theorem cubicSpinSlot_sign {n : ℕ} (j : Fin n) (p : Space3)
    (f : Spins n → ℂ) (a : Spins n) :
    cubicSpinSlot j p (fun b => RowSign.weight b * f b) a =
      RowSign.weight a * cubicSpinSlot j p f a := by
  let χ (b : Component) : ℂ := if b = sc then -1 else 1
  let rest (b : Spins n) : ℂ := ∏ i ∈ Finset.univ.erase j, χ (b i)
  have hw (b : Spins n) : RowSign.weight b = χ (b j) * rest b :=
    (Finset.mul_prod_erase Finset.univ (fun i => χ (b i)) (Finset.mem_univ j)).symm
  simp only [cubicSpinSlot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hrest : rest (Function.update a j b) = rest a := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hχ : screenCoordinate b p (a j) * χ b = χ (a j) * screenCoordinate b p (a j) := by
    rcases b with ⟨i, k⟩ | ⟨⟩ <;> rcases a j with ⟨r, s⟩ | ⟨⟩ <;>
      simp [χ, sc, screenCoordinate]
  rw [hw, hw, Function.update_self, hrest]
  calc
    _ = (screenCoordinate b p (a j) * χ b) * (rest a * f (Function.update a j b)) := by ring
    _ = _ := by rw [hχ]; ring

/-- Projecting a distinguished spin slot commutes with each physical radial motion. -/
theorem cubicSpinSlot_motion (M : RadialMotion) (c : Constants) {n : ℕ}
    (j : Fin n) (p : Space3) (k : Shell n) (f : Spins n → ℂ) (a : Spins n) :
    cubicSpinSlot j (M.rotation p) (fun t => ∑ b, spinMatrix M c k t b * M.scalar (f b)) a =
      ∑ b, spinMatrix M c k a b * M.scalar (cubicSpinSlot j p f b) := by
  cases M with
  | sign =>
    simpa [spinMatrix, RadialMotion.rotation, RadialMotion.scalar, ite_mul] using
      cubicSpinSlot_sign j p f a
  | mate =>
    simp [spinMatrix, RadialMotion.rotation, RadialMotion.scalar, ite_mul, cubicSpinSlot,
      map_mul, map_sum, screenCoordinate_mate]
  | spatial y =>
    have hShift (t : Spins n) (g : Spins n → ℂ) :
        (∑ b, spinMatrix (.spatial y) c k t b * (RadialMotion.spatial y).scalar (g b)) =
          character c.hbar (0, y) (total k) * g t := by
      simp [spinMatrix, RadialMotion.scalar, ite_mul]
    rw [hShift]
    change cubicSpinSlot j p (fun t =>
      ∑ b, spinMatrix (.spatial y) c k t b * (RadialMotion.spatial y).scalar (f b)) a = _
    simp only [hShift, cubicSpinSlot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  | rotate A hA =>
    have h := cubicSpinSlot_rotation j (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA))
      p f a
    simpa only [BindingInternalRotation.spatial_rotationMatrix, spinMatrix, RadialMotion.rotation,
      RadialMotion.scalar, RingHom.id_apply] using h

end QG.Scalar.Fields.OccupiedSandwich

import QG.Geometry.Hamiltonian.KineticRay

/-! Polarization of the cubic ray coefficient and its TT–scalar–scalar entry. -/

noncomputable section

open Matrix

namespace QG.Geometry
open ScalarModel

theorem mixed_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (h : AnalyticAt ℝ F 0) (u v w : E) :
    let r (z : E) := rayCoeff 3 (fun t : ℝ => F (t • z))
    iteratedFDeriv ℝ 3 F 0 ![u, v, w] =
      r (u + v + w) - r (u + v) - r (u + w) - r (v + w) + r u + r v + r w := by
  let M := iteratedFDeriv ℝ 3 F 0
  have add₀ (a b y z : E) : M ![a + b, y, z] = M ![a, y, z] + M ![b, y, z] := by
    have update₀ (x : E) : Function.update (![a, y, z] : Fin 3 → E) 0 x = ![x, y, z] := by
      funext i
      fin_cases i <;> simp
    simpa only [update₀] using M.map_update_add ![a, y, z] 0 a b
  have add₁ (x a b z : E) : M ![x, a + b, z] = M ![x, a, z] + M ![x, b, z] := by
    have update₁ (y : E) : Function.update (![x, a, z] : Fin 3 → E) 1 y = ![x, y, z] := by
      funext i
      fin_cases i <;> simp
    simpa only [update₁] using M.map_update_add ![x, a, z] 1 a b
  have add₂ (x y a b : E) : M ![x, y, a + b] = M ![x, y, a] + M ![x, y, b] := by
    have update₂ (z : E) : Function.update (![x, y, a] : Fin 3 → E) 2 z = ![x, y, z] := by
      funext i
      fin_cases i <;> simp
    simpa only [update₂] using M.map_update_add ![x, y, a] 2 a b
  have swap₀ (x y z : E) : M ![y, x, z] = M ![x, y, z] := by
    have perm : (![x, y, z] : Fin 3 → E) ∘ Equiv.swap 0 1 = ![y, x, z] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [M, perm] using h.contDiffAt.iteratedFDeriv_comp_perm ![x, y, z] (Equiv.swap 0 1)
  have swap₁ (x y z : E) : M ![x, z, y] = M ![x, y, z] := by
    have perm : (![x, y, z] : Fin 3 → E) ∘ Equiv.swap 1 2 = ![x, z, y] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [M, perm] using h.contDiffAt.iteratedFDeriv_comp_perm ![x, y, z] (Equiv.swap 1 2)
  have diag (z : E) : rayCoeff 3 (fun t : ℝ => F (t • z)) = M ![z, z, z] / 6 := by
    have vec : (fun _ : Fin 3 => z) = ![z, z, z] := by
      funext i
      fin_cases i <;> rfl
    rw [rayCoeff, iteratedDeriv_ray h, vec]
    norm_num [M]
  have h₁ : M ![u, w, v] = M ![u, v, w] := swap₁ _ _ _
  have h₂ : M ![v, u, w] = M ![u, v, w] := swap₀ _ _ _
  have h₃ : M ![v, w, u] = M ![u, v, w] := (swap₁ _ _ _).trans h₂
  have h₄ : M ![w, u, v] = M ![u, v, w] := (swap₀ _ _ _).trans h₁
  have h₅ : M ![w, v, u] = M ![u, v, w] := (swap₁ _ _ _).trans h₄
  dsimp only
  change M ![u, v, w] = _
  simp only [diag, add₀, add₁, add₂, h₁, h₂, h₃, h₄, h₅]
  ring

def cubicDensity (c : Constants) (R : TT → Function3) (z : Label) (x : Space3) : ℝ :=
  let q : Mat3 := Matrix.of fun i j => z.1.1.val i j x
  let p : Mat3 := Matrix.of fun i j => z.2.1.val i j x
  let a (i : Axis) := partialD z.1.2 i x
  c.kappa * ((q * p * p).trace - gradPair q a / 2 - 2 * R z.1.1 x)

theorem cubicDensity_mixed (c : Constants) (R : TT → Function3)
    (hR : R 0 = 0) (q : TT) (f g : Test) (x : Space3) :
    let u : Label := ((q, 0), (0, 0))
    let v : Label := ((0, f), (0, 0))
    let w : Label := ((0, g), (0, 0))
    cubicDensity c R (u + v + w) x - cubicDensity c R (u + v) x -
      cubicDensity c R (u + w) x - cubicDensity c R (v + w) x +
      cubicDensity c R u x + cubicDensity c R v x + cubicDensity c R w x =
      -c.kappa * (∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x) := by
  have cross :
      (∑ i, ∑ j, q.val i j x * partialD g i x * partialD f j x) =
        ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(tt_spec q).1 j i]
    ring
  have derivative (i : Axis) :
      partialD (↑(f + g) : Space3 → ℝ) i x = partialD f i x + partialD g i x := by
    change (testD i (f + g)) x = (testD i f) x + (testD i g) x
    rw [map_add, _root_.add_apply]
  have zeroEntry (i j : Axis) : (0 : TT).val i j x = 0 := rfl
  have zeroMatrix : (Matrix.of fun (_ _ : Axis) => (0 : ℝ)) = (0 : Mat3) := rfl
  simp only [cubicDensity, Prod.fst_add, Prod.snd_add, add_zero, zero_add, zeroEntry, zeroMatrix,
    mul_zero, zero_mul, trace_zero, zero_sub, hR, Pi.zero_apply, sub_zero,
    FunLike.coe_zero, partialD_zero, derivative, gradPair, Matrix.of_apply,
    Finset.sum_const_zero]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, cross]
  ring

end QG.Geometry

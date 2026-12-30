import QG.Geometry.Hamiltonian.CubicMixed
import QG.Geometry.Hamiltonian.VertexFields

/-! The mixed TT–scalar–scalar energy vertex from the cubic diagonal formula. -/

noncomputable section

open MeasureTheory

namespace QG.Geometry
open ScalarModel

theorem curvCoeff_zero (n : ℕ) : curvCoeff n 0 = 0 := by
  have ht : tensorAt (0 : TT) = 0 := rfl
  have hm (t : ℝ) : pureMetric 0 t = fun _ => 1 := by
    funext y
    change (1 : Mat3) + t • tensorAt 0 y = 1
    rw [ht]
    simp
  funext x
  have hray : (fun t => curvatureVolume (pureMetric 0 t) x) = fun _ => 0 := by
    funext t
    simp [hm, curvatureVolume, scalar3, ricci3, gamma3, partialD]
  simp [curvCoeff, hray, rayCoeff_const]

theorem mixed_vertex_of_cubic {c : Constants} (C : Chart c)
    (hc : ∀ z : Label, Integrable (cubicDensity c (curvCoeff 3) z) ∧
      rayCoeff 3 (fun t : ℝ => C.energy (t • z)) = ∫ x, cubicDensity c (curvCoeff 3) z x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] Label) (u v w : E) (q : TT) (f g : Test)
    (hu : L u = ((q, 0), (0, 0))) (hv : L v = ((0, f), (0, 0)))
    (hw : L w = ((0, g), (0, 0))) :
    let m (x : Space3) := ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x
    Integrable m ∧
      iteratedFDeriv ℝ 3 (fun y => C.energy (L y)) 0 ![u, v, w] = -c.kappa * ∫ x, m x := by
  let m (x : Space3) := ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x
  change Integrable m ∧ _
  let A (y : E) := cubicDensity c (curvCoeff 3) (L y)
  let B := A (u + v + w) - A (u + v) - A (u + w) - A (v + w) + A u + A v + A w
  have hA (y : E) : Integrable (A y) := (hc (L y)).1
  have hr (y : E) : rayCoeff 3 (fun t : ℝ => C.energy (L (t • y))) = ∫ x, A y x := by
    simpa only [map_smul, A] using (hc (L y)).2
  have hB : Integrable B := by
    unfold B
    repeat' first | exact hA _ | apply Integrable.sub | apply Integrable.add
  have hmix : B = fun x => -c.kappa * m x := by
    funext x
    simpa only [B, A, Pi.sub_apply, Pi.add_apply, map_add, hu, hv, hw] using
      cubicDensity_mixed c (curvCoeff 3) (curvCoeff_zero 3) q f g x
  have hscaled : Integrable (fun x => -c.kappa * m x) := hmix ▸ hB
  have hne : -c.kappa ≠ 0 := neg_ne_zero.mpr (kappa_pos c).ne'
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hscaled.const_mul (-c.kappa)⁻¹
  · calc
      iteratedFDeriv ℝ 3 (fun y => C.energy (L y)) 0 ![u, v, w] = ∫ x, B x := by
        rw [mixed_third (plane_bounds C L).energy u v w]
        dsimp only
        simp (disch := repeat' first | exact hA _ | apply Integrable.sub | apply Integrable.add)
          only [hr, B, integral_add', integral_sub']
      _ = -c.kappa * ∫ x, m x := by rw [hmix, integral_const_mul]

end QG.Geometry

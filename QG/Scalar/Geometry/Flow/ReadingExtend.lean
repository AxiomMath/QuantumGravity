import QG.Scalar.Geometry.Dirichlet.DenseProducts
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Extend bilinear readings from smooth directions to the canonical phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def smoothEnergies : Submodule ℝ Amp where
  carrier := {y | SmoothEnergy y}
  add_mem' := fun hy hz m => x_add (hy m) (hz m)
  zero_mem' := x_zero
  smul_mem' := fun a _ hy m => x_smul a (hy m)

def smoothCoordinatesSix : smoothEnergies →ₗ[ℝ] freeSpace where
  toFun y := ⟨coordinates 6 y, coordinates_mem_freeSpace_of_order (y.property 6)⟩
  map_add' y z := Subtype.ext (coordinates_add (y.property 6) (z.property 6))
  map_smul' a y := Subtype.ext (coordinates_smul a (y.property 6))

private theorem order_two_as_order_six {y : Amp} (hy : SmoothEnergy y) :
    ∃ z : smoothEnergies, coordinates 6 z = coordinates 2 y := by
  let w (k : Space3) := (bracket k ^ 4)⁻¹
  let z := weightedAmp y w
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hb (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hwB (m : ℕ) (k : Space3) : |w k| ≤ 1 * bracket k ^ m := by
    have hp : 0 < bracket k := zero_lt_one.trans_le (hb k)
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le _)), one_mul]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ (hb k))).trans (one_le_pow₀ (hb k))
  have hz (m : ℕ) : X m z := by
    change Amplitude (xWeight m (weightedAmp y w))
    have hcomm : xWeight m (weightedAmp y w) = weightedAmp (xWeight m y) w := by
      funext k
      simp only [xWeight, weightedAmp, smul_smul, mul_comm]
    rw [hcomm]
    have hy₀ : X 0 (xWeight m y) := by
      have he : xWeight 0 (xWeight m y) = xWeight m y := by
        funext k
        exact (by simp [xWeight, weightedAmp])
      rw [X, he]
      exact hy m
    exact (weighted_amplitude_of_X hy₀ hw (hwB 0)).1
  refine ⟨⟨z, hz⟩, ?_⟩
  have he : xWeight 6 z = xWeight 2 y := by
    funext k
    have hp : bracket k ≠ 0 := (zero_lt_one.trans_le (hb k)).ne'
    simp only [xWeight, weightedAmp, z, w, smul_smul]
    rw [show bracket k ^ 6 = bracket k ^ 2 * bracket k ^ 4 by ring, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hp), mul_one]
  funext i
  have hi : (fun k => xWeight 6 z k i) = fun k => xWeight 2 y k i := by rw [he]
  unfold coordinates
  rw [hi]

theorem dense_smoothCoordinatesSix : DenseRange smoothCoordinatesSix := by
  let j := freeSpace.subtype.comp smoothCoordinatesSix
  have hspan : Submodule.span ℝ (coordinates 2 '' {y | SmoothEnergy y}) ≤ j.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := order_two_as_order_six hy
    exact ⟨z, hz⟩
  intro p
  apply closure_subtype.mpr
  have h := (Submodule.topologicalClosure_mono hspan) p.property
  have he : ((↑) : freeSpace → Phase) '' range smoothCoordinatesSix = (j.range : Set Phase) := by
    rw [← range_comp]
    rfl
  rw [he]
  exact h

def projectToFree : Phase →L[ℝ] freeSpace :=
  freeProjection.codRestrict freeSpace freeProjection_mem

private theorem project_coordinates_six (y : smoothEnergies) :
    projectToFree (coordinates 6 y) = smoothCoordinatesSix y :=
  Subtype.ext (freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order (y.property 6)))

private theorem extend_dense_bilinear {A X : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (j : A →ₗ[ℝ] X) (hj : DenseRange j)
    (T : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ a w, ‖T a w‖ ≤ C * ‖j a‖ * ‖j w‖) :
    ∃ B : X →L[ℝ] X →L[ℝ] ℝ, (∀ y, ‖B y‖ ≤ C * ‖y‖) ∧
      ∀ a w, B (j a) (j w) = T a w := by
  let E (a : A) := (T a).extendOfNorm j
  have he (a w : A) : E a (j w) = T a w :=
    LinearMap.extendOfNorm_eq hj ⟨C * ‖j a‖, hT a⟩ w
  have hE (a : A) : ‖E a‖ ≤ C * ‖j a‖ :=
    LinearMap.opNorm_extendOfNorm_le hj (mul_nonneg hC (norm_nonneg _)) (hT a)
  have hext {P Q : X →L[ℝ] ℝ} (h : ∀ w, P (j w) = Q (j w)) : P = Q :=
    DFunLike.coe_injective (hj.equalizer P.continuous Q.continuous (funext h))
  let S : A →ₗ[ℝ] X →L[ℝ] ℝ :=
    { toFun := E
      map_add' := fun a b => hext fun w => by
        simp only [add_apply, he, map_add, LinearMap.add_apply]
      map_smul' := fun α a => hext fun w => by
        simp only [RingHom.id_apply, smul_apply, he, map_smul, LinearMap.smul_apply] }
  refine ⟨S.extendOfNorm j, LinearMap.norm_extendOfNorm_apply_le (f := S) hj C hE, ?_⟩
  intro a w
  have hSa := LinearMap.extendOfNorm_eq (f := S) hj ⟨C, hE⟩ a
  rw [hSa]
  exact he a w

/-- A real bilinear estimate on smooth order-six energies extends to the
canonical phase with the product-norm and projection constants. -/
theorem extend_smooth_reading (T : smoothEnergies →ₗ[ℝ] smoothEnergies →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ a w, ‖T a w‖ ≤ C * xNorm 6 a * xNorm 6 w) :
    ∃ L : Bilinear, ‖L‖ ≤
      (C * Real.sqrt (Fintype.card Component) ^ 2) * ‖projectToFree‖ ^ 2 ∧
      ∀ a w : smoothEnergies, L (coordinates 6 a) (coordinates 6 w) = T a w := by
  let D := Real.sqrt (Fintype.card Component)
  let A := C * D ^ 2
  let j := smoothCoordinatesSix
  have hj : DenseRange j := dense_smoothCoordinatesSix
  have hA : 0 ≤ A := mul_nonneg hC (sq_nonneg _)
  have hb (a w : smoothEnergies) : ‖T a w‖ ≤ A * ‖j a‖ * ‖j w‖ := by
    refine (hT a w).trans ?_
    have ha : xNorm 6 a ≤ D * ‖j a‖ := xNorm_le_coordinates (a.property 6)
    have hw : xNorm 6 w ≤ D * ‖j w‖ := xNorm_le_coordinates (w.property 6)
    calc
      _ ≤ C * (D * ‖j a‖) * (D * ‖j w‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha hC) hw (xNorm_nonneg _ _)
          (mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      _ = _ := by dsimp [A]; ring
  obtain ⟨B, hB, hBe⟩ := extend_dense_bilinear j hj T hA hb
  let p := projectToFree
  let L : Bilinear := ((ContinuousLinearMap.precompR Phase B).flip p) ∘L p
  have hL (u v : Phase) : L u v = B (p u) (p v) := rfl
  refine ⟨L, L.opNorm_le_bound₂ (mul_nonneg hA (sq_nonneg _)) ?_, fun a w => ?_⟩
  · intro u v
    rw [hL]
    calc
      _ ≤ ‖B (p u)‖ * ‖p v‖ := (B (p u)).le_opNorm (p v)
      _ ≤ A * ‖p u‖ * ‖p v‖ := mul_le_mul_of_nonneg_right (hB (p u)) (norm_nonneg _)
      _ ≤ A * (‖p‖ * ‖u‖) * (‖p‖ * ‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (p.le_opNorm u) hA)
          (p.le_opNorm v) (norm_nonneg _) (mul_nonneg hA (mul_nonneg p.opNorm_nonneg (norm_nonneg u)))
      _ = _ := by change _ = (A * ‖p‖ ^ 2) * ‖u‖ * ‖v‖; ring
  · rw [hL, project_coordinates_six, project_coordinates_six]
    exact hBe a w

end QG.Scalar.Geometry.Dirichlet

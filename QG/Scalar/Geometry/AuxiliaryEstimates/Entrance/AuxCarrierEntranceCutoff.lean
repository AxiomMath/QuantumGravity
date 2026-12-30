import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVacuumL4

/-! The cutoff identity for the constant physical entrance operator. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_add_at from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

private abbrev AuxGradient := AuxiliarySlot × Axis → ℝ

private def gradientSlot (j : AuxiliarySlot) (i : Axis) : AuxGradient →ₗ[ℝ] ℝ :=
  LinearMap.proj (j,i)

/-- The flat scalar and longitudinal flux, as a linear map on the first
Cartesian derivatives of the eight auxiliary fields. -/
private def vacuumFluxLinear (c : Constants) (i : Axis) : AuxiliarySlot → AuxGradient →ₗ[ℝ] ℝ
  | (false, none) => -c.gamma⁻¹ • gradientSlot (false,none) i +
    (-2 / c.gamma) • gradientSlot (true,none) i
  | (true, none) => (-2 / c.gamma) • gradientSlot (false,none) i
  | (false, some k) => (2 : ℝ) • ((2 * c.gamma) • long false k + long true k)
  | (true, some k) => (2 : ℝ) • long false k
where
  long (b : Bool) (k : Axis) : AuxGradient →ₗ[ℝ] ℝ :=
    gradientSlot (b,some k) i + gradientSlot (b,some i) k -
      (2 / 3 * kr i k) • ∑ l : Axis, gradientSlot (b,some l) l

private theorem physicalVacuumFlux_eq_linear (c : Constants) (a : Aux) (i : Axis)
    (j : AuxiliarySlot) (x : Space3) :
    physicalVacuumFlux c a x i j =
      vacuumFluxLinear c i j (fun l => partialD (auxiliarySlot a l.1) l.2 x) := by
  rcases j with ⟨(_ | _), (_ | k)⟩ <;>
    simp only [physicalVacuumFlux, vacuumFluxLinear, vacuumFluxLinear.long, gradientSlot,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, smul_eq_mul, auxiliarySlot, longitudinal, divergence]

private def vacuumFluxCoeff (c : Constants) (i : Axis) (j : AuxiliarySlot)
    (l : AuxiliarySlot × Axis) : ℝ := vacuumFluxLinear c i j (Pi.single l 1)

private theorem physicalVacuumFlux_eq_sum (c : Constants) (a : Aux) (i : Axis)
    (j : AuxiliarySlot) (x : Space3) :
    physicalVacuumFlux c a x i j =
      ∑ l : AuxiliarySlot × Axis, vacuumFluxCoeff c i j l * partialD (auxiliarySlot a l.1) l.2 x := by
  rw [physicalVacuumFlux_eq_linear]
  let v : AuxGradient := fun l => partialD (auxiliarySlot a l.1) l.2 x
  change vacuumFluxLinear c i j v = _
  rw [pi_single_expand v, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, smul_eq_mul, vacuumFluxCoeff, mul_comm]

private theorem physicalVacuumDivergence_eq_sum (c : Constants) {a : Aux}
    (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) (j : AuxiliarySlot) (x : Space3) :
    divergence (fun i p => physicalVacuumFlux c a p i j) x =
      ∑ i : Axis, ∑ l : AuxiliarySlot × Axis,
        vacuumFluxCoeff c i j l * partialD (partialD (auxiliarySlot a l.1) l.2) i x := by
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [physicalVacuumFlux_eq_sum]
  rw [partialD_sum _ (fun l _ =>
    ((partialD_smooth (m := 1) (ha l.1) l.2).differentiable one_ne_zero x).const_mul _)]
  simp_rw [partialD_scale]

def cutAux (χ : Function3) (a : Aux) : Aux :=
  ((fun x => χ x * a.1.1 x, fun k x => χ x * a.1.2 k x),
   (fun x => χ x * a.2.1 x, fun k x => χ x * a.2.2 k x))

@[simp] theorem auxiliarySlot_cutAux (χ : Function3) (a : Aux) (j : AuxiliarySlot) :
    auxiliarySlot (cutAux χ a) j = fun x => χ x * auxiliarySlot a j x := by
  rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem partialD_partialD_product {χ f : Function3}
    (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (i k : Axis) (x : Space3) :
    partialD (partialD (fun z => χ z * f z) k) i x =
      χ x * partialD (partialD f k) i x +
        partialD χ i x * partialD f k x +
        partialD χ k x * partialD f i x +
        partialD (partialD χ k) i x * f x := by
  have hχ₁ (z : Space3) := hχ.differentiable (by decide) z
  have hf₁ (z : Space3) := hf.differentiable (by decide) z
  have hχ₂ := (partialD_smooth (m := 1) hχ k).differentiable one_ne_zero x
  have hf₂ := (partialD_smooth (m := 1) hf k).differentiable one_ne_zero x
  have h : partialD (fun z => χ z * f z) k =
      fun z => χ z * partialD f k z + f z * partialD χ k z :=
    funext fun z => partialD_mul (hχ₁ z) (hf₁ z) k
  have H₁ : DifferentiableAt ℝ (fun z => χ z * partialD f k z) x := (hχ₁ x).mul hf₂
  have H₂ : DifferentiableAt ℝ (fun z => f z * partialD χ k z) x := (hf₁ x).mul hχ₂
  rw [h, partialD_add_at H₁ H₂, partialD_mul (hχ₁ x) hf₂, partialD_mul (hf₁ x) hχ₂]
  ring

/-- Differentiating a cutoff introduces exactly the two first-order
terms and the zeroth-order term of the constant physical operator. -/
private theorem physicalVacuumDivergence_cutoff (c : Constants) {χ : Function3} {a : Aux}
    (hχ : ContDiff ℝ 2 χ) (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) (j : AuxiliarySlot)
    (x : Space3) :
    divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x =
      χ x * divergence (fun i p => physicalVacuumFlux c a p i j) x +
        ∑ i : Axis, ∑ l : AuxiliarySlot × Axis, vacuumFluxCoeff c i j l *
          (partialD χ i x * partialD (auxiliarySlot a l.1) l.2 x +
            partialD χ l.2 x * partialD (auxiliarySlot a l.1) i x +
            partialD (partialD χ l.2) i x * auxiliarySlot a l.1 x) := by
  have hb (k : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (cutAux χ a) k) := by
    rw [auxiliarySlot_cutAux]
    exact hχ.mul (ha k)
  rw [physicalVacuumDivergence_eq_sum c hb, physicalVacuumDivergence_eq_sum c ha]
  simp only [auxiliarySlot_cutAux, partialD_partialD_product hχ (ha _), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A pointwise cutoff commutator bound in value and gradient norms.
Both multiplying prices are explicit derivatives of the cutoff. -/
theorem exists_physicalVacuumDivergence_cutoff_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {χ : Function3} {a : Aux}, ContDiff ℝ 2 χ →
      (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) →
      ∀ (j : AuxiliarySlot) (x : Space3) {B₁ B₂ V G : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ V → 0 ≤ G →
      (∀ i, ‖partialD χ i x‖ ≤ B₁) →
      (∀ i k, ‖partialD (partialD χ k) i x‖ ≤ B₂) →
      (∀ i k, ‖partialD (auxiliarySlot a i) k x‖ ≤ G) →
      (∀ i, ‖auxiliarySlot a i x‖ ≤ V) →
      ‖divergence (fun i p => physicalVacuumFlux c (cutAux χ a) p i j) x -
        χ x * divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤
        C * (2 * B₁ * G + B₂ * V) := by
  let C (j : AuxiliarySlot) := ∑ i : Axis, ∑ l : AuxiliarySlot × Axis, ‖vacuumFluxCoeff c i j l‖
  have hC (j : AuxiliarySlot) : 0 ≤ C j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, ?_⟩
  intro χ a hχ ha j x B₁ B₂ V G hB₁ hB₂ hV hG hχ₁ hχ₂ hag hav
  let W := 2 * B₁ * G + B₂ * V
  rw [physicalVacuumDivergence_cutoff c hχ ha, add_sub_cancel_left]
  have hterm (i : Axis) (l : AuxiliarySlot × Axis) :
      ‖vacuumFluxCoeff c i j l *
        (partialD χ i x * partialD (auxiliarySlot a l.1) l.2 x +
          partialD χ l.2 x * partialD (auxiliarySlot a l.1) i x +
          partialD (partialD χ l.2) i x * auxiliarySlot a l.1 x)‖ ≤
        ‖vacuumFluxCoeff c i j l‖ * W := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    calc
      _ ≤ ‖partialD χ i x * partialD (auxiliarySlot a l.1) l.2 x‖ +
          ‖partialD χ l.2 x * partialD (auxiliarySlot a l.1) i x‖ +
          ‖partialD (partialD χ l.2) i x * auxiliarySlot a l.1 x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ B₁ * G + B₁ * G + B₂ * V := by
        simp only [norm_mul]
        gcongr
        · exact hχ₁ i
        · exact hag l.1 l.2
        · exact hχ₁ l.2
        · exact hag l.1 i
        · exact hχ₂ i l.2
        · exact hav l.1
      _ = W := by dsimp [W]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => hterm i l)).trans ?_)
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ j))
    (by dsimp only [W]; positivity)

end QG.Scalar.Geometry.AuxiliaryPrice

import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionProjection

/-! The two exterior factors of the collision term of the ordered wait. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh}
variable (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)

/-- The free energy taper is evaluated at the actual energy divided by the
dyadic radius. The hard exterior restriction occurs on both ends. -/
def movingOrderedWait_collisionSandwich (χ : ℝ → ℝ) (V : Op x.H) : Op x.H :=
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  (P * W) * V * (W * P)

private theorem collisionTaper_borel {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ e, |χ e| ≤ C) :
    IsBoundedBorel (fun e => (χ (e / scale i) : ℂ)) :=
  ⟨Complex.continuous_ofReal.measurable.comp (hχ.comp (measurable_id.div_const _)),
    ⟨C, fun e => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (e / scale i)⟩⟩

/-- The two-sided taper costs its sup norm squared and the exterior
projection costs at most one. This is the collision contribution to
the stagewise ordered-shell budget. -/
theorem movingOrderedWait_collisionSandwich_norm {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ e, |χ e| ≤ C) (V : Op x.H) :
    ‖movingOrderedWait_collisionSandwich x d F a start i χ V‖ ≤ C^2 * ‖V‖ := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  have hP : ‖P‖ ≤ 1 := movingOrderedWait_collisionProjection_norm x d F a start i
  have hW : ‖W‖ ≤ C := boundedNorm _ (collisionTaper_borel i hχ hC) hC₀
    (fun e => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (e / scale i))
  have hPW : ‖P * W‖ ≤ C := by
    refine (norm_mul_le P W).trans ?_
    simpa only [one_mul] using (mul_le_mul hP hW (norm_nonneg W) zero_le_one)
  have hWP : ‖W * P‖ ≤ C := by
    refine (norm_mul_le W P).trans ?_
    simpa only [mul_one] using (mul_le_mul hW hP (norm_nonneg P) hC₀)
  change ‖(P * W) * V * (W * P)‖ ≤ _
  calc
    _ ≤ (‖P * W‖ * ‖V‖) * ‖W * P‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ C * ‖V‖ * C := by gcongr
    _ = C^2 * ‖V‖ := by ring

/-- Reversal of the sandwiched term reverses the middle operator, with
both hard restrictions and both real energy tapers retained. -/
theorem movingOrderedWait_collisionSandwich_star {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ e, |χ e| ≤ C) (V : Op x.H) :
    star (movingOrderedWait_collisionSandwich x d F a start i χ V) =
      movingOrderedWait_collisionSandwich x d F a start i χ (star V) := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  have hP : star P = P := (movingOrderedWait_collisionProjection_projection x d F a start i).2
  have hW : star W = W := by
    change W.adjoint = W
    rw [show W.adjoint = x.F.energy.bounded (star (fun e => (χ (e / scale i) : ℂ))) from
      boundedAdj _ (collisionTaper_borel i hχ hC)]
    congr 1
    ext e
    exact Complex.conj_ofReal _
  change star ((P * W) * V * (W * P)) = (P * W) * star V * (W * P)
  simp only [star_mul, hP, hW, mul_assoc]

/-- The collision term has support in the same physical dyadic energy
interval as the ordinary summands of the trial perturbation. -/
theorem movingOrderedWait_collisionSandwich_support (χ : ℝ → ℝ) (V : Op x.H) :
    let A := movingOrderedWait_collisionSandwich x d F a start i χ V
    let Q := trialSoftEnergyProjection x a i
    Q * A = A ∧ A * Q = A := by
  have h := movingOrderedWait_collisionProjection_energy_support x d F a start i
  intro A Q
  dsimp only at h
  dsimp only [A, Q, movingOrderedWait_collisionSandwich]
  constructor
  · simp only [← mul_assoc, h.1]
  · simp only [mul_assoc, h.2]

/-- Both strong limits of the middle collision pass through the exact
exterior count and energy restrictions. The free phase commutes with the
right restrictions, so the incident vector in the limit is fixed. -/
theorem movingOrderedWait_collisionSandwich_decay {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hC : ∀ e, |χ e| ≤ C) (V : Op x.H)
    (hV : ∀ v, Tendsto (fun t => V (x.F.free t v)) (cocompact ℝ) (𝓝 0)) (v : x.H.E) :
    Tendsto (fun t => movingOrderedWait_collisionSandwich x d F a start i χ V (x.F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  let f : ℝ → ℂ := fun e => χ (e / scale i)
  let W := x.F.energy.bounded f
  have hf : IsBoundedBorel f := collisionTaper_borel i hχ hC
  have hP (t : ℝ) (u : x.H.E) : P (x.F.free t u) = x.F.free t (P u) :=
    DFunLike.congr_fun (movingOrderedWait_collisionProjection_commutes x d F a start i
      (forwardBB _ _)).eq u
  have hW (t : ℝ) (u : x.H.E) : W (x.F.free t u) = x.F.free t (W u) := by
    change x.F.energy.bounded f (x.F.energy.bounded (forward c.hbar t) u) =
      x.F.energy.bounded (forward c.hbar t) (x.F.energy.bounded f u)
    rw [boundedMul _ hf (forwardBB _ _), boundedMul _ (forwardBB _ _) hf, mul_comm]
  have h := ((P * W).continuous.tendsto 0).comp (hV (W (P v)))
  rw [map_zero] at h
  refine h.congr fun t => ?_
  change (P * W) (V (x.F.free t (W (P v)))) = (P * W) (V (W (P (x.F.free t v))))
  rw [hP, hW]

end QG.Scalar.Fields

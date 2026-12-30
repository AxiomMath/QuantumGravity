import QG.Scalar.Integration.SlowRows.RegisteredMixedCollision

/-! The physical mixed collision sum at the two original scattering coarse-cell edges. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Fields Scattering Canonical Canonical.CellFrame Canonical.LogMass
open Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1500000

open private coarseSpatialCut_commutes_multiplier from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

/-- The measured rows, their physical taper, and their operator equality
with the ordinary-windowed collision in the installed shell. -/
structure RegisteredMixedCollisionShell (x : Realized c) (A : MovingOrderedWaitShell x.H)
    (i : ℕ) where
  ordinary : OrderedShellOrdinaryDispersion x A
  countCap : ℕ
  size : ℕ
  row : Fin size → MixedCollisionRow countCap
  taper : ℝ → ℝ
  taperMeasurable : Measurable taper
  taperBound : ℝ
  taper_bound : ∀ e, |taper e| ≤ taperBound
  installed :
    A.ordinaryWindow * A.collision * A.ordinaryWindow =
      x.F.energy.bounded (fun e => (taper (e / Canonical.CellRegion.scale i) : ℂ)) *
        movingHardCollisionSum x.F Finset.univ row (Canonical.CellRegion.scale i) *
        x.F.energy.bounded (fun e => (taper (e / Canonical.CellRegion.scale i) : ℂ))

variable {M : UpperMesh} {d : Design c M} {a : ℝ} {onset : ℕ}
  (R : CellRegion.Data x d.windows a onset) {zeta : ℝ → ℝ} (hzeta : Measurable zeta)

private theorem hardGuard_spatial (A : MovingOrderedWaitShell x.H) (i : ℕ)
    {U : Set Space3} (hU : MeasurableSet U) :
    Commute (orderedGuardedShell R zeta hzeta A i).hardProjection (x.F.charge.P (Prod.snd ⁻¹' U)) := by
  let P := (orderedGuardedShell R zeta hzeta A i).hardProjection
  let Q := x.F.charge.P (Prod.snd ⁻¹' U)
  ext v : 1
  change P (Q v) = Q (P v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [movingOrderedWait_collisionProjection_wave x d R.profiles a R.carrierStart i n (Q v),
    movingOrderedWait_collisionProjection_wave x d R.profiles a R.carrierStart i n v,
    x.F.particles _ (measurable_snd hU) n (P v), x.F.particles _ (measurable_snd hU) n v]
      with k hPQ hP hQP hQ
  change x.F.wave n (P (Q v)) k = (if k ∈ movingOrderedWait_collisionRegion d R.profiles a R.carrierStart i n
    then x.F.wave n (Q v) k else 0) at hPQ
  change x.F.wave n (P v) k = (if k ∈ movingOrderedWait_collisionRegion d R.profiles a R.carrierStart i n
    then x.F.wave n v k else 0) at hP
  change x.F.wave n (Q (P v)) k =
    (if freeTotal c.hbar k ∈ Prod.snd ⁻¹' U then x.F.wave n (P v) k else 0) at hQP
  change x.F.wave n (Q v) k =
    (if freeTotal c.hbar k ∈ Prod.snd ⁻¹' U then x.F.wave n v k else 0) at hQ
  rw [hPQ, hQP, hP, hQ]
  by_cases h₁ : k ∈ movingOrderedWait_collisionRegion d R.profiles a R.carrierStart i n
  · by_cases h₂ : freeTotal c.hbar k ∈ Prod.snd ⁻¹' U <;> simp [h₁, h₂]
  · by_cases h₂ : freeTotal c.hbar k ∈ Prod.snd ⁻¹' U <;> simp [h₁, h₂]

def mixedCollisionOrdinaryPart (S : MovingOrderedWaitShell x.H) (r : ℝ) : Op x.H :=
  (S.strongGuard * S.massGate) * S.ordinary r * (S.massGate * S.strongGuard)

/-- The exact decomposition of the installed interaction into the separate ordinary term
and the finite collision sandwich. -/
theorem mixedCollision_installed (A : MovingOrderedWaitShell x.H) (i : ℕ)
    (Q : RegisteredMixedCollisionShell x A i) :
    let S := orderedGuardedShell R zeta hzeta A i
    S.interaction ((2 : ℝ)^i) = mixedCollisionOrdinaryPart S ((2 : ℝ)^i) +
      movingOrderedWait_collisionSandwich x d R.profiles a R.carrierStart i Q.taper
        (movingHardCollisionSum x.F Finset.univ Q.row (Canonical.CellRegion.scale i)) := by
  intro S
  let P := S.hardProjection
  let W := x.F.energy.bounded (fun e => (Q.taper (e / Canonical.CellRegion.scale i) : ℂ))
  let V := movingHardCollisionSum x.F Finset.univ Q.row (Canonical.CellRegion.scale i)
  have h :
      (P * A.ordinaryWindow) * A.collision * (A.ordinaryWindow * P) =
        (P * W) * V * (W * P) := calc
    _ = P * (A.ordinaryWindow * A.collision * A.ordinaryWindow) * P := by simp only [mul_assoc]
    _ = P * (W * V * W) * P := by rw [Q.installed]
    _ = _ := by simp only [mul_assoc]
  exact congrArg (mixedCollisionOrdinaryPart S ((2 : ℝ)^i) + ·) h

/-- The ordinary and collision terms decay separately on the original
Fock carrier at both ends. -/
theorem mixedCollision_guardedShell_decays (A : MovingOrderedWaitShell x.H) (i : ℕ)
    (ϑ : Cutoff) (Q : RegisteredMixedCollisionShell x A i) :
    decaysOnFree x ((orderedGuardedShell R zeta hzeta A i).interaction ((2 : ℝ)^i)) := by
  rw [mixedCollision_installed R hzeta A i Q]
  intro out v
  have hend : (times out : Filter ℝ) ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  have hOrdinary := orderedShell_guardedOrdinary_decays R hzeta A i Q.ordinary out v
  have hCollision := movingOrderedWait_collisionSandwich_decay x d R.profiles a R.carrierStart i
    Q.taperMeasurable Q.taper_bound _ (movingHardCollisionSum_decay x.F Finset.univ Q.row
      (Canonical.CellRegion.scale i) ϑ) v
  simpa only [mixedCollisionOrdinaryPart, add_apply, add_zero, times] using hOrdinary.add (hCollision.mono_left hend)

/-- Obtain the scattering boundary tests on the exact compressed shell, including both
energy caps at 32b and the original strict spatial cut. The residual spatial input concerns
the separate ordinary part. -/
theorem mixedCollision_boundaryTests (A : ℕ → MovingOrderedWaitShell x.H)
    {C : ℕ → Op x.H} {ζ : ℝ} (D : TrialShellBounds x.F.energy C (c.mass * a) ζ)
    (b : ℝ) (ϑ : Cutoff)
    (hCoefficient : ∀ i ∈ coarseBoundaryShells D b,
      C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hOrdinarySpatial : ∀ i ∈ coarseBoundaryShells D b,
      Commute (mixedCollisionOrdinaryPart (orderedGuardedShell R zeta hzeta (A i) i) ((2 : ℝ)^i))
        (coarseSpatialCut x b))
    (rows : ∀ i ∈ coarseBoundaryShells D b, RegisteredMixedCollisionShell x (A i) i) :
    ShellBoundaryTests D b := by
  apply shellBoundaryTests_of_shells D b
  · intro i hi
    let S := orderedGuardedShell R zeta hzeta (A i) i
    let U : Set Space3 := {p | ‖p‖ < b}
    let Q := rows i hi
    let f : ℝ → ℂ := fun e => Q.taper (e / Canonical.CellRegion.scale i)
    have hf : IsBoundedBorel f :=
      ⟨Complex.continuous_ofReal.measurable.comp (Q.taperMeasurable.comp (measurable_id.div_const _)),
        ⟨Q.taperBound, fun e => by
          simpa only [f, Complex.norm_real, Real.norm_eq_abs] using
            Q.taper_bound (e / Canonical.CellRegion.scale i)⟩⟩
    have hU : MeasurableSet U := measurableSet_lt continuous_norm.measurable measurable_const
    have hP : Commute S.hardProjection (coarseSpatialCut x b) :=
      hardGuard_spatial R hzeta (A i) i hU
    have hW := (coarseSpatialCut_commutes_multiplier x b hf).symm
    have hV : Commute (movingHardCollisionSum x.F Finset.univ Q.row (Canonical.CellRegion.scale i))
        (coarseSpatialCut x b) :=
      movingHardCollisionSum_momentum x.F Finset.univ Q.row (Canonical.CellRegion.scale i) hU
    rw [hCoefficient i hi, mixedCollision_installed R hzeta (A i) i Q]
    exact (hOrdinarySpatial i hi).add_left (((hP.mul_left hW).mul_left hV).mul_left (hW.mul_left hP))
  · intro i hi
    rw [hCoefficient i hi]
    exact mixedCollision_guardedShell_decays R hzeta (A i) i ϑ (rows i hi)

section Fitted

variable {ϑ : Cutoff} {V : CellReserve.Data x M ϑ}
  (R₀ : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
  {C : ℕ → Op x.H} {ζ : ℝ} (D : TrialShellBounds x.F.energy C (c.mass * V.blocks.a) ζ)

local notation "edge(" i ")" => c.mass * M.edge i

/-- Install the screened mixed collision on both literal fine edges of one registered
scattering coarse fit, including the retained class equality and both signed limits of the
fit and its inverse. -/
theorem mixedCollision_registeredRounded_fit
    (A : ℕ → MovingOrderedWaitShell x.H)
    (T : RegisteredShellFineTrial (d := d) (V := V) R₀ D)
    (F : Fit d V) (hFlat : F.flat = T.joint) (j : ℕ) (m : Option ℕ)
    (sLower sUpper : ℝ)
    (hCoefficient : ∀ i, C i = (orderedGuardedShell R₀ zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hOrdinarySpatial : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ i ∈ coarseBoundaryShells D edge(e),
      Commute (mixedCollisionOrdinaryPart (orderedGuardedShell R₀ zeta hzeta (A i) i) ((2 : ℝ)^i))
        (coarseSpatialCut x edge(e)))
    (rows : ∀ e ∈ ({j, j+1} : Finset ℕ), ∀ i ∈ coarseBoundaryShells D edge(e),
      RegisteredMixedCollisionShell x (A i) i)
    (hMatch :
      let hl := mixedCollision_boundaryTests R₀ hzeta A D edge(j) ϑ (fun i _ => hCoefficient i)
        (hOrdinarySpatial j (by simp)) (rows j (by simp))
      let hu := mixedCollision_boundaryTests R₀ hzeta A D edge(j+1) ϑ (fun i _ => hCoefficient i)
        (hOrdinarySpatial (j+1) (by simp)) (rows (j+1) (by simp))
      let P := F.X * upperCountClass x V.blocks j m
      P * (installedUpperJointCut F edge(j+1) - (registeredShellBoundary D M (j+1) sUpper hu).cut) =
      P * (installedUpperJointCut F edge(j) - (registeredShellBoundary D M j sLower hl).cut))
    {massFloor high a : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
    (hres : 1 ≤ V.blocks.Eres) (hTrial : TrialCellReserve F j m) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPolar :
      let X := fittedTrialWithoutReserve F j m
      let Z := fittedFreeWithoutReserve F j m
      let hX := fittedTrialWithoutReserve_projection F hres j m hTrial
      let hZ := fittedFreeWithoutReserve_projection F hres j m
      unitaryOp F.map * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a) :
    ∃ B : RegisteredRoundedCell F j m,
      B.lower.interaction = D.compression (32 * edge(j)) ∧
      B.upper.interaction = D.compression (32 * edge(j+1)) ∧
      fittedCell T.joint M j * V.R4 j = V.R4 j ∧
      (let P := F.X * upperCountClass x V.blocks j m
       P * T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico edge(j) edge(j+1)} =
         P * (B.upper.cut - B.lower.cut)) ∧
      ∀ (out : Bool) (v : x.H.E), registeredUpperFreeClass F j m v = v →
        Tendsto (fun t => freeTranslate x F.map t v - v) (times out) (𝓝 0) ∧
        Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0) := by
  let hl := mixedCollision_boundaryTests R₀ hzeta A D edge(j) ϑ (fun i _ => hCoefficient i)
    (hOrdinarySpatial j (by simp)) (rows j (by simp))
  let hu := mixedCollision_boundaryTests R₀ hzeta A D edge(j+1) ϑ (fun i _ => hCoefficient i)
    (hOrdinarySpatial (j+1) (by simp)) (rows (j+1) (by simp))
  exact orderedShell_registeredRounded_fit D T F hFlat j m sLower sUpper hl hu hMatch hm hh hres hTrial ha hPolar

end Fitted

end QG.Scalar.Integration

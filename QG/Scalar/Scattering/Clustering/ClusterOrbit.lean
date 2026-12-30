import QG.Scalar.Scattering.Clustering.ClusterContinuity
import QG.Scalar.Scattering.Clustering.ClusterTangent
import QG.Scalar.Scattering.DatedPackets.FieldJoinSupport

/-! Energy support and differentiation for the product of translated collision orbits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral Fields

open private clusterJoin_count_of_le from QG.Scalar.Scattering.Clustering.ClusterJoin
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private propagation_collision_energy from QG.Scalar.Scattering.Clustering.ClusterPropagation

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterOrbit_binary_energy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {D E : ℝ} {u v w : x.H.E} (hu : boundedEnergy x D u) (hv : boundedEnergy x E v)
    (hw : Multiplies x.F u v w) : boundedEnergy x (D+E) w := by
  let P := x.F.energy.P (Iic (D+E))
  rw [hF] at hw
  have hFixed (n : ℕ) : P (orderedCount S n w) = orderedCount S n w := by
    let z := fieldJoin S n n (orderedPure u v)
    have he : orderedCount S n w = orderedCount S n z :=
      ((multiplies_iff_orderedCount S c.hbar u v w).mp hw n).trans
        (clusterJoin_count_of_le S le_rfl le_rfl (orderedPure u v)).symm
    have hz : P z = z := fieldJoin_energy_fixed S hF n n hu hv
    have hCount : orderedCount S n = x.F.number.P {(n : ℝ)} := by
      simp only [hF, orderedCount, Sectors.fock]
    rw [he, hCount]
    change (P * x.F.number.P {(n : ℝ)}) z = _
    rw [(energy_number_commute x measurableSet_Iic (measurableSet_singleton (n : ℝ))).eq,
      mul_apply_eq_comp, hz]
  have hSum : HasSum (fun n => orderedCount S n w) w := wickVertexDyadic_numberSector_sum S w
  exact ((P.hasSum hSum).congr_fun (fun n => (hFixed n).symm)).unique hSum

private theorem clusterOrbit_vacuum_energy (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    boundedEnergy x 0 S.vac := by
  have hVac : x.F.o = S.vac := by rw [hF]; rfl
  rw [← hVac]
  have hGround := projectGround _ _ (Boson.vacuum_energy x.F)
  have hsub : ({0} : Set ℝ) ⊆ Iic 0 :=
    singleton_subset_iff.mpr (mem_Iic.mpr (le_refl (0 : ℝ)))
  have hP : x.F.energy.P (Iic 0) * x.F.energy.P {0} = x.F.energy.P {0} := by
    rw [← x.F.energy.inter _ _ measurableSet_Iic (measurableSet_singleton _),
      inter_eq_self_of_subset_right hsub]
  change x.F.energy.P (Iic 0) x.F.o = x.F.o
  calc
    _ = (x.F.energy.P (Iic 0) * x.F.energy.P {0}) x.F.o := by rw [mul_apply_eq_comp, hGround]
    _ = _ := by rw [hP, hGround]

/-- The wave-defined finite product has energy bounded by the sum of the
common energy ceilings of its factors. -/
theorem clusterProduct_boundedEnergy (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {D : ℝ} (_hD : 0 ≤ D) {u : Fin k → x.H.E}
    (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i)) :
    boundedEnergy x ((k : ℝ)*D) (clusterProduct x u) := by
  induction k with
  | zero =>
    have hprod := clusterProduct_spec S hF ho hu
    rw [List.ofFn_zero] at hprod
    change clusterProduct x u = x.o at hprod
    rw [hprod, ho, Nat.cast_zero, zero_mul]
    exact clusterOrbit_vacuum_energy S hF
  | succ k ih =>
    have hprod := clusterProduct_spec S hF ho hu
    rw [List.ofFn_succ] at hprod
    obtain ⟨v, hv, hmul⟩ := hprod
    let tail (i : Fin k) := u i.succ
    have ht := clusterProduct_spec S hF ho (fun i : Fin k => hu i.succ)
    have he : v = clusterProduct x tail := bosonProduct_unique S hF hv ht
    have hvE : boundedEnergy x ((k : ℝ)*D) v := by
      rw [he]
      exact ih (fun i => huE i.succ) (fun i => hu i.succ)
    have hh := clusterOrbit_binary_energy S hF (huE 0) hvE hmul
    simpa only [Nat.cast_succ, add_mul, one_mul, add_comm D] using hh

private theorem clusterOrbit_translation_energy (z : Four) {D : ℝ} {u : x.H.E}
    (hu : boundedEnergy x D u) : boundedEnergy x D (freeTranslation x z u) := by
  let U : Set Four := Prod.fst ⁻¹' Iic D
  have hU : MeasurableSet U := measurable_fst measurableSet_Iic
  let P := x.F.energy.P (Iic D)
  have hcomm : P (freeTranslation x z u) = freeTranslation x z (P u) := by
    dsimp only [P, freeTranslation]
    rw [x.F.totalEnergy _ measurableSet_Iic, ← boundedInd x.F.charge hU,
      boundedMul x.F.charge (indBB hU) (charBB c.hbar z),
      boundedMul x.F.charge (charBB c.hbar z) (indBB hU), mul_comm]
  exact hcomm.trans (congrArg (freeTranslation x z) hu)

/-- Translated collision orbits have an actual count-entire product in the
energy band whose ceiling is the sum of the factor ceilings. -/
theorem clusterOrbit_countEntire_boundedEnergy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {u : Fin k → x.H.E} (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i))
    (z : Fin k → Four) (t : ℝ) :
    let a (i : Fin k) := freeTranslation x (z i) (collision x t (u i))
    CountEntire S (clusterProduct x a) ∧ boundedEnergy x ((k : ℝ)*D) (clusterProduct x a) := by
  let a (i : Fin k) := freeTranslation x (z i) (collision x t (u i))
  have ha (i : Fin k) : CountEntire S (a i) :=
    (countEntire_freeTranslation_iff S hF (z i) _).mpr
      (collision_countEntire S hF h g hreserve hD (huE i) (hu i) t)
  have haE (i : Fin k) : boundedEnergy x D (a i) :=
    clusterOrbit_translation_energy (z i) (propagation_collision_energy g (huE i) t)
  exact ⟨(bosonProduct_countEntire S hF ho ha (clusterProduct_spec S hF ho ha)).1,
    clusterProduct_boundedEnergy S hF ho hD haE ha⟩

/-- The time derivative of the translated product inserts one physical
generator image at a time. -/
theorem hasDerivAt_clusterOrbit (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hreserve : OrdinaryBandReserve p A) {k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {u y : Fin k → x.H.E} (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i))
    (hy : ∀ i, Graph x.K.operator (u i) (y i)) (z : Fin k → Four) (t : ℝ) :
    let a (s : ℝ) (i : Fin k) := freeTranslation x (z i) (collision x s (u i))
    let b (i : Fin k) := freeTranslation x (z i) (collision x t (y i))
    HasDerivAt (fun s => clusterProduct x (a s)) (Complex.I • clusterTangent x (a t) b) t := by
  let a (s : ℝ) (i : Fin k) := freeTranslation x (z i) (collision x s (u i))
  let b (i : Fin k) := freeTranslation x (z i) (collision x t (y i))
  have ha (s : ℝ) (i : Fin k) : CountEntire S (a s i) :=
    (countEntire_freeTranslation_iff S hF (z i) _).mpr
      (collision_countEntire S hF h g hreserve hD (huE i) (hu i) s)
  obtain ⟨_, _, hGraph⟩ := exists_collision_countMass_graph_bound S hF h g hreserve hD
    (B := 1) le_rfl
  have hyData (i : Fin k) : boundedEnergy x D (y i) ∧ CountEntire S (y i) := by
    obtain ⟨v, hv, hvE, hvEnt, _⟩ := hGraph (u i) (huE i) (hu i)
    simpa only [graphUnique hv (hy i)] using And.intro hvE hvEnt
  have hb (i : Fin k) : CountEntire S (b i) :=
    (countEntire_freeTranslation_iff S hF (z i) _).mpr
      (collision_countEntire S hF h g hreserve hD (hyData i).1 (hyData i).2 t)
  have hbI (i : Fin k) : CountEntire S (Complex.I • b i) := by
    intro B hB
    simpa only [map_smul, norm_smul, Complex.norm_I, one_mul] using hb i B hB
  have hCont (i : Fin k) (B : ℝ) (hB : 1 ≤ B) :
      Tendsto (fun s => countMass S B (a s i - a t i)) (𝓝 t) (𝓝 0) := by
    simpa only [a, ← map_sub, countMass_freeTranslation S hF] using
      tendsto_collision_countMass_sub S hF h g hreserve hD hB (huE i) (hu i) t
  have hDiff (i : Fin k) (B : ℝ) (hB : 1 ≤ B) :
      Tendsto (fun s => countMass S B (((s-t)⁻¹ : ℝ) • (a s i - a t i) - Complex.I • b i))
        (𝓝[≠] t) (𝓝 0) := by
    have hIdent (s : ℝ) :
        ((s-t)⁻¹ : ℝ) • (a s i - a t i) - Complex.I • b i =
          freeTranslation x (z i) (((s-t)⁻¹ : ℝ) • (collision x s (u i) - collision x t (u i)) -
            Complex.I • collision x t (y i)) := by
      simp only [a, b, map_sub, ContinuousLinearMap.map_smul_of_tower, map_smul]
    simp_rw [hIdent, countMass_freeTranslation S hF]
    exact tendsto_collision_countMass_slope_sub S hF h g hreserve hD hB (huE i) (hu i) (hy i) t
  have hh := hasDerivAt_clusterProduct S hF ho ha hbI hCont hDiff
  rw [clusterTangent_smul S hF ho (ha t) hb] at hh
  exact hh

end QG.Scalar.Scattering

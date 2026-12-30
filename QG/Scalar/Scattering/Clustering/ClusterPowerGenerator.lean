import QG.Approximation.Regulators.PowerRead
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Clustering.LiftSupport
import QG.Scalar.Scattering.Products.OrderedPower

/-! Exact occupation matrix entries and free-translation covariance of the
applied collision generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- For a bounded-energy input in an exact occupation, the generator entry
against any exact-occupation test is the sum over common spectator counts. -/
theorem cluster_generator_power_entry
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (g : GeneratorLaw p A true)
    (a b : ℕ) (u v : x.H.E) {D : ℝ} (hu : boundedEnergy x D (orderedCount S a u)) :
    ⟪orderedCount S b v, QG.Approximation.applied x.K.operator (orderedCount S a u)⟫_ℂ =
      ∑ j ∈ Finset.range (min a b + 1),
        lifted p (prescribedBlock A c true) (a-j) (b-j) j
          (orderedCount S a u) (orderedCount S b v) := by
  let U := orderedCount S a u
  let V := orderedCount S b v
  let N := max a b
  let M := prescribedBlock A c true
  have hWave (n m : ℕ) (w : x.H.E) (hm : n ≠ m) :
      x.F.wave n (orderedCount S m w) =ᵐ[volume] 0 := by
    rw [hF]
    exact orderedCount_wave_other S hm w
  have ha : a ≤ N := le_max_left _ _
  have hb : b ≤ N := le_max_right _ _
  have hUN : finiteCount x N U :=
    (finiteCount_iff N U).mpr fun n hn => hWave n a u (by omega)
  have hVN : finiteCount x N V :=
    (finiteCount_iff N V).mpr fun n hn => hWave n b v (by omega)
  obtain ⟨y, hy⟩ := QG.Spectral.graphExists.mp (g.1 (show U ∈ collisionCore x from ⟨N, D, hu, hUN⟩))
  have hApplied := QG.Approximation.applied_eq hy

  -- Write the energy cutoff as a charge event, so conservation applies to
  -- both the generator image and the finite lift.
  let B : Set Four := Prod.fst ⁻¹' Iic D
  let P := x.F.charge.P B
  have hB : MeasurableSet B := measurable_fst measurableSet_Iic
  have hPU : P U = U := by
    change x.F.charge.P B U = U
    rw [← x.F.totalEnergy (Iic D) measurableSet_Iic]
    exact hu
  have hPV : boundedEnergy x D (P V) := by
    unfold boundedEnergy
    rw [x.F.totalEnergy (Iic D) measurableSet_Iic]
    change (P * P) V = P V
    dsimp only [P]
    rw [← x.F.charge.inter _ _ hB hB, inter_self]
  have hProjectedGraph : Graph x.K.operator (P U) (P y) := generator_charge g hB hy
  rw [hPU] at hProjectedGraph
  have hPy : P y = y := QG.Spectral.graphUnique hProjectedGraph hy
  have hLift : ⟪V, y⟫_ℂ = liftElement p M N U V := calc
    _ = ⟪P V, y⟫_ℂ := by
      have hAdj : P.adjoint = P := (x.F.charge.symm B hB).adjoint_eq
      rw [← P.adjoint_inner_right V y, hAdj, hPy]
    _ = liftElement p M N U (P V) :=
      g.2.1 N D U (P V) y hu hPV hUN (charge_cut_count hB hVN) hy
    _ = liftElement p M N U V := by
      have hEvent : liftElement p M N (P U) V = liftElement p M N U (P V) :=
        liftElement_event p M N hB U V
      rw [hPU] at hEvent
      exact hEvent.symm

  change ⟪V, QG.Approximation.applied x.K.operator U⟫_ℂ =
    ∑ j ∈ Finset.range (min a b + 1), lifted p M (a-j) (b-j) j U V
  rw [hApplied, hLift]
  unfold liftElement
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr (by omega))]
    intro s _ hs
    refine Finset.sum_eq_zero fun j hj => lifted_zero_wave p M U V (.inr ?_)
    have hjs := Finset.mem_range.mp hj
    rw [Nat.sub_add_cancel (show j ≤ s by omega)]
    exact hWave s b v hs
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j hj =>
      lifted_zero_wave p M U V (.inl ?_)
    have hjr := Finset.mem_range.mp hj
    rw [Nat.sub_add_cancel (show j ≤ r by omega)]
    exact hWave r a u hr

/-- A free translation of a collision-core vector has generator image equal to
the free translation of its original generator image. The translated graph
follows from the conjugated derivative at time zero. -/
theorem cluster_applied_translation (g : GeneratorLaw p A true) (z : Four)
    {u : x.H.E} (hu : u ∈ collisionCore x) :
    QG.Approximation.applied x.K.operator (freeTranslation x z u) =
      freeTranslation x z (QG.Approximation.applied x.K.operator u) := by
  obtain ⟨y, hy⟩ := QG.Spectral.graphExists.mp (g.1 hu)
  rw [QG.Approximation.applied_eq hy]
  have hU (t : ℝ) (w : x.H.E) : collisionUnitary x t w = x.K.bounded (wave t) w := rfl
  have hStone := (stoneOfGroup x.K hU).2
  have hDeriv := ((freeTranslation x z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hStone u y).mpr hy)
  change HasDerivAt (fun t : ℝ => freeTranslation x z (collision x t u))
    (freeTranslation x z (Complex.I • y)) 0 at hDeriv
  have hTranslated : HasDerivAt (fun t : ℝ => collisionUnitary x t (freeTranslation x z u))
      (Complex.I • freeTranslation x z y) 0 := by
    simpa only [collisionUnitary_apply, ← collision_translation g, map_smul] using hDeriv
  exact QG.Approximation.applied_eq ((hStone _ _).mp hTranslated)

end QG.Scalar.Scattering

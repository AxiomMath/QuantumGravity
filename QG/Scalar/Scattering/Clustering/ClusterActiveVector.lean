import QG.Scalar.Scattering.Clustering.ClusterSlotPrice
import QG.Scalar.Scattering.Clustering.LiftEvent

/-! The zero-spectator prescribed lift is represented by an active Hilbert vector
for a fixed bounded-energy input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

open private lifted_event from QG.Scalar.Scattering.Clustering.LiftEvent
open private clusterSlotOutputMomentum clusterSlotOutputMomentum_quasi
  from QG.Scalar.Scattering.Clustering.ClusterSlotPrice

variable {c : Constants} {x : Realized c}

/-- Conservation confines the output of a single lifted block to the energy band
of its input. -/
theorem lifted_energy_cutoff_right_of_boundedEnergy (p : Packets x) (M : BlockLaw)
    (r s n : ℕ) {D : ℝ} {u : x.H.E} (hu : boundedEnergy x D u) (v : x.H.E) :
    lifted p M r s n u v = lifted p M r s n u (x.F.energy.P (Iic D) v) := by
  have h := lifted_event p M r s n (U := Prod.fst ⁻¹' Iic D)
    (measurable_fst measurableSet_Iic) u v
  rw [← x.F.totalEnergy (Iic D) measurableSet_Iic] at h
  change x.F.energy.P (Iic D) u = u at hu
  rwa [hu] at h

private theorem integrable_clusterActiveSlotTest (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {D : ℝ} (hD : 0 ≤ D) (u : x.H.E) (hu : boundedEnergy x D u)
    {a d : ℕ} (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d)) (v : x.H.E) :
    Integrable (clusterSlotTest x D j b (fun z =>
      prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
        spectator x u z.1 b z.2.1 i) v)
      ((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d))) := by
  let P := x.F.energy.P (Iic D)
  have hV : boundedEnergy x D (P v) := by
    change (P * P) v = P v
    dsimp only [P]
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let := conservation_sigmaFinite (p.coarea (2+a) (2+d) (by omega) (by omega))
  have hSwap : MeasurePreserving
      (Prod.swap : Shell 0 × (Shell (2+a) × Shell (2+d)) → (Shell (2+a) × Shell (2+d)) × Shell 0)
      ((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d)))
      ((p.measure (2+a) (2+d)).prod volume) :=
    Measure.measurePreserving_swap
  have h := hSwap.integrable_comp_of_integrable
    (integrable_cartesianSpectatorEntry_prescribed p A hA hS hrows u (P v) hD hu hV a d 0 i j b)
  change Integrable (fun z : Shell 0 × (Shell (2+a) × Shell (2+d)) =>
    cartesianSpectatorEntry x (prescribedBlock A c true) a d 0 u (P v) i j b z.swap) _ at h
  unfold clusterSlotTest
  simpa only [cartesianSpectatorEntry, Prod.fst_swap, Prod.snd_swap, mul_assoc, P] using h

/-- At spectator count zero the lift normalization is one. The spinwise
integrals can use the energy cutoff on the output slot. -/
theorem clusterActive_entry (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {D : ℝ} (hD : 0 ≤ D) (u : x.H.E) (hu : boundedEnergy x D u)
    (a d : ℕ) (v : x.H.E) :
    lifted p (prescribedBlock A c true) (2+a) (2+d) 0 u v =
      ∑ b : Spins 0, ∑ i : Spins (2+a), ∑ j : Spins (2+d),
        ∫ z, clusterSlotTest x D j b (fun z =>
          prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
            spectator x u z.1 b z.2.1 i) v z
          ∂((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d))) := by
  let μ := (volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d))
  let F (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d))
      (z : Shell 0 × (Shell (2+a) × Shell (2+d))) :=
    prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
      spectator x u z.1 b z.2.1 i
  let T (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d)) := clusterSlotTest x D j b (F b i j) v
  have hI (b i j) : Integrable (T b i j) μ :=
    integrable_clusterActiveSlotTest p A hA hS hrows hD u hu b i j v
  let := conservation_sigmaFinite (p.coarea (2+a) (2+d) (by omega) (by omega))
  have hNonzero : Real.sqrt (((2+a).factorial : ℝ) * ((2+d).factorial : ℝ)) ≠ 0 := by
    positivity
  rw [lifted_energy_cutoff_right_of_boundedEnergy p _ _ _ _ hu v]
  simp only [lifted, ite_eq_left (by omega : 2 ≤ 2+a ∧ 2 ≤ 2+d), Nat.add_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul, div_self hNonzero, Complex.ofReal_one]
  apply Finset.sum_congr rfl
  intro b _
  simp only [contraction, mul_assoc]
  change (∫ k, ∫ z, ∑ i, ∑ j, T b i j (k, z) ∂p.measure (2+a) (2+d)) =
    ∑ i, ∑ j, ∫ z, T b i j z ∂μ
  have hSum : Integrable (fun z => ∑ i, ∑ j, T b i j z) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI b i j))
  rw [← integral_prod _ hSum,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI b i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hI b i j)

private theorem clusterActive_slot_smul (p : Packets x) {a d : ℕ} (D : ℝ)
    (j : Spins (2+d)) (b : Spins 0) (F : Shell 0 × (Shell (2+a) × Shell (2+d)) → ℂ)
    (q : ℂ) (v : x.H.E) :
    clusterSlotTest x D j b F (q • v) =ᵐ[
      (volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d))]
      conj q • clusterSlotTest x D j b F v := by
  let P := x.F.energy.P (Iic D)
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let π := clusterSlotOutputMomentum c (a := a) (d := d) (n := 0)
  have hπ := clusterSlotOutputMomentum_quasi p a d 0
  filter_upwards [hπ.ae (S.wave_smul (2+d+0) q (P v))] with z hz
  have h := congrFun hz (Fin.append j b)
  change x.F.wave (2+d+0) (q • P v) (π z) (Fin.append j b) =
    q * x.F.wave (2+d+0) (P v) (π z) (Fin.append j b) at h
  change conj ((jac c z.2.2 : ℂ) * x.F.wave (2+d+0) (P (q • v)) (π z) (Fin.append j b)) * F z =
    conj q * (conj ((jac c z.2.2 : ℂ) * x.F.wave (2+d+0) (P v) (π z) (Fin.append j b)) * F z)
  rw [map_smul P, h, map_mul, map_mul, map_mul]
  ac_rfl

private theorem exists_clusterActiveSlotDual (p : Packets x) {a d : ℕ} (D : ℝ)
    (j : Spins (2+d)) (b : Spins 0) (F : Shell 0 × (Shell (2+a) × Shell (2+d)) → ℂ)
    (hI : ∀ v, Integrable (clusterSlotTest x D j b F v)
      ((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d)))) :
    ∃ L : StrongDual ℂ x.H.E, ∀ v, L v = conj (∫ z, clusterSlotTest x D j b F v z
      ∂((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d)))) := by
  let μ := (volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d))
  let T := clusterSlotTest x D j b F
  obtain ⟨hAdd, _, K, hK⟩ := clusterSlotPrice p D j b F hI
  have hAddIntegral (v w : x.H.E) :
      (∫ z, T (v + w) z ∂μ) = (∫ z, T v z ∂μ) + ∫ z, T w z ∂μ :=
    (integral_congr_ae (hAdd v w)).trans (integral_add' (hI v) (hI w))
  have hSmulIntegral (q : ℂ) (v : x.H.E) :
      (∫ z, T (q • v) z ∂μ) = conj q • ∫ z, T v z ∂μ :=
    (integral_congr_ae (clusterActive_slot_smul p D j b F q v)).trans (integral_smul (conj q) _)
  let L : x.H.E →ₗ[ℂ] ℂ :=
    { toFun := fun v => conj (∫ z, T v z ∂μ)
      map_add' := fun v w => by
        change conj (∫ z, T (v + w) z ∂μ) = conj (∫ z, T v z ∂μ) + conj (∫ z, T w z ∂μ)
        rw [hAddIntegral, map_add]
      map_smul' := fun q v => by
        change conj (∫ z, T (q • v) z ∂μ) = q * conj (∫ z, T v z ∂μ)
        rw [hSmulIntegral, smul_eq_mul, map_mul, Complex.conj_conj] }
  refine ⟨L.mkContinuous K (fun v => ?_), fun _ => rfl⟩
  change ‖conj (∫ z, T v z ∂μ)‖ ≤ K * ‖v‖
  rw [Complex.norm_conj]
  exact (norm_integral_le_integral_norm _).trans (hK v)

/-- The zero-spectator entry is an inner product with a vector of the physical
Hilbert space, for every bounded-energy input and all output test vectors. -/
theorem exists_clusterActiveVector (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {D : ℝ} (hD : 0 ≤ D) (u : x.H.E) (hu : boundedEnergy x D u) (r s : ℕ) :
    ∃ w : x.H.E, ∀ v, ⟪v, w⟫_ℂ = lifted p (prescribedBlock A c true) r s 0 u v := by
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrs.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs.2
    let F (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d))
        (z : Shell 0 × (Shell (2+a) × Shell (2+d))) :=
      prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
        spectator x u z.1 b z.2.1 i
    choose L hL using fun (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d)) =>
      exists_clusterActiveSlotDual p D j b (F b i j)
        (integrable_clusterActiveSlotTest p A hA hS hrows hD u hu b i j)
    let G : StrongDual ℂ x.H.E := ∑ b, ∑ i, ∑ j, L b i j
    refine ⟨(InnerProductSpace.toDual ℂ x.H.E).symm G, fun v => ?_⟩
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply,
      clusterActive_entry p A hA hS hrows hD u hu a d v]
    simp only [G, sum_apply, hL, map_sum, Complex.conj_conj, F]
  · exact ⟨0, fun v => by simp [lifted, hrs]⟩

end QG.Scalar.Scattering

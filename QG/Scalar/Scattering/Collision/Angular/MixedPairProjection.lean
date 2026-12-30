import QG.Scalar.Scattering.Collision.Mixed.ScalarParity
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! The orthogonal projection onto the two-particle scalar–graviton sector. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private def mixedWave {n : ℕ} (f : Sector n) : Sector n :=
  fun k i => if mixedPairOccupation i then f k i else 0

private theorem mixedWave_valid {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    SymmetricSector (mixedWave f) := by
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · by_cases hi : mixedPairOccupation i
    · simpa only [mixedWave, ite_eq_left hi] using hf.1 i
    · simp only [mixedWave, ite_eq_right hi]
      exact MemLp.zero'
  · filter_upwards [hf.2.1 σ] with k hk i
    simp only [mixedWave, mixedPairOccupation_perm, hk i]
  · filter_upwards [hf.2.2] with k hk i j
    by_cases h : mixedPairOccupation (Function.update i j (tt 0 0))
    · simpa only [mixedWave, Screen, mixedPairOccupation_update_tt, ite_eq_left h] using hk i j
    · simp [mixedWave, Screen, mixedPairOccupation_update_tt, h]

private theorem mixedWave_diag_le {n : ℕ} {f : Sector n} (hf : SymmetricSector f) :
    (sectorInner (mixedWave f) (mixedWave f)).re ≤ (sectorInner f f).re := by
  simp only [sectorInner_diag_re]
  have hInt {g : Sector n} (hg : SymmetricSector g) :
      Integrable (fun k => ∑ i, ‖g k i‖^2) volume :=
    integrable_finsetSum _ fun i _ => (hg.1 i).integrable_norm_pow (by decide)
  apply integral_mono (hInt (mixedWave_valid hf)) (hInt hf)
  intro k
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : mixedPairOccupation i
  · simp only [mixedWave, ite_eq_left hi, le_refl]
  · simp only [mixedWave, ite_eq_right hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

variable {c : Constants} (x : Realized c)

private theorem mixedWave_add (n : ℕ) (u v : x.H.E) :
    mixedWave (x.F.wave n (u + v)) =ᵐ[volume]
      mixedWave (x.F.wave n u) + mixedWave (x.F.wave n v) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  filter_upwards [S.wave_add n u v] with k hk
  funext i
  by_cases hi : mixedPairOccupation i <;> simp [mixedWave, hi, S, show x.F.wave n (u+v) k = _ from hk]

private theorem mixedWave_smul (n : ℕ) (a : ℂ) (u : x.H.E) :
    mixedWave (x.F.wave n (a • u)) =ᵐ[volume] a • mixedWave (x.F.wave n u) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  filter_upwards [S.wave_smul n a u] with k hk
  funext i
  by_cases hi : mixedPairOccupation i <;> simp [mixedWave, hi, S, show x.F.wave n (a • u) k = _ from hk]

private theorem mixedWave_bound (n : ℕ) (v : x.H.E) :
    (sectorInner (mixedWave (x.F.wave n v)) (mixedWave (x.F.wave n v))).re ≤
      (1 : ℝ)^2 * (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  simpa only [one_pow, one_mul] using mixedWave_diag_le (x.F.valid n v)

def mixedPairProjection : Op x.H :=
  assembleFockOperator x.F (fun n u => mixedWave (x.F.wave n u))
    (fun n u => mixedWave_valid (x.F.valid n u)) (mixedWave_bound x)
    (mixedWave_add x) (mixedWave_smul x) zero_le_one

theorem mixedPairProjection_wave (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave n (mixedPairProjection x u) k i =
      if mixedPairOccupation i then x.F.wave n u k i else 0 :=
  (assembleFockOperator_wave x.F _ _ _ _ _ zero_le_one n u).mono fun _ h => congrFun h

theorem mixedPairProjection_idempotent (u : x.H.E) :
    mixedPairProjection x (mixedPairProjection x u) = mixedPairProjection x u := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [mixedPairProjection_wave x n (mixedPairProjection x u),
    mixedPairProjection_wave x n u] with k hk hu
  funext i
  by_cases hi : mixedPairOccupation i <;> simp [hk i, hu i, hi]

theorem mixedPairProjection_inner (u v : x.H.E) :
    ⟪mixedPairProjection x u, v⟫_ℂ = ⟪u, mixedPairProjection x v⟫_ℂ := by
  rw [← (x.F.inner _ _).tsum_eq, ← (x.F.inner _ _).tsum_eq]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [mixedPairProjection_wave x n u, mixedPairProjection_wave x n v] with k hu hv
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : mixedPairOccupation i <;> simp [hu i, hv i, hi]

theorem mixedPairProjection_energy {D : ℝ} {u : x.H.E} (hD : boundedEnergy x D u) :
    boundedEnergy x D (mixedPairProjection x u) := (boundedEnergy_iff D _).2 fun n => by
  filter_upwards [mixedPairProjection_wave x n u, (boundedEnergy_iff D u).1 hD n] with k hk hu hE
  funext i
  simp only [hk i, hu hE, Pi.zero_apply, ite_self]

private theorem mixedPairProjection_count {N : ℕ} {u : x.H.E} (hN : finiteCount x N u) :
    finiteCount x N (mixedPairProjection x u) := (finiteCount_iff N _).2 fun n hn => by
  filter_upwards [mixedPairProjection_wave x n u, (finiteCount_iff N u).1 hN n hn] with k hk hu
  funext i
  simp only [hk i, hu, Pi.zero_apply, ite_self]

private theorem mixedPairProjection_core {u : x.H.E} (hu : u ∈ collisionCore x) :
    mixedPairProjection x u ∈ collisionCore x := by
  obtain ⟨N, D, hD, hN⟩ := hu
  exact ⟨N, D, mixedPairProjection_energy x hD, mixedPairProjection_count x hN⟩

private theorem mixedPairProjection_spectator {r n : ℕ} (u : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell r ∂volume, ∀ i : Spins r,
      spectator (r := r) x (mixedPairProjection x u) k a p i =
        if mixedPairOccupation (Fin.append i a) then spectator (r := r) x u k a p i else 0 := by
  have he := (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae
    (mixedPairProjection_wave x (r+n) u)
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  apply (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)).mono
  intro k hk
  apply ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk).mono
  intro p hp i
  change (jac c p : ℂ) * x.F.wave (r+n) (mixedPairProjection x u)
      (Fin.append (c.hbar⁻¹ • p) k) (Fin.append i a) = _
  simp only [Prod.swap_prod_mk] at hp
  rw [hp (Fin.append i a)]
  by_cases hi : mixedPairOccupation (Fin.append i a)
  · simp only [ite_eq_left hi, spectator, invariant]
  · simp only [ite_eq_right hi, mul_zero]

private theorem pairLift_mixedProjection (p : Packets x) (A : CollisionData)
    (r s n : ℕ) (u v : x.H.E) :
    lifted p (prescribedBlock A c false) r s n (mixedPairProjection x u) v =
      lifted p (prescribedBlock A c false) r s n u (mixedPairProjection x v) := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  · simp only [lifted, ite_eq_left h]
    congr 1
    have hμ := p.coarea r s h.1 h.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    apply Finset.sum_congr rfl
    intro a _
    apply integral_congr_ae
    filter_upwards [mixedPairProjection_spectator x (r := r) u a,
      mixedPairProjection_spectator x (r := s) v a] with k hleft hright
    apply integral_congr_ae
    filter_upwards [hμ.1, hL.ae hleft, hR.ae hright] with z hz hp hq
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : mixedPairOccupation (Fin.append i a) <;>
      by_cases hj : mixedPairOccupation (Fin.append j a)
    · simp only [hp i, hq j, ite_eq_left hi, ite_eq_left hj]
    · have hz := prescribed_false_mixed_occupation A c h.1 h.2 z.1 z.2 i j a hz.2.2
        (fun he => hj (he.1 hi))
      simp only [hp i, hq j, ite_eq_left hi, ite_eq_right hj, hz, mul_zero, map_zero, zero_mul]
    · have hz := prescribed_false_mixed_occupation A c h.1 h.2 z.1 z.2 i j a hz.2.2
        (fun he => hi (he.2 hj))
      simp only [hp i, hq j, ite_eq_right hi, ite_eq_left hj, hz, mul_zero, zero_mul]
    · simp only [hp i, hq j, ite_eq_right hi, ite_eq_right hj, mul_zero, map_zero, zero_mul]
  · simp only [lifted, ite_eq_right h]

theorem liftElement_mixedPairProjection (p : Packets x) (A : CollisionData)
    (N : ℕ) (u v : x.H.E) :
    liftElement p (prescribedBlock A c false) N (mixedPairProjection x u) v =
      liftElement p (prescribedBlock A c false) N u (mixedPairProjection x v) := by
  unfold liftElement
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_congr rfl fun n _ => pairLift_mixedProjection x p A (r-n) (s-n) n u v

private theorem pairGenerator_mixedPairProjection_core {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) {u v : x.H.E} (hu : u ∈ collisionCore x)
    (hv : Graph x.K.operator u v) :
    Graph x.K.operator (mixedPairProjection x u) (mixedPairProjection x v) := by
  have hd := g.1 (mixedPairProjection_core x hu)
  refine ⟨hd, ?_⟩
  let y := x.K.operator ⟨mixedPairProjection x u, hd⟩
  have he : (fun w => ⟪w, y⟫_ℂ) = (fun w => ⟪w, mixedPairProjection x v⟫_ℂ) := by
    refine Continuous.ext_on (dense_collisionCore x)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_
    obtain ⟨N, D, huD, huN⟩ := hu
    rintro w ⟨M, E, hwE, hwM⟩
    have huD' := boundedEnergy_mono (le_max_left D E) huD
    have hwE' := boundedEnergy_mono (le_max_right D E) hwE
    have huN' := finiteCount_mono (le_max_left N M) huN
    have hwM' := finiteCount_mono (le_max_right N M) hwM
    calc
      ⟪w, y⟫_ℂ = _ := g.2.1 _ _ _ _ _ (mixedPairProjection_energy x huD') hwE'
        (mixedPairProjection_count x huN') hwM' ⟨hd, rfl⟩
      _ = _ := liftElement_mixedPairProjection x p A _ u w
      _ = ⟪mixedPairProjection x w, v⟫_ℂ := (g.2.1 _ _ _ _ _ huD'
        (mixedPairProjection_energy x hwE') huN' (mixedPairProjection_count x hwM') hv).symm
      _ = ⟪w, mixedPairProjection x v⟫_ℂ := mixedPairProjection_inner x w v
  exact ext_inner_left ℂ (congrFun he)

/-- The mixed two-particle subspace reduces the full auxiliary generator. -/
theorem pairGenerator_mixedPairProjection {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) {u v : x.H.E} (hv : Graph x.K.operator u v) :
    Graph x.K.operator (mixedPairProjection x u) (mixedPairProjection x v) := by
  let S := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph x.K.operator z.1 z.2}
  let P := mixedPairProjection x
  have hmap : Set.MapsTo (Prod.map P P) S S := fun _ hz =>
    ⟨mixedPairProjection_core x hz.1, pairGenerator_mixedPairProjection_core x g hz.1 hz.2⟩
  exact (g.2.2.1 _ _).2 (hmap.closure (P.continuous.prodMap P.continuous) ((g.2.2.1 _ _).1 hv))

theorem pairCollision_mixedPairProjection {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false) (t : ℝ) (u : x.H.E) :
    collision x t (mixedPairProjection x u) = mixedPairProjection x (collision x t u) :=
  (collision_commute_of_graph (mixedPairProjection x)
    (fun _ _ h => pairGenerator_mixedPairProjection x g h) t u).symm

end QG.Scalar.Scattering

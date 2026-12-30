import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur
import QG.Scalar.Scattering.LowerClock.LiftIntegrability

/-! The lab-energy cutoff is exact on bounded-energy input waves. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

def activeEnergyCut (D : ℝ) (M : BlockLaw) : BlockLaw :=
  fun _ _ u v i j => if (total u).1 ≤ D then M _ _ u v i j else 0

theorem lifted_activeEnergyCut (p : Packets x) (M : BlockLaw) {r s n : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (u v : x.H.E) {D : ℝ} (hu : boundedEnergy x D u) :
    lifted p (activeEnergyCut D M) r s n u v = lifted p M r s n u v := by
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hL := (ae_shell_projections (p.coarea r s hr hs) (local_marginals (p.coarea r s hr hs))).1
  have hprod := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hL
  simp only [lifted, ite_eq_left (And.intro hr hs)]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro b _
  have hae : ∀ᵐ z : Shell n × (Shell r × Shell s) ∂(volume : Measure (Shell n)).prod (p.measure r s),
      ∀ i : Spins r, D < (total z.2.1).1 →
        x.F.wave (r+n) u (Fin.append (c.hbar⁻¹ • z.2.1) z.1) (Fin.append i b) = 0 :=
    ae_all_iff.mpr fun i => hprod.ae (wave_append_activeEnergy_support u (Fin.append i b) hu)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with k hk
  apply integral_congr_ae
  filter_upwards [hk] with z hz
  by_cases hE : (total z.1).1 ≤ D
  · simp [contraction, activeEnergyCut, hE]
  · have hzero (i : Spins r) : spectator x u k b z.1 i = 0 := by
      simp [spectator, invariant, hz i (lt_of_not_ge hE)]
    simp [contraction, activeEnergyCut, hE, hzero]

theorem mass_le_lab_energy (P : Four) (hP : P ∈ futureCone) :
    invariantMass P ≤ P.1 := by
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hm := invariantMass_pos_of_future _ hP
  have hm' : (invariantMass P)^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  rw [minkowski, real_inner_self_eq_norm_sq] at hm'
  exact (sq_le_sq₀ hm.le hE.le).mp (by nlinarith only [hm', sq_nonneg ‖P.2‖])

/-- An upper bound on the mass-dependent envelope over the active energies
controls the actual prescribed ordinary family at one spectator count. -/
theorem exists_ordinary_lifted_energyBand (a b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : Constants} {x : Realized c}
      (p : Packets x) (A : CollisionData) (n : ℕ) (u v : x.H.E)
      (D : ℝ), 0 ≤ D → boundedEnergy x D u → boundedEnergy x D v →
      ∀ B : ℝ, 0 ≤ B →
      (∀ m : ℝ, 0 < m → m ≤ D → c.vertex * m < A.R (2+a+(2+b)) →
        normalizedOrdinaryEnvelope K c (2+a+(2+b)) m * m^(a+b) ≤ B) →
      ‖lifted p (fun _ _ => ordinaryBlock A c) (2+a) (2+b) n u v‖ ≤
        ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
        (Real.sqrt ((occupationRestMeasure a univ).toReal) *
          Real.sqrt ((occupationRestMeasure b univ).toReal) * B * Real.sqrt (D^(2+a+(2+b)))) *
        ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖ := by
  obtain ⟨K, hK, hpw⟩ := exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  refine ⟨K, hK, fun {c} {x} p A n u v D hD hu hv B hB hbound => ?_⟩
  let M := activeEnergyCut D (fun _ _ => ordinaryBlock A c)
  let W := activeEnergyCut D (fun _ _ => energyNormalizedOrdinary A c) (2+a) (2+b)
  rw [← lifted_activeEnergyCut p (fun _ _ => ordinaryBlock A c) (by omega) (by omega) u v hu]
  have hK' (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fun z : Shell (2+a) × Shell (2+b) => W z.1 z.2 i j) := by
    have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
      unfold total nullVec
      exact measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite he (measurable_energyNormalizedOrdinary A c i j) measurable_const
  have hMW (i : Spins (2+a)) (j : Spins (2+b)) :
      ∀ᵐ z ∂p.measure (2+a) (2+b), M (2+a) (2+b) z.1 z.2 i j =
        W z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ) := by
    filter_upwards with z
    by_cases hE : (total z.1).1 ≤ D
    · simpa only [M, W, activeEnergyCut, ite_eq_left hE] using
        ordinaryBlock_eq_energyNormalized_mul A c (by omega) (by omega) z.1 z.2 i j
    · simp [M, W, activeEnergyCut, hE]
  apply lifted_le_of_balanced_pointwise p a b M W n u v hD hu hv hK' hMW hB
  intro u' v' i j huv
  by_cases hE : (total u').1 ≤ D
  · by_cases hW : ordinaryWindow A c u' v' = 0
    · simpa [W, activeEnergyCut, hE, energyNormalizedOrdinary, ordinaryBlock, hW] using hB
    have hm := ordinaryWindow_mass_pos A c (by omega) (by omega) u' v' hW
    have hP := ordinary_total_future_of_mass_pos u' hm
    have hR := ordinaryWindow_mass_scale_lt A c u' v' hW
    have hpoint := hpw A c u' v' i j huv
    simp only [W, activeEnergyCut, ite_eq_left hE]
    exact (mul_le_mul_of_nonneg_right hpoint (pow_nonneg hm.le _)).trans
      (hbound _ hm ((mass_le_lab_energy _ hP).trans hE) hR)
  · simpa [W, activeEnergyCut, hE] using hB

end QG.Scalar.Scattering

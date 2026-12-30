import QG.Scalar.Scattering.Clustering.ClusterCoefficient
import QG.Scalar.Scattering.Clustering.ClusterDiagonal

/-! Generator linearity at a fixed total occupation and uniform spectator bounds. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral Fields
open QG.Approximation (applied applied_eq)

open private clusterSlices_countEntire from QG.Scalar.Scattering.Clustering.ClusterSlices

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- A fixed total occupation of the coherent product can be collected before
applying the generator. Each summand is on the collision core. -/
theorem clusterPower_applied_sum (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (g : GeneratorLaw p A true) {k : ℕ}
    (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i)) {D : ℝ} (hD : 0 ≤ D)
    (hSupp : ∀ i, ∀ q : Space3, D < ‖q‖ → f i q = 0) (N : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ N,
      applied x.K.operator (clusterProduct x
        (fun i => orderedCount S (a i) (S.expVec (f i))))) =
      applied x.K.operator (orderedCount S N (S.expVec (∑ i, f i))) := by
  let u (a : Fin k → ℕ) (i : Fin k) := orderedCount S (a i) (S.expVec (f i))
  have hGraph (a : Fin k → ℕ) :
      Graph x.K.operator (clusterProduct x (u a))
        (applied x.K.operator (clusterProduct x (u a))) := by
    let M := ∑ i, a i
    let E := (M : ℝ) * (c.hbar * D)
    have hBand (i : Fin k) : boundedEnergy x E (u a i) ∧ finiteCount x M (u a i) :=
      clusterPowerSpan_support S hF hD (Submodule.subset_span
        ⟨a i, Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i),
          f i, hf i, hSupp i, rfl⟩)
    have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg M) (mul_nonneg c.quantum.le hD)
    have hEnt (i : Fin k) : CountEntire S (u a i) :=
      clusterSlices_countEntire S hF (hBand i).2
    have hDom := g.1 ⟨k*M, (k : ℝ)*E,
      clusterProduct_boundedEnergy S hF ho hE (fun i => (hBand i).1) hEnt,
      clusterProduct_finiteCount S hF ho (fun i => (hBand i).2)⟩
    have hg : Graph x.K.operator (clusterProduct x (u a)) (x.K.operator.toFun ⟨_, hDom⟩) :=
      ⟨hDom, rfl⟩
    rwa [← applied_eq hg] at hg
  have hSum := graphSum (Finset.piAntidiag Finset.univ N) (fun _ => (1 : ℂ)) hGraph
  simp only [one_smul, u] at hSum
  have hEnt (i : Fin k) : CountEntire S (S.expVec (f i)) := countEntire_expVec S (hf i)
  have hProduct : clusterProduct x (fun i => S.expVec (f i)) = S.expVec (∑ i, f i) :=
    bosonProduct_unique S hF (clusterProduct_spec S hF ho hEnt)
      (bosonProduct_expVec S hF ho f hf)
  rw [clusterProduct_diagonal S hF ho _ hEnt, hProduct] at hSum
  exact (applied_eq hSum).symm

/-- A vanishing finite array stays vanishing after attaching any of these
translated coherent spectator components. -/
theorem clusterSpectator_tendsto (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i))
    (y : ℕ → Fin k → Four) (N n : ℕ) (d : ℕ → ℕ → x.H.E)
    (hd : ∀ j ∈ Finset.range (min N n + 1), Tendsto (fun m => d m j) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ j ∈ Finset.range (min N n + 1),
      (orderedSplit S j (n-j)).adjoint
        (orderedPure (orderedCount S j (S.expVec (∑ i, translateAmp (y m i) (f i))))
          (d m j))) atTop (𝓝 0) := by
  let u (m : ℕ) := S.expVec (∑ i, translateAmp (y m i) (f i))
  let B : ℝ := ∏ i, countMass S ((2 : ℝ)^k) (S.expVec (f i))
  have hBound (m j : ℕ) : ‖orderedCount S j (u m)‖ ≤ B := by
    have hEnt (i : Fin k) : CountEntire S (freeTranslation x (y m i) (S.expVec (f i))) :=
      (countEntire_freeTranslation_iff S hF _ _).mpr (countEntire_expVec S (hf i))
    obtain ⟨hu, hMass⟩ := bosonProduct_countEntire S hF ho hEnt
      (bosonProduct_freeTranslation_expVec S hF ho (y m) f hf)
    have hAt : ‖orderedCount S j (u m)‖ ≤ countMass S 1 (u m) := by
      simpa only [countMass, one_pow, one_mul] using
        (hu 1 le_rfl).le_tsum j (fun i _ => by positivity)
    refine hAt.trans ?_
    simpa only [B, mul_one, countMass_freeTranslation S hF] using hMass 1 le_rfl
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (min N n + 1)) :
      Tendsto (fun m => (orderedSplit S j (n-j)).adjoint
        (orderedPure (orderedCount S j (u m)) (d m j))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let C := ‖orderedSplit S j (n-j)‖
    refine squeeze_zero' (g := fun m => C * B * ‖d m j‖) (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun m => ?_) ?_
    · calc
        _ ≤ C * (‖orderedCount S j (u m)‖ * ‖d m j‖) := by
          simpa only [C, LinearIsometryEquiv.norm_map, orderedPure_norm] using
            (orderedSplit S j (n-j)).adjoint.le_opNorm
              (orderedPure (orderedCount S j (u m)) (d m j))
        _ ≤ C * B * ‖d m j‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hBound m j) (norm_nonneg _)) (show 0 ≤ C from norm_nonneg (orderedSplit S j (n-j)))
    · simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp (hd j hj)).const_mul (C * B)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (min N n + 1)) hTerm

end QG.Scalar.Scattering

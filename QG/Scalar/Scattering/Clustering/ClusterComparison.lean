import QG.Scalar.Scattering.Clustering.ClusterUniform
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! The conditional cluster property from finite-core defect decay. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral
open QG.Approximation (applied applied_eq)

open private exists_clusterApplied_bound from QG.Scalar.Scattering.Clustering.ClusterDefect
open private collisionOrbit_continuous from QG.Scalar.Scattering.Collision.Generators.CollisionTaylor

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterComparison_zero (u : x.H.E) : collision x 0 u = u := by
  change x.K.bounded (wave 0) u = u
  rw [waveZero, boundedOne]

private theorem clusterComparison_inverse (s : ℝ) (u : x.H.E) :
    (collisionUnitary x s).symm u = collisionUnitary x (-s) u := by
  apply (collisionUnitary x s).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [collisionUnitary_apply, collision_add, add_neg_cancel, clusterComparison_zero]

private theorem clusterComparison_pulled_deriv (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} {u : Fin k → x.H.E}
    (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i))
    (z : Fin k → Four) (t : ℝ) :
    let a (s : ℝ) (i : Fin k) := freeTranslation x (z i) (collision x s (u i))
    HasDerivAt (fun s => (collisionUnitary x s).symm (clusterProduct x (a s)))
      ((collisionUnitary x t).symm (Complex.I • (-clusterDefect x z (fun i => collision x t (u i))))) t := by
  let K := applied x.K.operator
  let a (s : ℝ) (i : Fin k) := freeTranslation x (z i) (collision x s (u i))
  let V (s : ℝ) := clusterProduct x (a s)
  let b (i : Fin k) := freeTranslation x (z i) (collision x t (K (u i)))
  obtain ⟨_, _, hInput⟩ := exists_clusterApplied_bound S hF h g hr hD (B := 1) le_rfl
  have huG (i : Fin k) : Graph x.K.operator (u i) (K (u i)) :=
    (hInput (u i) (huE i) (hu i)).1
  have hV : HasDerivAt V (Complex.I • clusterTangent x (a t) b) t :=
    hasDerivAt_clusterOrbit S hF ho h g hr hD huE hu huG z t
  have hVE : CountEntire S (V t) ∧ boundedEnergy x ((k : ℝ)*D) (V t) :=
    clusterOrbit_countEntire_boundedEnergy S hF ho h g hr hD huE hu z t
  obtain ⟨_, _, hOutput⟩ := exists_clusterApplied_bound S hF h g hr
    (mul_nonneg (Nat.cast_nonneg k) hD) (B := 1) le_rfl
  have hVG : Graph x.K.operator (V t) (K (V t)) := (hOutput (V t) hVE.2 hVE.1).1
  have hPull : Graph x.K.operator ((collisionUnitary x t).symm (V t))
      ((collisionUnitary x t).symm (K (V t))) := by
    simpa only [clusterComparison_inverse] using collisionUnitary_graph hVG (-t)
  have hFixed : HasDerivAt (fun s => collisionUnitary x s ((collisionUnitary x t).symm (V t)))
      (Complex.I • K (V t)) t := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using collisionUnitary_deriv hPull t
  have hd := Fields.inverse_unitary_column_deriv (U := collisionUnitary x)
    (fun u => (collisionOrbit_continuous x u).continuousAt) hFixed hV
  have hKU (i : Fin k) : K (collision x t (u i)) = collision x t (K (u i)) :=
    applied_eq (collisionUnitary_graph (huG i) t)
  have hdef : clusterTangent x (a t) b - K (V t) =
      -clusterDefect x z (fun i => collision x t (u i)) := by
    simp only [clusterDefect, neg_sub]
    change clusterTangent x (a t) b - K (V t) =
      clusterTangent x (a t)
        (fun i => freeTranslation x (z i) (K (collision x t (u i)))) - K (V t)
    have hb : b = fun i => freeTranslation x (z i) (K (collision x t (u i))) :=
      funext fun i => congrArg (freeTranslation x (z i)) (hKU i).symm
    rw [hb]
  rw [← smul_sub, hdef] at hd
  exact hd

/-- Decay of the finite-core derivation defect supplies the full cluster
property for exponential-domain inputs. -/
theorem cluster_of_finite_decay (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hdec : FiniteClusterDecay x) : Cluster x := by
  intro k u hExp y hSep R ε hR hε
  choose E hE using fun i => (hExp i).1
  let D := ∑ i : Fin k, max 0 (E i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have huE (i : Fin k) : boundedEnergy x D (u i) := by
    refine boundedEnergy_mono ((le_max_right 0 (E i)).trans ?_) (hE i)
    exact Finset.single_le_sum (f := fun j => max 0 (E j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  have hu (i : Fin k) : CountEntire S (u i) := countEntire_of_expDomain S hF (hExp i)
  let v (m : ℕ) := clusterProduct x (fun i => freeTranslation x (y m i) (u i))
  have hv (m : ℕ) : BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) (v m) :=
    clusterProduct_spec S hF ho (fun i =>
      (countEntire_freeTranslation_iff S hF (y m i) _).mpr (hu i))
  have hNorm := tendsto_bosonProduct_norm_spacelike S hF ho u hu y hSep hv
  let δ := ε / (2*R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hSmall : δ * R < ε := by
    have he : δ * R = ε/2 := by dsimp [δ]; field_simp [hR.ne']
    rw [he]
    linarith
  have hDef := eventually_clusterDefect_orbit S hF ho h g hr hdec hD u huE hu y hSep hR hδ
  filter_upwards [(Metric.tendsto_nhds.mp hNorm) ε hε, hDef] with m hnorm hm
  refine ⟨v m, hv m, by simpa only [Real.dist_eq] using hnorm, ?_⟩
  intro t ht
  let a (s : ℝ) (i : Fin k) := freeTranslation x (y m i) (collision x s (u i))
  let V (s : ℝ) := clusterProduct x (a s)
  let F (s : ℝ) := (collisionUnitary x s).symm (V s)
  let Q (s : ℝ) := (collisionUnitary x s).symm
    (Complex.I • (-clusterDefect x (y m) (fun i => collision x s (u i))))
  have hd (s : ℝ) : HasDerivAt F (Q s) s :=
    clusterComparison_pulled_deriv S hF ho h g hr hD huE hu (y m) s
  have hQ (s : ℝ) (hs : s ∈ Icc (-R) R) : ‖Q s‖ ≤ δ := by
    dsimp only [Q]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul, norm_neg]
    exact (hm s (abs_le.mpr hs)).le
  have hzero : (0 : ℝ) ∈ Icc (-R) R := abs_le.mp (by rw [abs_zero]; exact hR.le)
  have hMove : ‖F t - F 0‖ ≤ δ * ‖t - 0‖ :=
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd s).hasDerivWithinAt) hQ hzero (abs_le.mp ht)
  have hF₀ : F 0 = v m := by
    apply (collisionUnitary x 0).injective
    simp only [F, LinearIsometryEquiv.apply_symm_apply, V, a, v, collisionUnitary_apply,
      clusterComparison_zero]
  refine ⟨V t, clusterProduct_spec S hF ho (fun i =>
    (countEntire_freeTranslation_iff S hF (y m i) _).mpr
      (collision_countEntire S hF h g hr hD (huE i) (hu i) t)), ?_⟩
  calc
    ‖collision x t (v m) - V t‖ = ‖F t - F 0‖ := by
      rw [norm_sub_rev, ← (collisionUnitary x t).symm.norm_map, map_sub,
        ← collisionUnitary_apply, LinearIsometryEquiv.symm_apply_apply, hF₀]
    _ ≤ δ * ‖t - 0‖ := hMove
    _ ≤ δ * R := by simpa only [sub_zero, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left ht hδ.le
    _ < ε := hSmall

end QG.Scalar.Scattering

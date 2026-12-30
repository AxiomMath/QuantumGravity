import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.PairComparison.PairGenerator

/-! Absolute integrability and the canonical active sections from
weighted Cartesian marginals. One unchanged column localizes each
mixed contraction to the common bounded-energy shell of the block. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {x : Realized c}

private theorem invariant_cartesian_of_massShell {m : ℕ}
    (F : Sector m) {z : Shell m} (hz : massShell z) :
    invariant c (cartesian c F) z = F z := by
  have hj : 0 < jac c z := by
    unfold jac
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hz.1 i))) (pow_pos c.quantum _))
  funext i
  simp only [invariant, cartesian, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')

/-- Both active terms of a block admit the specified section integrals.
No energy support of the transformed sector is needed. -/
theorem activeRadialSections_of_weightedMarginals (p : Packets x) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (r s n : ℕ) (K : KernelRS (2+r) (2+s)) {D : ℝ}
    (hK : ∀ i j, Measurable (fun z : Shell (2+r) × Shell (2+s) => K z.1 z.2 i j))
    (hW : ShellWeightedMarginals p K D)
    (u v : x.H.E) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    Canonical.RadialForms.Sections x (Canonical.RadialForms.active p ϑ width K)
      (Canonical.RadialForms.activeDomain p ϑ width K) n u v := by
  let μ := p.measure (2+r) (2+s)
  let ν : Measure (Shell n) := volume
  have hμ : Conservation μ := p.coarea _ _ (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
  have hc := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  refine activeRadialSections_of_finiteIntegral p ϑ hw r s n K hK u v ?_ ?_
  · intro a
    let U (k : Shell n) (q : Shell (2+r)) (i : Spins (2+r)) :=
      x.F.wave (2+r+n) u (Fin.append q k) (Fin.append i a)
    let V (k : Shell n) : Sector (2+s) := cartesian c (transform ϑ width (spectator x v k a))
    have h := integrable_cartesian_contraction_of_weightedMarginals p (by omega) (by omega) K
      hK hW U V (fun i => wave_append_cartesian_memLp u _) (memLp_spectator_radial_cartesian ϑ hw s n v a) ?_
    · refine (h.congr ?_).hasFiniteIntegral
      filter_upwards [hc] with z hz
      have ht := invariant_cartesian_of_massShell (c := c) (transform ϑ width (spectator x v z.1 a)) hz.2.1
      unfold contraction
      simp only [U, V, ht]
      rfl
    · filter_upwards [hc, ae_all_iff.mpr fun i =>
        (QuasiMeasurePreserving.prodMap νid hL).ae (wave_append_activeEnergy_support u (Fin.append i a) hu)] with z hz hzu
      intro h
      have hD : D < (total z.2.1).1 := h.elim id (fun h' => by rwa [hz.2.2])
      exact Or.inl (funext fun i => hzu i hD)
  · intro a
    let U (k : Shell n) : Sector (2+r) := cartesian c (transform ϑ width (spectator x u k a))
    let V (k : Shell n) (q : Shell (2+s)) (j : Spins (2+s)) :=
      x.F.wave (2+s+n) v (Fin.append q k) (Fin.append j a)
    have h := integrable_cartesian_contraction_of_weightedMarginals p (by omega) (by omega) K
      hK hW U V (memLp_spectator_radial_cartesian ϑ hw r n u a) (fun j => wave_append_cartesian_memLp v _) ?_
    · refine (h.congr ?_).hasFiniteIntegral
      filter_upwards [hc] with z hz
      have ht := invariant_cartesian_of_massShell (c := c) (transform ϑ width (spectator x u z.1 a)) hz.1
      unfold contraction
      simp only [U, V, ht]
      rfl
    · filter_upwards [hc, ae_all_iff.mpr fun j =>
        (QuasiMeasurePreserving.prodMap νid hR).ae (wave_append_activeEnergy_support v (Fin.append j a) hv)] with z hz hzv
      intro h
      have hD : D < (total z.2.2).1 := h.elim (fun h' => by rwa [← hz.2.2]) id
      exact Or.inr (funext fun j => hzv j hD)

/-- The actual pair block satisfies the two active-section contracts
for both prescriptions with arbitrary valid radial width. -/
theorem pair_activeRadialSections (p : Packets x) (A : CollisionData) (adjusted : Bool)
    (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width) (n : ℕ) {D : ℝ}
    (u v : x.H.E) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    Canonical.RadialForms.Sections x
      (Canonical.RadialForms.active p ϑ width (pairKernel A c adjusted))
      (Canonical.RadialForms.activeDomain p ϑ width (pairKernel A c adjusted)) n u v :=
  activeRadialSections_of_weightedMarginals p ϑ hw 0 0 n _ (measurable_pairKernel A c adjusted)
    (pairWeightedMarginals_of_fibreSchur p _ (measurable_pairKernel A c adjusted)
      (pairFibreSchurBound_of_energy_normalized (pairFibreSchurBound_energyNormalized A c adjusted D)))
    u v hu hv

end QG.Scalar.Scattering

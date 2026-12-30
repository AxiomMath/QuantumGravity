import QG.Scalar.Scattering.Delay.DelayMaskLimit
import QG.Scalar.Scattering.Gram
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import Mathlib

/-! Compression of sector position limits into the exact realized Fock space. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

open private positionCoord momentumCoord lpMultiplier closeWeight_bounds closeWeight_measurable from QG.Canonical.RadialDelay

private theorem lpMultiplier_ae {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → ℂ} (hf : IsBoundedBorel f) (hn : ∀ z, ‖f z‖ ≤ 1)
    (u : Lp ℂ 2 μ) :
    ⇑(lpMultiplier f hf hn u) =ᵐ[μ] f * ⇑u :=
  sqCoe (bbTimes hf (Lp.memLp u))

theorem lpMultiplier_normSq {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → ℂ} (hf : IsBoundedBorel f) (hn : ∀ z, ‖f z‖ ≤ 1)
    (u : Lp ℂ 2 μ) :
    ‖lpMultiplier f hf hn u‖ ^ 2 = ∫ z, ‖f z * u z‖ ^ 2 ∂μ :=
  sqNorm (bbTimes hf (Lp.memLp u))

/-- The exact sector coordinate of the frozen delay compression. -/
abbrev delayPositionCoordinate {c : Constants} (x : Realized c) {n : ℕ} (s : Spins n) :=
  positionCoord x s

/-- Pairwise square-norm limits for a physical occupation imply strong decay
of the exact close-position operation compressed to Fock space. -/
theorem delayB_free_tendsto_of_sector_pairs {c : Constants} (x : Realized c)
    (g : Bump) (n : ℕ) (D : ℝ) (v : x.H.E)
    (hpair : ∀ (s : Spins n) (p : Fin n × Fin n), p.1 < p.2 →
      Tendsto (fun t : ℝ => ∫ z, ‖(delayPairWeight c g D p z : ℂ) *
        delayPositionCoordinate x s (x.F.free t v) z‖ ^ 2) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t : ℝ => B x g n D (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  unfold B
  dsimp only
  simp_rw [sum_apply, ContinuousLinearMap.comp_apply]
  have h (s : Spins n) := closeWeight_normSq_tendsto_of_pairs c g D
    (ψ := fun t => ⇑(delayPositionCoordinate x s (x.F.free t v)))
    (fun _ => Lp.memLp _) (hpair s)
  let b (z : Position n) : ℂ := closeWeight c g D z
  have hw : ∀ z, ‖b z‖ ≤ 1 := by
    intro z
    have hh := closeWeight_bounds c g D z
    rw [show b z = (closeWeight c g D z : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg hh.1]
    exact hh.2
  let T := lpMultiplier (μ := (volume : Measure (Position n))) b ⟨closeWeight_measurable c g D, 1, hw⟩ hw
  have hterm (s : Spins n) :
      Tendsto (fun t : ℝ => (positionCoord x s).adjoint (T (positionCoord x s
        (x.F.free t v)))) (cocompact ℝ) (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => ‖T (positionCoord x s (x.F.free t v))‖ ^ 2)
        (cocompact ℝ) (𝓝 0) := by
      refine (h s).congr fun t => ?_
      exact (lpMultiplier_normSq ⟨closeWeight_measurable c g D, 1, hw⟩ hw _).symm
    have hn := hsq.sqrt
    have ht : Tendsto (fun t : ℝ => T (positionCoord x s (x.F.free t v)))
        (cocompact ℝ) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
          rw [Real.sqrt_zero] at hn
          exact hn.congr fun t => Real.sqrt_sq (norm_nonneg _))
    have he := ((positionCoord x s).adjoint.continuous.tendsto 0).comp ht
    rw [map_zero] at he
    exact he.congr fun _ => rfl
  simpa only [Finset.sum_const_zero, T, b] using
    tendsto_finsetSum (Finset.univ : Finset (Spins n)) (fun s _ => hterm s)

theorem delayFreeCommutation_of_energyProjection {c : Constants} (x : Realized c)
    {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ) (v : x.H.E) :
    x.F.energy.P S (x.F.free t v) = x.F.free t (x.F.energy.P S v) := by
  rw [← boundedInd x.F.energy hS, Fock.free,
    boundedMul x.F.energy (indBB hS) (forwardBB _ _),
    boundedMul x.F.energy (forwardBB _ _) (indBB hS), mul_comm]

/-- Conjugating a strongly vanishing close-position operation by the same
free Fock group preserves its zero limit. -/
theorem delay_free_conjugate_tendsto_of_right {c : Constants} (x : Realized c)
    (T : Op x.H) (v : x.H.E)
    (h : Tendsto (fun t : ℝ => T (x.F.free t v)) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t : ℝ => x.F.free (-t) (T (x.F.free t v))) (cocompact ℝ) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [free_norm] using tendsto_zero_iff_norm_tendsto_zero.mp h

/-- Strong decay of each actual sector close-position operation gives strong
decay of the prescribed finite upper-cell compression. -/
theorem delayLI_free_tendsto_of_B {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (j : ℕ)
    (h : ∀ n v, Tendsto (fun t : ℝ => B x A.g n (A.D n) (x.F.free t v))
      (cocompact ℝ) (𝓝 0)) (v : x.H.E) :
    Tendsto (fun t : ℝ => LI x A j (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let S := (fun e : ℝ => e / c.mass) ⁻¹' M.cell j
  have hS : MeasurableSet S :=
    measurableSet_Ico.preimage (measurable_id.div_const _)
  let P := cellProjection x M j
  let I := Finset.Icc 5 ⌊(1 + M.edge (j + 1)) ^ 4⌋₊
  have hlim : Tendsto (fun t : ℝ => ∑ n ∈ I, B x A.g n (A.D n) (x.F.free t (P v)))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum I (fun n _ => h n (P v))
  have hout := (P.continuous.tendsto 0).comp hlim
  rw [map_zero] at hout
  exact hout.congr fun t => by
    simp only [Function.comp_apply, LI, P, I, mul_apply_eq_comp,
      sum_apply, ← delayFreeCommutation_of_energyProjection x hS,
      cellProjection, S]

private theorem momentumCoord_ae {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) (v : x.H.E) :
    ⇑(momentumCoord x s v) =ᵐ[volume] fun p => x.F.wave n v p s := by
  let C : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  exact C.coordinate_ae ⟨n, s⟩ v

theorem delayPna_inner {c : Constants} (x : Realized c) {M : UpperMesh}
    (A : Design c M) (n : ℕ) (a : ℤ) (u v : x.H.E) :
    ⟪u, Pna x A n a v⟫_ℂ =
      ∑ s : Spins n, ∫ p, conj (x.F.wave n u p s) *
        (ind (pieceSet c A.windows n a) p * x.F.wave n v p s) := by
  unfold Pna
  dsimp only
  simp_rw [sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [momentumCoord_ae x s u, momentumCoord_ae x s v,
    lpMultiplier_ae (indBB (A.pieceBorel n a)) (μ := (volume : Measure (Shell n)))
      (fun p => by by_cases hp : p ∈ pieceSet c A.windows n a <;> simp [ind, hp])
      (momentumCoord x s v)] with p hu hv hm
  rw [RCLike.inner_apply, hu, hm, Pi.mul_apply, hv, mul_comm]

theorem forward_star (h t : ℝ) :
    star (forward h (-t)) = forward h t := by
  rw [forwardWave, forwardWave, ← waveNeg]
  simp only [neg_neg, neg_div]

/-- The exact momentum-piece compression commutes with the realized free
evolution, since both multiply the same ordered Cartesian waves. -/
theorem delayPna_free_commute {c : Constants} (x : Realized c) {M : UpperMesh}
    (A : Design c M) (n : ℕ) (a : ℤ) (t : ℝ) (v : x.H.E) :
    Pna x A n a (x.F.free t v) = x.F.free t (Pna x A n a v) := by
  refine ext_inner_left ℂ fun u => ?_
  have hAdj : (x.F.free (-t)).adjoint = x.F.free t := by
    rw [Fock.free, Fock.free, boundedAdj x.F.energy (forwardBB _ _), forward_star]
  rw [← hAdj, ContinuousLinearMap.adjoint_inner_right, delayPna_inner, delayPna_inner]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
      fock_energy_bounded_wave x.F (forwardBB c.hbar (-t)) n u] with p hv hu
  change x.F.wave n (x.F.free t v) p = _ at hv
  change x.F.wave n (x.F.free (-t) u) p = _ at hu
  rw [hAdj, hv, hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  have hphase := congrFun (forward_star c.hbar t) (freeTotal c.hbar p).1
  change conj (forward c.hbar (-t) (freeTotal c.hbar p).1) = _ at hphase
  rw [hphase]
  ring

/-- The frozen bracketed piece inherits strong decay from the sector
close-position operator. -/
theorem delayLna_free_tendsto_of_B {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ)
    (h : ∀ v, Tendsto (fun t : ℝ => B x A.g n (A.D n) (x.F.free t v))
      (cocompact ℝ) (𝓝 0)) (v : x.H.E) :
    Tendsto (fun t : ℝ => Lna x A n a (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  have he := ((Pna x A n a).continuous.tendsto 0).comp (h (Pna x A n a v))
  rw [map_zero] at he
  exact he.congr fun t => by
    change Pna x A n a (B x A.g n (A.D n) (x.F.free t (Pna x A n a v))) =
      Pna x A n a (B x A.g n (A.D n) (Pna x A n a (x.F.free t v)))
    rw [delayPna_free_commute]


end QG.Scalar.Scattering

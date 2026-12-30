import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryStrictSurvival
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictFirstHitPotential
import QG.Scalar.BlackHoles.Microscopic.Residence.OccupiedResidenceNet

/-! The strict survivor at a fixed visit is one positive effect on the
original ordinary entrance. Its average trace is the numerical
first-hit survivor probability on exactly the same strict paths. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private sourceEdgeMatrix prefixCoefficient prefixCoefficient_amplitude ρuniform ρuniform_pos ρuniform_trace
  installed childWord trace_gram from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

private abbrev survivalPath (N : ℕ) (p : (upperTree A root).Node N)
    (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :=
  ((upperTree A root).path N p).amplitude (sourceEdgeMatrix A (F := F) G E) z

/-- The ordinary survival effect at the given first-hit cutoff. -/
def survivalEffect (N : ℕ) (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    Matrix (Fin (dimension d root.val)) (Fin (dimension d root.val)) ℂ :=
  ∑ p : (upperTree A root).Node N,
    (survivalPath A root (F := F) G E N p z)ᴴ * survivalPath A root (F := F) G E N p z

theorem survivalEffect_pos (N : ℕ) (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    (survivalEffect A root (F := F) G E N z).PosSemidef :=
  Matrix.posSemidef_sum _ fun p _ => Matrix.posSemidef_conjTranspose_mul_self
    (survivalPath A root (F := F) G E N p z)

theorem survivalEffect_quadratic (N : ℕ) (z : MixerTuple (LevelDimension (d := d) (initial := initial)))
    (u : Fin (dimension d root.val) → ℂ) :
    (dotProduct (star u) (survivalEffect A root (F := F) G E N z *ᵥ u)).re =
      ∑ p : (upperTree A root).Node N,
        ∑ i, ‖prefixCoefficient A root (F := F) (installTuple G z) E u N p i‖ ^ 2 := by
  rw [survivalEffect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [prefixCoefficient_amplitude A root G E z]
  let K := survivalPath A root (F := F) G E N p z
  change (dotProduct (star u) ((Kᴴ*K) *ᵥ u)).re = ∑ i, ‖(K *ᵥ u) i‖ ^ 2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star ((K *ᵥ u) i) * (K *ᵥ u) i).re = _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The trace of the effect is the sum of the original Haar
prefix masses for the maximally mixed ordinary entrance. -/
theorem survivalEffect_trace_eq_prefix (N : ℕ)
    (z : MixerTuple (LevelDimension (d := d) (initial := initial))) :
    (survivalEffect A root (F := F) G E N z).trace.re / (dimension d root.val : ℝ) =
      ∑ p : (upperTree A root).Node N,
        (upperTree A root).mass (sourceEdgeMatrix A (F := F) G E)
          (ρuniform (dimension d root.val)) N p z := by
  rw [survivalEffect, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  let K := survivalPath A root (F := F) G E N p z
  change (Matrix.trace (Kᴴ * K)).re / (dimension d root.val : ℝ) =
    (Matrix.trace (K * ρuniform (dimension d root.val) * Kᴴ)).re
  simp only [ρuniform, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul]
  rw [Matrix.trace_mul_comm K Kᴴ]
  change _ = Complex.reCLM ((dimension d root.val : ℝ)⁻¹ • (Kᴴ * K).trace)
  rw [map_smul, Complex.reCLM_apply, smul_eq_mul, div_eq_inv_mul]

private theorem survivalSubstochastic :
    (upperTree A root).Substochastic (sourceEdgeMatrix A (F := F) G E) :=
  upperTree_substochastic A _ root rfl

/-- Normalized contact probabilities on the exact surviving prefix
tree, expressed before the source mixer is drawn. -/
def survivalWordProbability (i : ℕ) (a : (upperTree A root).Node i)
    (b : (upperTree A root).Child i a) : ℝ :=
  ((upperTree A root).row _ (survivalSubstochastic A root (F := F) G E) i a).probability b

/-- The exact surviving row is the original stationary transition
restricted to the retained ordinary word. -/
theorem survivalWordProbability_eq_transition (i : ℕ) (a : (upperTree A root).Node i)
    (b : (upperTree A root).Child i a) :
    survivalWordProbability A root (F := F) G E i a b =
      IdleLaw.transition (installed A (F := F) (identityData (initial := initial) G) E)
        ((upperTree A root).level i a).val (childWord A root i a b).val := by
  rcases b with ⟨⟨p,v⟩,hp⟩
  change p = a at hp
  subst p
  let rootLevel := ((upperTree A root).level i a).val
  let g := installed A (F := F) (identityData (initial := initial) G) E
  let C := wordColumn A g rootLevel v.val
  change (Matrix.trace (Cᴴ * C)).re / (dimension d rootLevel : ℝ) =
    IdleLaw.transition g rootLevel v.val.val
  unfold IdleLaw.transition
  congr 1
  exact trace_gram C

/-- A first-hit potential for the original stationary word probabilities
bounds the normalized trace of the installed survival effect in Haar mean. -/
theorem survivalEffect_trace_mean_le (N : ℕ) (W : ℕ → UpperLevel (d := d) initial → ℝ)
    (hW : 0 ≤ W 0 root)
    (hterminal : ∀ b : (upperTree A root).Node N, 1 ≤ W N ((upperTree A root).level N b))
    (hrow : ∀ i < N, ∀ a : (upperTree A root).Node i,
      (∑ b : (upperTree A root).Child i a,
          survivalWordProbability A root (F := F) G E i a b * W (i+1) ((upperTree A root).level (i+1) b.val)) ≤
        W i ((upperTree A root).level i a)) :
    (∫ z, (survivalEffect A root (F := F) G E N z).trace.re / (dimension d root.val : ℝ)
      ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ W 0 root := by
  simp_rw [survivalEffect_trace_eq_prefix]
  exact (upperTree A root).survival_mean_le_of_weight _ (survivalSubstochastic A root (F := F) G E)
    (ρuniform_pos _) (ρuniform_trace _ (dimension_pos d _)) N W hW hterminal hrow

end QG.Scalar.Microscopic.StationaryFirstZeroTrace

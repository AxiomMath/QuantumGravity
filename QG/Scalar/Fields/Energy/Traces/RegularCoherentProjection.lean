import QG.Boson.Ordinary
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Cosmology.Model.Windows

/-! The finite-mode coherent projection, including the identity on spectators,
on the original completed sectors. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Geometry.DifferenceProof

open private pairSubLeft pairSubRight from QG.Scalar.Geometry.Normalization.DifferenceCalculus

variable {H : Hilbert} (S : Sectors H) (P : DS.Modes)

private theorem modeVector_valid (z : EuclideanSpace ℂ (Fin P.d)) : Amplitude (P.vector z) :=
  amplitudeSum _ fun i _ => amplitude_smul (z i) (P.valid i)

private theorem modeProject_valid (f : Amp) : Amplitude (P.project f) :=
  amplitudeSum _ fun i _ => amplitude_smul (pairAmp (P.b i) f) (P.valid i)

private theorem modeProject_pair (i : Fin P.d) (f : Amp) :
    pairAmp (P.b i) (P.project f) = pairAmp (P.b i) f := by
  rw [DS.Modes.project, pairSumRight _ (fun j _ => amplitude_smul _ (P.valid j)) (P.valid i)]
  simp [pair_smul_right, P.ortho, mul_ite]

private theorem modeVector_pair (i : Fin P.d) (z : EuclideanSpace ℂ (Fin P.d)) :
    pairAmp (P.b i) (P.vector z) = z i := by
  rw [DS.Modes.vector, pairSumRight _ (fun j _ => amplitude_smul _ (P.valid j)) (P.valid i)]
  simp [pair_smul_right, P.ortho, mul_ite]

private theorem modeVector_square (z : EuclideanSpace ℂ (Fin P.d)) :
    pairAmp (P.vector z) (P.vector z) = (‖z‖ ^ 2 : ℝ) := by
  conv_lhs => lhs; rw [DS.Modes.vector]
  rw [pairSumLeft _ (fun i _ => amplitude_smul _ (P.valid i)) (modeVector_valid P z)]
  simp_rw [pair_smul_left, modeVector_pair]
  calc
    _ = ⟪z, z⟫_ℂ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.inner_apply, mul_comm]
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl

private def spectatorSpan : Submodule ℂ H.E :=
  Submodule.span ℂ (S.expVec '' {f : Amp | Amplitude f ∧ ∀ i, pairAmp (P.b i) f = 0})

private theorem spectator_pair_vector {u : Amp} (hu : Amplitude u)
    (h : ∀ i, pairAmp (P.b i) u = 0) (z : EuclideanSpace ℂ (Fin P.d)) :
    pairAmp u (P.vector z) = 0 := by
  rw [DS.Modes.vector, pairSumRight _ (fun i _ => amplitude_smul _ (P.valid i)) hu]
  simp_rw [pair_smul_right, ← pair_conj (P.b _) u, h, map_zero, mul_zero, Finset.sum_const_zero]

private theorem spectator_pair_project {u f : Amp} (hu : Amplitude u)
    (h : ∀ i, pairAmp (P.b i) u = 0) :
    pairAmp u (P.project f) = 0 := by
  rw [DS.Modes.project, pairSumRight _ (fun i _ => amplitude_smul _ (P.valid i)) hu]
  simp_rw [pair_smul_right, ← pair_conj (P.b _) u, h, map_zero, mul_zero, Finset.sum_const_zero]

private theorem spectator_projection_exp {f : Amp} (hf : Amplitude f) :
    (spectatorSpan S P).topologicalClosure.starProjection (S.expVec f) =
      S.expVec (f - P.project f) := by
  have hg := amplitude_sub hf (modeProject_valid P f)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨f - P.project f, ⟨hg, fun i => ?_⟩, rfl⟩
    rw [pairSubRight hf (modeProject_valid P f) (P.valid i), modeProject_pair P i, sub_self]
  · rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun w _ => ⟪w, S.expVec f - S.expVec (f - P.project f)⟫_ℂ = 0)
      ?_ (by simp) (by intro _ _ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero])
      (by intro _ _ _ h; rw [inner_smul_left, h, mul_zero]) hw
    rintro _ ⟨u, ⟨hu, horth⟩, rfl⟩
    rw [inner_sub_right, S.coherent_pair hu hf, S.coherent_pair hu hg,
      pairSubRight hf (modeProject_valid P f) hu, spectator_pair_project P hu horth, sub_zero, sub_self]

/-- The coherent projection in the chosen modes, tensored with spectator identity. -/
def regularCoherentProjection (z : EuclideanSpace ℂ (Fin P.d)) : Op H :=
  let D := unitaryOp (S.displacement (P.vector z))
  D * (spectatorSpan S P).topologicalClosure.starProjection * D.adjoint

theorem regularCoherentProjection_selfAdjoint (z : EuclideanSpace ℂ (Fin P.d)) :
    IsSelfAdjoint (regularCoherentProjection S P z) := by
  unfold regularCoherentProjection
  change IsSelfAdjoint (_ * _ * star _)
  unfold IsSelfAdjoint
  rw [star_mul, star_mul, star_star, isSelfAdjoint_starProjection _, mul_assoc]

theorem regularCoherentProjection_norm_apply (z : EuclideanSpace ℂ (Fin P.d)) (v : H.E) :
    ‖regularCoherentProjection S P z v‖ ≤ ‖v‖ := by
  let D := S.displacement (P.vector z)
  have hD : (unitaryOp D).adjoint = unitaryOp D.symm := D.adjoint_eq_symm
  change ‖D ((spectatorSpan S P).topologicalClosure.starProjection ((unitaryOp D).adjoint v))‖ ≤ ‖v‖
  rw [hD, D.norm_map]
  exact ((spectatorSpan S P).topologicalClosure.norm_starProjection_apply_le _).trans
    (D.symm.norm_map v).le

/-- The exact covariance kernel uses ordinary exponential vectors and the same
finite mode projection as the coherent integral. -/
theorem regularCoherentProjection_entry (z : EuclideanSpace ℂ (Fin P.d))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec f, regularCoherentProjection S P z (S.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f (g - P.project g)) *
        Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g - (‖z‖ ^ 2 : ℝ)) := by
  let w := P.vector z
  let D := S.displacement w
  have hw : Amplitude w := modeVector_valid P z
  have hD : (unitaryOp D).adjoint = unitaryOp (S.displacement (-w)) := by
    have h : (unitaryOp D).adjoint = unitaryOp D.symm := D.adjoint_eq_symm
    rw [h]
    exact congrArg unitaryOp (S.displacement_symm hw)
  change ⟪S.expVec f, (unitaryOp D) ((spectatorSpan S P).topologicalClosure.starProjection
    ((unitaryOp D).adjoint (S.expVec g)))⟫_ℂ = _
  rw [← (unitaryOp D).adjoint_inner_left, hD]
  change ⟪S.displacement (-w) (S.expVec f), (spectatorSpan S P).topologicalClosure.starProjection
    (S.displacement (-w) (S.expVec g))⟫_ℂ = _
  rw [S.ordinary (amplitude_neg hw) hf, S.ordinary (amplitude_neg hw) hg, map_smul,
    spectator_projection_exp S P (amplitude_add (amplitude_neg hw) hg),
    inner_smul_left, inner_smul_right]
  have hproj : P.project (-w + g) = -w + P.project g := by
    have hrow (i : Fin P.d) : pairAmp (P.b i) (-w) = -z i := by
      rw [← neg_one_smul ℂ w, pair_smul_right]
      change (-1 : ℂ) * pairAmp (P.b i) (P.vector z) = _
      rw [modeVector_pair, neg_one_mul]
    have hrow_sum (i : Fin P.d) : pairAmp (P.b i) (-w + g) = -z i + pairAmp (P.b i) g := by
      rw [pair_add_right (amplitude_neg hw) hg (P.valid i), hrow]
    simp only [DS.Modes.project, hrow_sum, add_smul, Finset.sum_add_distrib, neg_smul,
      Finset.sum_neg_distrib]
    rfl
  rw [hproj, add_sub_add_left_eq_sub, S.coherent_pair (amplitude_add (amplitude_neg hw) hf)
    (amplitude_sub hg (modeProject_valid P g))]
  have hperp (i : Fin P.d) : pairAmp (P.b i) (g - P.project g) = 0 := by
    rw [pairSubRight hg (modeProject_valid P g) (P.valid i), modeProject_pair P i, sub_self]
  have horth : pairAmp w (g - P.project g) = 0 := by
    rw [← pair_conj, spectator_pair_vector P (amplitude_sub hg (modeProject_valid P g)) hperp, map_zero]
  rw [pair_add_left (amplitude_neg hw) hf (amplitude_sub hg (modeProject_valid P g))]
  have hneg (u : Amp) : pairAmp (-w) u = -pairAmp w u := by
    rw [← neg_one_smul ℂ w, pair_smul_left]
    simp
  have hself : pairAmp (-w) (-w) = pairAmp w w := by
    rw [hneg, ← neg_one_smul ℂ w, pair_smul_right]
    ring
  rw [hneg, horth, neg_zero, zero_add]
  simp only [shiftCoeff, hself, hneg, sub_neg_eq_add, ← Complex.exp_conj, map_add, map_neg,
    map_div₀, map_ofNat, pair_conj, ← Complex.exp_add]
  congr 1
  dsimp only [w]
  rw [modeVector_square]
  ring


private theorem modeVector_continuous : Continuous (fun z => ampLp (P.vector z)) := by
  have hs (z : EuclideanSpace ℂ (Fin P.d)) (s : Finset (Fin P.d)) :
      ampLp (∑ i ∈ s, z i • P.b i) = ∑ i ∈ s, z i • ampLp (P.b i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (amplitude_smul _ (P.valid i))
        (amplitudeSum s fun k _ => amplitude_smul _ (P.valid k)), ampLp_smul _ (P.valid i), ih]
  simp_rw [DS.Modes.vector, hs]
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).smul continuous_const

/-- The coherent projection is strongly continuous in its ordinary mode coordinate. -/
theorem regularCoherentProjection_continuous (v : H.E) :
    Continuous (fun z => regularCoherentProjection S P z v) := by
  let Q := (spectatorSpan S P).topologicalClosure.starProjection
  have hcolumn (z) : regularCoherentProjection S P z v =
      S.displacement (P.vector z) (Q (S.displacement (-P.vector z) v)) := by
    let D := S.displacement (P.vector z)
    change D (Q ((unitaryOp D).adjoint v)) = _
    have hD : (unitaryOp D).adjoint = unitaryOp D.symm := D.adjoint_eq_symm
    rw [hD, S.displacement_symm (modeVector_valid P z)]
    rfl
  simp_rw [hcolumn]
  rw [continuous_iff_continuousAt]
  intro z
  apply unitary_tendsto_apply
  · intro w
    exact S.displacement_tendsto (modeVector_valid P) (modeVector_valid P z)
      (modeVector_continuous P).continuousAt w
  · have hneg : Continuous (fun w => ampLp (-P.vector w)) := by
      simp_rw [ampLp_neg (modeVector_valid P _)]
      exact (modeVector_continuous P).neg
    exact (Q.continuous.tendsto _).comp
      (S.displacement_tendsto (fun w => amplitude_neg (modeVector_valid P w))
        (amplitude_neg (modeVector_valid P z)) hneg.continuousAt v)

end QG.Scalar.Fields

import QG.Witness.Split
import QG.Witness.Idle
import QG.Scalar.BlackHoles.Records.Memory.ChoiEntries
import QG.Scalar.BlackHoles.Records.Memory.Algebra

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

private def coordinateSplit {H K : Hilbert} {α ι : Type} [Countable α] [Countable ι]
    (a : HilbertBasis α ℂ H.E) (b : HilbertBasis ι ℂ K.E) : Split H K (joint H ι) := by
  let U : Unitary (joint H ι) (joint K α) := (flipExists a b).choose
  have hU (x : H.E) (y : K.E) : U (tensorVector b x y) = tensorVector a y x :=
    (flipExists a b).choose_spec x y
  let I : Unitary (joint H ι) (joint H ι) := LinearIsometryEquiv.refl ℂ _
  refine ⟨tensorVector b, fun x y z w => tensorInner b x z y w, ?_,
    firstChannel I, firstChannel U, ?_, ?_⟩
  · have h := (totalSpan _).mp (tensorTotal H b)
    apply h.mono
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  · intro T x y
    rw [firstChannelApply]
    exact lp.ext (funext fun i => map_smul T ⟪b i, y⟫_ℂ x)
  · intro T x y
    rw [firstChannelApply, hU]
    have he : amplify α T (tensorVector a y x) = tensorVector a (T y) x :=
      lp.ext (funext fun i => map_smul T ⟪a i, x⟫_ℂ y)
    rw [he, ← hU, U.symm_apply_apply]

/-- The system and reference split on the existing idle-coordinate carrier. -/
def idleSplit (α ι : Type) [Fintype α] [Fintype ι] :
    Split (Register α) (Register ι) (joint (Register α) ι) :=
  coordinateSplit (H := Register α) (K := Register ι)
    (EuclideanSpace.basisFun α ℂ).toHilbertBasis (EuclideanSpace.basisFun ι ℂ).toHilbertBasis

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

@[simp] theorem idleSplit_pair_ket (x : (Register α).E) (i : ι) :
    (idleSplit α ι).pair x (ket i) = idleAxis (Register α) i x := by
  apply lp.ext
  funext j
  change ⟪(EuclideanSpace.basisFun ι ℂ).toHilbertBasis j, ket i⟫_ℂ • x = (lp.single (E := fun _ : ι => (Register α).E) 2 i x) j
  rw [OrthonormalBasis.coe_toHilbertBasis]
  change ⟪ket j, ket i⟫_ℂ • x = (lp.single (E := fun _ : ι => (Register α).E) 2 i x) j
  rw [ket_inner, lp.single_apply]
  by_cases h : j = i <;> simp [h]

theorem idleSplit_left_pull (T : Op (Register α)) :
    (idleSplit α ι).left.pull T = amplify ι T := by
  apply ContinuousLinearMap.ext
  intro x
  exact firstChannelApply (LinearIsometryEquiv.refl ℂ (joint (Register α) ι).E) T x

theorem idleSplit_right_mu (i j : ι) :
    (idleSplit α ι).right.pull (mu i j) = unitBlock i j (1 : Op (Register α)) := by
  have h (k : ι) :
      pairWith (idleSplit α ι) (ket k) = idleAxis (Register α) k :=
    ContinuousLinearMap.ext fun x => idleSplit_pair_ket x k
  rw [mu, right_outer, h, h]
  apply ContinuousLinearMap.ext
  intro x
  change idleAxis (Register α) i ((idleAxis (Register α) j).adjoint x) =
    idleAxis (Register α) i ((1 : Op (Register α)) ((idleAxis (Register α) j).adjoint x))
  rw [one_apply_eq_self]

omit [Fintype ι] in
private theorem amplify_mul_unitBlock (T : Op (Register α)) (i j : ι) :
    amplify ι T * unitBlock i j (1 : Op (Register α)) = unitBlock i j T := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, unitBlock, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  rw [idleAxisAdjoint (H := Register α) j x]
  apply lp.ext
  funext k
  change T ((lp.single (E := fun _ : ι => (Register α).E) 2 i (x j)) k) =
    (lp.single (E := fun _ : ι => (Register α).E) 2 i (T (x j))) k
  by_cases h : k = i <;> simp [lp.single_apply, h]

theorem idleSplit_product (T : Op (Register α)) (Y : Op (Register ι)) :
    (idleSplit α ι).left.pull T * (idleSplit α ι).right.pull Y =
      ∑ i, ∑ j, ⟪ket i, Y (ket j)⟫_ℂ • unitBlock i j T := by
  conv_lhs => rw [expand_mu Y]
  rw [idleSplit_left_pull]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, idleSplit_right_mu]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [amplify_mul_unitBlock T i j]

private theorem identity_register_isChannel (ι : Type) [Fintype ι] :
    IsChannel (id : Pull (Register ι) (Register ι)) := by
  let I : Iso (Register ι) (Register ι) := LinearIsometry.id
  refine ⟨inclusionChannel I, fun T => ?_⟩
  change T = (sandwich I.toContinuousLinearMap + sandwich (0 : Between (Register ι) (Register ι))) T
  rw [add_apply, sandwichZero, add_zero]
  apply ContinuousLinearMap.ext
  intro x
  change T x = I.toContinuousLinearMap.adjoint (I (T x))
  rw [adjointIso]

/-- Idle extension acts as the given channel on the system and as the identity on the reference. -/
theorem productAction_idle (A : Channel (Register α) (Register β)) :
    ProductAction (idleSplit α ι) (idleSplit β ι) A.pull id (extendChannel ι A).pull := by
  refine ⟨⟨A, fun _ => rfl⟩, identity_register_isChannel ι,
    ⟨extendChannel ι A, fun _ => rfl⟩, fun T Y => ?_⟩
  rw [idleSplit_product, idleSplit_product]
  simp only [map_sum, map_smul, id_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (extendChannel ι A).pull (unitBlock i j T) = unitBlock i j (A.pull T)
    from extendedBlock A.toOperation i j T]

theorem applies_idle_right (A : Channel (Register α) (Register β))
    {ρ : Density (Idle (Register α) ι)} {σ : Density (Idle (Register β) ι)}
    (h : Applies A ρ σ) (Y : Op (Register ι)) :
    σ.read ((idleSplit β ι).right.pull Y) = ρ.read ((idleSplit α ι).right.pull Y) := by
  have hp := (productAction_idle (ι := ι) A).2.2.2 (1 : Op (Register β)) Y
  simp only [(idleSplit β ι).left.total, (idleSplit α ι).left.total, A.total, one_mul, id_eq] at hp
  rw [(appliesIffRead A ρ σ).mp h, hp]

theorem bell_idleSplit (ι : Type) [Fintype ι] :
    bell (idleSplit ι ι) = bellVector ι := by
  apply lp.ext
  funext i
  rw [← idleAxisAdjoint (H := Register ι) i (bell (idleSplit ι ι)), bell,
    ← Complex.coe_smul, map_smul, map_sum]
  simp only [idleSplit_pair_ket]
  have h (j : ι) : (idleAxis (Register ι) i).adjoint (idleAxis (Register ι) j (ket j)) =
      if i = j then ket j else 0 := by
    rw [idleAxisAdjoint (H := Register ι)]
    change (lp.single (E := fun _ : ι => (Register ι).E) 2 j (ket j)) i = _
    rw [lp.single_apply, Pi.single_apply]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Complex.coe_smul, bellVector_apply]

theorem bellState_idle (ι : Type) [Fintype ι] [Nonempty ι] :
    BellState (idleSplit ι ι) (bellDensity ι) := by
  intro T
  rw [bell_idleSplit]
  unfold bellDensity Density.read Density.pure ev
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Every right marginal of the normalized Bell state is maximally mixed. -/
theorem bellDensity_right_maximallyMixed [Nonempty ι] {τ : State (Register ι)}
    (h : Reduced (idleSplit ι ι).right.pull (bellDensity ι) τ) : maximallyMixed τ := by
  intro i j
  rw [h, (bellState_idle ι) _, bell_idleSplit, ev, idleSplit_right_mu, unitBlockEntry,
    one_apply_eq_self, bellVector_apply, bellVector_apply]
  have hd : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt hd,
    Complex.ofReal_inv, Complex.ofReal_natCast, ket_inner, mul_ite, mul_one, mul_zero]

theorem bellDensity_right_marginal (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ τ : State (Register ι),
      Reduced (idleSplit ι ι).right.pull (bellDensity ι) τ ∧ maximallyMixed τ := by
  obtain ⟨τ, hτ⟩ := channelState (idleSplit ι ι).right (bellDensity ι)
  have h : Reduced (idleSplit ι ι).right.pull (bellDensity ι) τ := fun T => (hτ T).symm
  exact ⟨τ, h, bellDensity_right_maximallyMixed h⟩

end QG.Scalar.Records

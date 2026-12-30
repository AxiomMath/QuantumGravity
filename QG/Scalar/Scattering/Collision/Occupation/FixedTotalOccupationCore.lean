import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationForm
import QG.Scalar.Scattering.Collision.Occupation.CollisionBoundedPerturbation

/-! The exact fixed-total partial operator and its finite-occupation core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {P : Four} {hP : P ∈ futureCone}

local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

def fixedTotalOccupationCoreElement (M : BlockLaw) (u v : Core) : ℂ :=
  fixedTotalLiftElement M P (max u.property.choose v.property.choose)
    (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)

theorem fixedTotalOccupationCoreElement_eq (M : BlockLaw) (u v : Core) {N : ℕ}
    (hu : ∀ m > N, u.val m = 0) (hv : ∀ m > N, v.val m = 0) :
    fixedTotalOccupationCoreElement M u v =
      fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) := by
  let K := max u.property.choose v.property.choose
  have hu' (m : ℕ) (hm : K < m) : u.val m = 0 :=
    u.property.choose_spec m ((le_max_left _ _).trans_lt hm)
  have hv' (m : ℕ) (hm : K < m) : v.val m = 0 :=
    v.property.choose_spec m ((le_max_right _ _).trans_lt hm)
  change fixedTotalLiftElement M P K _ _ = _
  rcases le_total K N with h | h
  · exact fixedTotalLiftElement_finiteOccupations_stable M u.val v.val h hu' hv'
  · exact (fixedTotalLiftElement_finiteOccupations_stable M u.val v.val h hu hv).symm

private theorem fixedTotalOccupationCoreElement_adjoint (M : BlockLaw) (hs : SymmetricBlocks M)
    (u v : Core) : fixedTotalOccupationCoreElement M v u = conj (fixedTotalOccupationCoreElement M u v) := by
  unfold fixedTotalOccupationCoreElement
  rw [max_comm v.property.choose u.property.choose]
  exact fixedTotalLiftElement_adjoint M hs P _ _ _

private theorem fixedTotalOccupationCoreElement_add (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N) (u v w : Core) :
    fixedTotalOccupationCoreElement M (u + v) w =
      fixedTotalOccupationCoreElement M u w + fixedTotalOccupationCoreElement M v w := by
  let N := max (max u.property.choose v.property.choose) w.property.choose
  have hu (n : ℕ) (hn : N < n) : u.val n = 0 :=
    u.property.choose_spec n (by dsimp [N] at hn; omega)
  have hv (n : ℕ) (hn : N < n) : v.val n = 0 :=
    v.property.choose_spec n (by dsimp [N] at hn; omega)
  have hw (n : ℕ) (hn : N < n) : w.val n = 0 :=
    w.property.choose_spec n (by dsimp [N] at hn; omega)
  have huv (n : ℕ) (hn : N < n) : (u + v : Core).val n = 0 := by
    change u.val n + v.val n = 0
    rw [hu n hn, hv n hn, zero_add]
  rw [fixedTotalOccupationCoreElement_eq M _ _ huv hw, fixedTotalOccupationCoreElement_eq M _ _ hu hw,
    fixedTotalOccupationCoreElement_eq M _ _ hv hw]
  simpa only [Submodule.coe_add, LinearMap.add_apply, fixedTotalOccupationForm_apply] using
    (DFunLike.congr_fun ((fixedTotalOccupationForm M hs N (hI N)).map_add u.val v.val) w.val)

private theorem fixedTotalOccupationCoreElement_smul (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N) (z : ℂ) (u v : Core) :
    fixedTotalOccupationCoreElement M (z • u) v = z * fixedTotalOccupationCoreElement M u v := by
  let N := max u.property.choose v.property.choose
  have hu (n : ℕ) (hn : N < n) : u.val n = 0 :=
    u.property.choose_spec n ((le_max_left _ _).trans_lt hn)
  have hv (n : ℕ) (hn : N < n) : v.val n = 0 :=
    v.property.choose_spec n ((le_max_right _ _).trans_lt hn)
  have hzu (n : ℕ) (hn : N < n) : (z • u : Core).val n = 0 := by
    change z • u.val n = 0
    rw [hu n hn, smul_zero]
  rw [fixedTotalOccupationCoreElement_eq M _ _ hzu hv, fixedTotalOccupationCoreElement_eq M _ _ hu hv]
  simpa only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, fixedTotalOccupationForm_apply] using
    (DFunLike.congr_fun ((fixedTotalOccupationForm M hs N (hI N)).map_smul z u.val) v.val)

def fixedTotalOccupationCoreForm (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N) :
    Core →ₗ[ℂ] Core →ₛₗ[starRingEnd ℂ] ℂ where
  toFun u := {
    toFun := fixedTotalOccupationCoreElement M u
    map_add' v w := by
      rw [fixedTotalOccupationCoreElement_adjoint M hs (v+w) u,
        fixedTotalOccupationCoreElement_add M hs hI, map_add,
        fixedTotalOccupationCoreElement_adjoint M hs v u, fixedTotalOccupationCoreElement_adjoint M hs w u]
    map_smul' z v := by
      rw [fixedTotalOccupationCoreElement_adjoint M hs (z • v) u,
        fixedTotalOccupationCoreElement_smul M hs hI, map_mul, fixedTotalOccupationCoreElement_adjoint M hs v u]
      rfl }
  map_add' u v := LinearMap.ext fun w => fixedTotalOccupationCoreElement_add M hs hI u v w
  map_smul' z u := LinearMap.ext fun v => fixedTotalOccupationCoreElement_smul M hs hI z u v

private theorem dense_fixedTotalCoreRange :
    DenseRange ((fixedTotalFiniteOccupations P hP).subtype : Core → Fibre) :=
  (dense_fixedTotalFiniteOccupations P hP).denseRange_val

/-- Riesz realization of the stable Wick pairing, given a bound in the
test vector uniform over the entire finite-occupation core. -/
def fixedTotalOccupationCoreOperator (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖) :
    PartialOp (fixedTotalOccupationSumHilbert P hP) :=
  rieszCoreOperator dense_fixedTotalCoreRange (fixedTotalOccupationCoreForm M hs hI) hB

theorem fixedTotalOccupationCoreOperator_inner (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖)
    (u v : Core) :
    ⟪(v : Fibre), fixedTotalOccupationCoreOperator M hs hI hB u⟫_ℂ =
      fixedTotalOccupationCoreElement M u v :=
  rieszCoreOperator_inner dense_fixedTotalCoreRange _ _ u v

theorem fixedTotalOccupationCoreOperator_symmetric (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖) :
    (fixedTotalOccupationCoreOperator M hs hI hB).IsFormalAdjoint (fixedTotalOccupationCoreOperator M hs hI hB) :=
  rieszCoreOperator_symmetric dense_fixedTotalCoreRange _ _ (fixedTotalOccupationCoreElement_adjoint M hs)

theorem fixedTotalOccupationCoreOperator_graphCore (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖)
    (hsa : IsSelfAdjoint (fixedTotalOccupationCoreOperator M hs hI hB).closure) :
    IsGraphCore (fixedTotalOccupationCoreOperator M hs hI hB).closure Core := by
  let T := fixedTotalOccupationCoreOperator M hs hI hB
  have hc : T.IsClosable := hsa.isClosed.isClosable.leIsClosable T.le_closure
  have he : {z : Fibre × Fibre | z.1 ∈ Core ∧ Graph T.closure z.1 z.2} = (T.graph : Set _) := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu, hv⟩
      let u' : T.domain := ⟨u, hu⟩
      have hg := graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure (T.mem_graph u'))
      have he := (graphValue hg hg.choose).symm.trans (graphValue hv hg.choose)
      exact graphMem.mp ⟨u'.property, he⟩
    · intro h
      exact ⟨(graphMem.mpr h).choose, graphMem.mpr (LinearPMap.le_graph_of_le T.le_closure h)⟩
  intro u v
  change Graph T.closure u v ↔ (u,v) ∈ closure {z : Fibre × Fibre | z.1 ∈ Core ∧ Graph T.closure z.1 z.2}
  rw [he, graphMem, ← hc.graph_closure_eq_closure_graph]
  rfl

open private fixedTotalLifted_eq_zero_of_incoming fixedTotalLifted_eq_zero_of_outgoing
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing

private theorem occupationSumWave_ae_zero (u : Fibre) (m : ℕ) (hu : u m = 0) :
    fixedTotalOccupationSumWave u m =ᵐ[occupationFibreMeasure m P] 0 := by
  let f : fixedTotalOccupation m P hP := u m
  have hf : f = 0 := hu
  refine (fixedTotalOccupationWave_ae f).trans ?_
  rw [hf]
  exact (Lp.coeFn_zero (FixedTotalSpin m) 2 (occupationFibreMeasure m P)).mono fun q hq =>
    congrArg WithLp.ofLp hq

private theorem coreElement_single_zero (M : BlockLaw)
    (hstep : ∀ a b, a+1 < b → M (2+a) (2+b) = 0)
    {N j : ℕ} (hj : N+1 < j) (u v : Core)
    (hu : ∀ m > N, u.val m = 0) (hv : ∀ m ≠ j, v.val m = 0) :
    fixedTotalOccupationCoreElement M u v = 0 := by
  have hu' (m : ℕ) (hm : j < m) : u.val m = 0 := hu m (by omega)
  have hv' (m : ℕ) (hm : j < m) : v.val m = 0 := hv m hm.ne'
  rw [fixedTotalOccupationCoreElement_eq M u v hu' hv']
  unfold fixedTotalLiftElement
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : N < a+n
  · exact fixedTotalLifted_eq_zero_of_incoming M a b n P _ _
      (occupationSumWave_ae_zero u.val _ (hu _ ha))
  by_cases hb : b+n = j
  · simp only [fixedTotalLifted, fixedTotalEntry, hstep a b (by omega),
      Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, integral_zero]
  · exact fixedTotalLifted_eq_zero_of_outgoing M a b n P _ _
      (occupationSumWave_ae_zero v.val _ (hv _ hb))

theorem fixedTotalOccupationCoreOperator_upper_step (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖)
    (hstep : ∀ a b, a+1 < b → M (2+a) (2+b) = 0)
    {N : ℕ} (u : Core) (hu : ∀ m > N, u.val m = 0) (j : ℕ) (hj : N+1 < j) :
    (fixedTotalOccupationCoreOperator M hs hI hB u : Fibre) j = 0 := by
  let y : Fibre := fixedTotalOccupationCoreOperator M hs hI hB u
  let v : Core := ⟨lp.single 2 j (y j), ⟨j, fun m hm => lp.single_apply_ne _ _ _ hm.ne'⟩⟩
  have hv (m : ℕ) (hm : m ≠ j) : v.val m = 0 := lp.single_apply_ne _ _ _ hm
  have he : ⟪(v : Fibre), y⟫_ℂ = 0 :=
    (fixedTotalOccupationCoreOperator_inner M hs hI hB u v).trans
      (coreElement_single_zero M hstep hj u v hu hv)
  change ⟪lp.single 2 j (y j), y⟫_ℂ = 0 at he
  rw [lp.inner_single_left] at he
  exact inner_self_eq_zero.mp he

/-- A column bound linear in the incoming cutoff, together with a
one-step support bound, makes the exact Wick partial operator essentially
self-adjoint on finite occupations. -/
theorem fixedTotalOccupationCoreOperator_selfAdjoint_of_upper_step (M : BlockLaw) (hs : SymmetricBlocks M)
    (hI : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hB : ∀ u : Core, ∃ C : ℝ, ∀ v : Core, ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ‖v‖)
    (hstep : ∀ a b, a+1 < b → M (2+a) (2+b) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hcolumn : ∀ N (u v : Core), (∀ m > N, u.val m = 0) →
      ‖fixedTotalOccupationCoreElement M u v‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ * ‖v‖) :
    IsSelfAdjoint (fixedTotalOccupationCoreOperator M hs hI hB).closure := by
  let T := fixedTotalOccupationCoreOperator M hs hI hB
  let grade (N : ℕ) (u : Core) := ∀ m > N, u.val m = 0
  have hstep' {N : ℕ} (u : Core) (hu : grade N u) :
      ∀ j > N+1, (T u : Fibre) j = 0 :=
    fixedTotalOccupationCoreOperator_upper_step M hs hI hB hstep u hu
  let G : Core →ₗ[ℂ] Core := LinearMap.codRestrict (fixedTotalFiniteOccupations P hP) T.toFun fun u =>
    ⟨u.property.choose+1, hstep' u u.property.choose_spec⟩
  have hTG : LinearPMap.mk (fixedTotalFiniteOccupations P hP)
      ((fixedTotalFiniteOccupations P hP).subtype.comp G) = T := rfl
  rw [← show T = fixedTotalOccupationCoreOperator M hs hI hB from rfl, ← hTG]
  have hpos : 0 < C + 1 := by positivity
  refine isSelfAdjoint_closure_of_analytic_core G (dense_fixedTotalFiniteOccupations P hP)
    (fixedTotalOccupationCoreOperator_symmetric M hs hI hB) (one_div_pos.mpr hpos) ?_
  intro u z hz
  have hz' := (lt_div_iff₀ hpos).mp hz
  have hmul : ‖z‖ * C ≤ ‖z‖ * (C + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)
  refine summable_count_filtered_core G grade hC ?_ u.property.choose_spec z (hmul.trans_lt hz')
  intro N w hw
  refine ⟨hstep' w hw, ?_⟩
  change ‖T w‖ ≤ C * ((N : ℝ) + 1) * ‖w‖
  exact rieszCoreOperator_norm_le dense_fixedTotalCoreRange _ _ w _ (by positivity)
    (fun v => hcolumn N w v hw)

end QG.Scalar.Scattering

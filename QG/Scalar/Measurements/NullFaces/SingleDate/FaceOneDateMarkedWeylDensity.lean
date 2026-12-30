import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedGaussianWeyl
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedStrongAlgebra
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedRapid
import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

/-! The unit ball of joint finite Weyl tests on a cyclic finite oscillator. -/

noncomputable section
open Filter Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Laboratory.MarkedDensity
open QG.ScalarModel QG.Recognition QG.Witness QG.Approximation QG.Scalar.Fields
open QG.Scalar.Laboratory.MarkedRapid
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection vacuumProjection_eq)
open InnerProductSpace
open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private star_unitaryOp_weyl gaussianMeasure from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedGaussianWeyl

variable {O R K : Hilbert} {n : ℕ}

private def jointWeyl (Y : Split O R K) (A : PlaneAction O n)
    (a : PhaseSpace n × Op R) : Op K :=
  Y.left.pull (unitaryOp (A.W a.1)) * Y.right.pull a.2

private def jointWeylSpan (Y : Split O R K) (A : PlaneAction O n) : Submodule ℂ (Op K) :=
  Submodule.span ℂ (range (jointWeyl Y A))

private theorem jointWeyl_zero (Y : Split O R K) (A : PlaneAction O n) (B : Op R) :
    jointWeyl Y A (0,B) = Y.right.pull B := by
  have h : unitaryOp (A.W 0) = 1 := by
    ext x
    exact A.zero x
  simp only [jointWeyl, h, Y.left.total, one_mul]

private theorem jointWeyl_one (Y : Split O R K) (A : PlaneAction O n) (a : PhaseSpace n) :
    jointWeyl Y A (a,1) = Y.left.pull (unitaryOp (A.W a)) := by
  simp only [jointWeyl, Y.right.total, mul_one]

private theorem jointWeyl_mul (Y : Split O R K) (A : PlaneAction O n)
    (a b : PhaseSpace n × Op R) :
    jointWeyl Y A a * jointWeyl Y A b =
      phase 1 ⟪quarter a.1,b.1⟫_ℝ • jointWeyl Y A (a.1 + b.1,a.2 * b.2) := by
  apply onTotal (pairTotal Y)
  rintro ⟨x,y⟩
  simp only [jointWeyl, mul_apply_eq_comp, smul_apply, Y.first, Y.second]
  change Y.pair (A.W a.1 (A.W b.1 x)) (a.2 (b.2 y)) = _
  rw [A.mul]
  exact (pairWith Y _).map_smul _ _

private theorem jointWeyl_star (Y : Split O R K) (A : PlaneAction O n)
    (a : PhaseSpace n × Op R) :
    star (jointWeyl Y A a) = jointWeyl Y A (-a.1,star a.2) := by
  unfold jointWeyl
  rw [star_mul]
  have hl : star (Y.left.pull (unitaryOp (A.W a.1))) =
      Y.left.pull (unitaryOp (A.W (-a.1))) := by
    rw [← star_unitaryOp_weyl]
    exact (pullAdjoint Y.left.toOperation _).symm
  have hr : star (Y.right.pull a.2) = Y.right.pull (star a.2) :=
    (pullAdjoint Y.right.toOperation _).symm
  rw [hl, hr]
  apply onTotal (pairTotal Y)
  rintro ⟨x,y⟩
  simp only [mul_apply_eq_comp, Y.first, Y.second]

private def jointWeylAlgebra (Y : Split O R K) (A : PlaneAction O n) :
    StarSubalgebra ℂ (Op K) where
  carrier := jointWeylSpan Y A
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one, ← Y.right.total, ← jointWeyl_zero Y A]
    exact (jointWeylSpan Y A).smul_mem a (Submodule.subset_span (mem_range_self _))
  add_mem' := (jointWeylSpan Y A).add_mem
  mul_mem' := by
    intro B D hB hD
    refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ jointWeylSpan Y A)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hB hD
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      rw [jointWeyl_mul]
      exact (jointWeylSpan Y A).smul_mem _ (Submodule.subset_span (mem_range_self _))
    · intros
      rw [zero_mul]
      exact (jointWeylSpan Y A).zero_mem
    · intros
      rw [mul_zero]
      exact (jointWeylSpan Y A).zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact (jointWeylSpan Y A).add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact (jointWeylSpan Y A).add_mem hy hz
    · intro c x y _ _ h
      rw [smul_mul_assoc]
      exact (jointWeylSpan Y A).smul_mem c h
    · intro c x y _ _ h
      rw [mul_smul_comm]
      exact (jointWeylSpan Y A).smul_mem c h
  star_mem' := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T ht =>
      obtain ⟨a,rfl⟩ := ht
      rw [jointWeyl_star]
      exact Submodule.subset_span (mem_range_self _)
    | zero => rw [star_zero]; exact (jointWeylSpan Y A).zero_mem
    | add x y _ _ hx hy => rw [star_add]; exact (jointWeylSpan Y A).add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact (jointWeylSpan Y A).smul_mem _ hx

private theorem jointWeyl_mem (Y : Split O R K) (A : PlaneAction O n) (a : PhaseSpace n × Op R) :
    jointWeyl Y A a ∈ jointWeylAlgebra Y A :=
  Submodule.subset_span (mem_range_self a)

private theorem finiteWeylTest_of_mem {I : Type} (Y : Split O R K) (A : PlaneAction O n)
    (W : I → Op O) (hW : ∀ a, ∃ f, W f = unitaryOp (A.W a))
    {T : Op K} (hT : T ∈ jointWeylAlgebra Y A) : FiniteWeylTest Y W T := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show T ∈ jointWeylSpan Y A from hT)
  choose f hf using hW
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨_, fun i => f (e i).1.1, fun i => c (e i).1 • (e i).1.2, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  simp only [hf, jointWeyl, map_smul, mul_smul_comm]

private def splitLeftHom (Y : Split O R K) : Op O →⋆ₐ[ℂ] Op K where
  toFun := Y.left.pull
  map_one' := Y.left.total
  map_mul' P Q := by
    apply onTotal (pairTotal Y)
    rintro ⟨x,y⟩
    simp only [Y.first, mul_apply_eq_comp]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by simp only [Algebra.algebraMap_eq_smul_one, map_smul, Y.left.total]
  map_star' P := pullAdjoint Y.left.toOperation P

private theorem splitLeft_strong (Y : Split O R K) {ι : Type} {l : Filter ι} {A : ι → Op O}
    {T : Op O} {M : ℝ} (hA : ∀ i, ‖A i‖ ≤ M)
    (ht : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T x))) (v : K.E) :
    Tendsto (fun i => Y.left.pull (A i) v) l (𝓝 (Y.left.pull T v)) := by
  apply markedStrongOnTotal (pairTotal Y) (M := max 0 M) (le_max_left _ _)
    (fun i => (pullNorm Y.left.toOperation _).trans ((hA i).trans (le_max_right _ _))) _ v
  rintro ⟨x,y⟩
  simp only [Y.first]
  exact ((pairWith Y y).continuous.tendsto _).comp (ht x)

private theorem rankOne_pair (Y : Split O R K) (u v : O.E) (a b : R.E) :
    rankOne ℂ (Y.pair u a) (Y.pair v b) =
      Y.left.pull (rankOne ℂ u v) * Y.right.pull (rankOne ℂ a b) := by
  apply onTotal (pairTotal Y)
  rintro ⟨x,y⟩
  rw [mul_apply_eq_comp, Y.second, Y.first]
  apply eqByTotal (pairTotal Y)
  rintro ⟨z,t⟩
  simp only [rankOne_apply, inner_smul_right, Y.inner]
  ring

private theorem coherent_rankOne (A : PlaneAction O n) (g : O.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) (s t : PhaseSpace n) :
    unitaryOp (A.W s) * vacuumProjection A * unitaryOp (A.W (-t)) =
      rankOne ℂ (A.W s g) (A.W t g) := by
  rw [vacuumProjection_rankOne A g hg ht]
  ext v
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul]
  rw [A.undo]
  rfl

private theorem markedVacuum_mem (A : PlaneAction O n) (S : StarSubalgebra ℂ (Op O))
    (hW : ∀ a, unitaryOp (A.W a) ∈ S) : BoundedStrongStar S (vacuumProjection A) := by
  refine boundedStrongStar_of_finite_approx S (vacuumProjection A)
    (M := (gaussianMeasure n).real univ / (gVolume 1 n).re) (fun z ε hε => ?_)
  obtain ⟨U, hU, hu, hb, hc⟩ := vacuumProjection_finite_approx A S hW
    (fun i : z => (i : O.E)) hε
  have hP : star (vacuumProjection A) = vacuumProjection A := by
    let : CompleteSpace A.ground := A.ground_closed.completeSpace_coe
    rw [vacuumProjection_eq]
    exact (isSelfAdjoint_starProjection A.ground).star_eq
  exact ⟨U, hU, hb, fun v hv => ⟨hc ⟨v,hv⟩, by simpa only [hu.star_eq,hP] using hc ⟨v,hv⟩⟩⟩

private theorem coherent_rankOne_mem (A : PlaneAction O n) (g : O.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) (S : StarSubalgebra ℂ (Op O))
    (hW : ∀ a, unitaryOp (A.W a) ∈ S) (s t : PhaseSpace n) :
    BoundedStrongStar S (rankOne ℂ (A.W s g) (A.W t g)) := by
  change _ ∈ boundedStrongStarAlgebra S
  rw [← coherent_rankOne A g hg ht s t]
  exact (boundedStrongStarAlgebra S).mul_mem
    ((boundedStrongStarAlgebra S).mul_mem (boundedStrongStar_const (hW s))
      (markedVacuum_mem A S hW))
    (boundedStrongStar_const (hW (-t)))

private theorem markedJointRankOne_mem (Y : Split O R K) (A : PlaneAction O n) (g : O.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) (a b : PhaseSpace n × R.E) :
    BoundedStrongStar (jointWeylAlgebra Y A)
      (rankOne ℂ (Y.pair (A.W a.1 g) a.2) (Y.pair (A.W b.1 g) b.2)) := by
  let S := jointWeylAlgebra Y A
  let F := splitLeftHom Y
  let S₀ := S.comap F
  have hleft (z : PhaseSpace n) : unitaryOp (A.W z) ∈ S₀ := by
    change Y.left.pull (unitaryOp (A.W z)) ∈ S
    rw [← jointWeyl_one Y A]
    exact jointWeyl_mem Y A _
  have hfield := coherent_rankOne_mem A g hg ht S₀ hleft a.1 b.1
  have hlift : BoundedStrongStar S (F (rankOne ℂ (A.W a.1 g) (A.W b.1 g))) :=
    boundedStrongStar_map (S := S₀) (S' := S) F (fun _ h => h)
      (pullNorm Y.left.toOperation) (map_star F) (fun hN hA => splitLeft_strong Y hN hA) hfield
  change _ ∈ boundedStrongStarAlgebra S
  rw [rankOne_pair]
  apply (boundedStrongStarAlgebra S).mul_mem hlift
  apply boundedStrongStar_const
  rw [← jointWeyl_zero Y A]
  exact jointWeyl_mem Y A _

/-- On the exact cyclic finite Weyl plane every joint contraction is a
strong limit of norm-one-bounded finite Weyl tests, including arbitrary
operators on the original idle. The label hypothesis uses the original
Weyl operators in their normalized units. -/
theorem markedWeyl_boundedStrongDensity {I : Type} (Y : Split O R K) (A : PlaneAction O n)
    (g : O.E) (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) (W : I → Op O)
    (hW : ∀ a, ∃ f, W f = unitaryOp (A.W a)) :
    ∀ T : Op K, ‖T‖ ≤ 1 →
      ∃ (J : Type) (l : Filter J) (_ : l.NeBot) (B : J → Op K),
        (∀ j, FiniteWeylTest Y W (B j)) ∧ (∀ j, ‖B j‖ ≤ 1) ∧
        ∀ v, Tendsto (fun j => B j v) l (𝓝 (T v)) := by
  intro T hT
  have hR : Total (id : R.E → R.E) := by
    rw [totalSpan, range_id, Submodule.span_univ]
    exact dense_univ
  let u : PhaseSpace n → O.E := fun a => A.W a g
  let v : R.E → R.E := id
  let p : PhaseSpace n × R.E → K.E := fun a => Y.pair (u a.1) (v a.2)
  have htotal : Total p := faceSwap_pairTotal Y (u := u) (v := v) ht hR
  let S := jointWeylAlgebra Y A
  have hpair (a b : PhaseSpace n × R.E) : BoundedStrongStar S (rankOne ℂ (p a) (p b)) :=
    markedJointRankOne_mem Y A g hg ht a b
  have hfinite (r : Finset K.E) (ε : ℝ) (hε : 0 < ε) :
      ∃ U : Op K, (U ∈ S ∧ ‖U‖ ≤ 1) ∧ ∀ v ∈ r, ‖U v - T v‖ < ε := by
    obtain ⟨U,hU,hn,hc⟩ := unitApprox_of_total_rankOne (H := K) (S := S) p htotal hpair
      T hT r hε
    exact ⟨U,⟨hU,hn⟩,hc⟩
  obtain ⟨l,hl,B,hB,hconv⟩ := tendsto_of_finite_approx (H := K) (T := T)
    (Q := fun U => U ∈ S ∧ ‖U‖ ≤ 1) hfinite
  refine ⟨Finset K.E × ℕ, l, hl, B, ?_, ?_, hconv⟩
  · intro j
    exact finiteWeylTest_of_mem Y A W hW (T := B j) (hB j).1
  · exact fun j => (hB j).2

end QG.Scalar.Laboratory.MarkedDensity

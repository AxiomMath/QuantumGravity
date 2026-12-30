import Mathlib.Analysis.Matrix.Hermitian
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection

/-! The survival effect is a positive contraction that depends on
the first source mixer by conjugation. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate ComplexOrder Matrix MatrixOrder

namespace QG.Scalar.Microscopic.StrictHaarTree

open private mass_root sum_children mass_child from QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*} {start : Level}
variable (T : StrictHaarTree Level Edge start) {dimension : Level → ℕ}
variable (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

/-- The complete survivor is bounded by the trace of any positive
input, including unnormalized coherent columns. -/
theorem mass_sum_le_trace {ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ}
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (N : ℕ) (z : MixerTuple dimension) :
    (∑ b : T.Node N, T.mass A ρ N b z) ≤ ρ.trace.re := by
  induction N with
  | zero =>
    simp only [mass_root T A ρ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_of_le_one_left ((Complex.nonneg_iff.mp hρ.trace_nonneg).1)
      (Nat.cast_le_one.mpr (Fintype.card_le_one_iff_subsingleton.mpr T.root_unique))
  | succ i ih =>
    refine le_trans ?_ ih
    rw [← sum_children T i]
    refine Finset.sum_le_sum fun a _ => ?_
    simp_rw [mass_child T A ρ hfit]
    exact (T.row A hfit i a).wordMass_sum_le (T.incoming_pos A ρ hρ i a z) (z (T.level i a))

end QG.Scalar.Microscopic.StrictHaarTree

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private sourceEdgeMatrix prefixCoefficient_amplitude from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private survivalSubstochastic survivalPath from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
open private pureLogical born_of_logical from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLogicalResidenceSelection

variable {s : IdleLaw.Setting} {F : Barrier} {d : Mesh s} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

private abbrev Mixers := MixerTuple (LevelDimension (d := d) (initial := initial))

/-- The strict survival effect has contraction bound one on every
coherent column of the original microscopic entrance. -/
theorem survivalEffect_le_one (N : ℕ) (z : Mixers (d := d) (initial := initial)) :
    (1 - survivalEffect A root (F := F) G E N z).PosSemidef := by
  let M := survivalEffect A root (F := F) G E N z
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub
    (survivalEffect_pos A root (F := F) G E N z).isHermitian) fun v => ?_
  let V := pureLogical v
  let ρ := V * Vᴴ
  have hρ : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  let T := upperTree A root
  let W := sourceEdgeMatrix A (F := F) (initial := initial) G E
  have htrace : ρ.trace.re = (dotProduct (star v) v).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change ((V * Vᴴ) i i).re = (star v i * v i).re
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_apply]
    change (v i * star (v i)).re = (star (v i) * v i).re
    rw [mul_comm]
  have hreal : (dotProduct (star v) ((1 - M) *ᵥ v)).im = 0 :=
    Matrix.IsHermitian.im_star_dotProduct_mulVec_self
      (Matrix.isHermitian_one.sub (survivalEffect_pos A root (F := F) G E N z).isHermitian) v
  rw [Complex.nonneg_iff]
  refine ⟨?_, hreal.symm⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, ← htrace]
  apply le_trans ?_ (T.mass_sum_le_trace W (survivalSubstochastic A root (F := F) G E) hρ N z)
  rw [survivalEffect_quadratic A root (F := F) G E N z]
  apply Finset.sum_le_sum
  intro p _
  rw [prefixCoefficient_amplitude A root G E z]
  let K := survivalPath A root (F := F) G E N p z
  change (∑ i, ‖(K *ᵥ v) i‖ ^ 2) ≤ (Matrix.trace (K * ρ * Kᴴ)).re
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec] using
    (born_of_logical (1 : Matrix (Fin (dimension d (T.level N p).val))
      (Fin (dimension d (T.level N p).val)) ℂ) K v).symm.le

private theorem amplitude_root_update (N : ℕ) (p : (upperTree A root).Node (N + 1))
    (z : Mixers (d := d) (initial := initial)) (u : LevelMixer (dimension d root.val)) :
    survivalPath A root (F := F) G E (N+1) p (Function.update z root u) =
      survivalPath A root (F := F) G E (N+1) p (Function.update z root 1) * u.val := by
  let T := upperTree A root
  have hlevel (n : ℕ) (p : T.Node n) : T.level n p ≤ root := by
    induction n with
    | zero => exact (T.root_level p).le
    | succ n ih => exact (T.descends n p).le.trans (ih (T.parent n p))
  induction N with
  | zero =>
    let l := T.level 0 (T.parent 0 p)
    let t := T.level 1 p
    have step (l t : UpperLevel (d := d) initial) (hl : l = root)
        (h : t < l) (a : UpperEdge A l t) :
        let q : StrictMixerPath (UpperEdge A) root t :=
          .snoc (hl.symm ▸ StrictMixerPath.nil) h a
        q.amplitude (sourceEdgeMatrix A (F := F) G E) (Function.update z root u) =
          q.amplitude (sourceEdgeMatrix A (F := F) G E) (Function.update z root 1) * u.val := by
      subst l
      simp [StrictMixerPath.amplitude]
    exact step l t (T.root_level (T.parent 0 p)) (T.descends 0 p) (T.edge 0 p)
  | succ N ih =>
    rcases p with ⟨p, b⟩
    let m := T.level (N + 1) p
    have hm : m ≠ root := ((T.descends N p).trans_le (hlevel N (T.parent N p))).ne
    simp only [survivalPath, StrictHaarTree.path, StrictMixerPath.amplitude]
    change sourceEdgeMatrix A (F := F) G E m _ _ * (Function.update z root u m).val *
        survivalPath A root (F := F) G E (N+1) p (Function.update z root u) =
      sourceEdgeMatrix A (F := F) G E m _ _ * (Function.update z root 1 m).val *
        survivalPath A root (F := F) G E (N+1) p (Function.update z root 1) * u.val
    rw [ih p, Function.update_of_ne hm, Function.update_of_ne hm]
    simp only [Matrix.mul_assoc]

/-- The first mixer is sampled only after the lower tuple and enters
each nonempty surviving history once, at its input. -/
theorem survivalEffect_update_root (N : ℕ) (z : Mixers (d := d) (initial := initial))
    (u : LevelMixer (dimension d root.val)) :
    survivalEffect A root (F := F) G E (N+1) (Function.update z root u) =
      u.valᴴ * survivalEffect A root (F := F) G E (N+1) (Function.update z root 1) * u.val := by
  unfold survivalEffect
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [amplitude_root_update A root G E, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The Haar tests read a continuous effect on the original compact
tuple of independently drawn level mixers. -/
theorem survivalEffect_continuous (N : ℕ) :
    Continuous (survivalEffect A root (F := F) G E N) := by
  refine continuous_finsetSum _ fun p _ => ?_
  have h := StrictMixerPath.continuous_amplitude (sourceEdgeMatrix A (F := F) G E)
    ((upperTree A root).path N p)
  exact h.matrix_conjTranspose.matrix_mul h

end QG.Scalar.Microscopic.StationaryFirstZeroTrace

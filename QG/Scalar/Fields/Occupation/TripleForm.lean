import QG.Scalar.Fields.Occupation.TripleFibre
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The prescribed triple-cell average as a positive orthogonal projection on shell L². -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace BigOperators

namespace QG.Scalar.Fields
open ScalarModel BH
open Canonical.BH (guardInsertThree_apply guardThird_sum guardAverage_const)
set_option maxHeartbeats 350000

private abbrev TripleFormBase {n : ℕ} (a : Fin 3 ↪ Fin n) := TripleSpectators a × Space3

private theorem guardAverage_same_cell {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n)
    (hs : ∀ i, l (a i) = sc) (hr : Guard.retained c j (k ∘ a))
    (p : TripleFree) (hp : p ∈ Guard.fibre c j Q (k ∘ a)) :
    Guard.average c j Q v a (Guard.insertThree k a (Guard.third (k ∘ a) p)) l =
      Guard.average c j Q v a k l := by
  let k' := Guard.insertThree k a (Guard.third (k ∘ a) p)
  have hk' : k' ∘ a = Guard.third (k ∘ a) p := by
    funext i
    exact guardInsertThree_apply k a _ i
  have hsum : (∑ i, (k' ∘ a) i) = ∑ i, (k ∘ a) i := by
    rw [hk', guardThird_sum]
  have hthird (q : TripleFree) : Guard.third (k' ∘ a) q = Guard.third (k ∘ a) q := by
    unfold Guard.third
    rw [hsum]
  have hcell (i : Fin 3) :
      Guard.cell c j Q ((k' ∘ a) i) = Guard.cell c j Q ((k ∘ a) i) := by
    rw [hk']
    exact hp.2 i
  have hret : Guard.retained c j (k' ∘ a) := hk'.symm ▸ hp.1
  have hD : Guard.fibre c j Q (k' ∘ a) = Guard.fibre c j Q (k ∘ a) := by
    ext q
    simp only [Guard.fibre, Set.mem_ofPred_eq, hthird, hcell]
  have hbase₀ := congrArg (Prod.fst : TripleFormBase a × TripleFree → TripleFormBase a)
    (tripleInjectionChart_replace a k p)
  have hbase : (tripleInjectionChart a k').1 = (tripleInjectionChart a k).1 := hbase₀
  have hinsert (q : TripleFree) :
      Guard.insertThree k' a (Guard.third (k' ∘ a) q) =
        Guard.insertThree k a (Guard.third (k ∘ a) q) := by
    apply (tripleInjectionChart a).injective
    calc
      _ = ((tripleInjectionChart a k').1, q) := tripleInjectionChart_replace a k' q
      _ = ((tripleInjectionChart a k).1, q) := congrArg (fun b : TripleFormBase a => (b, q)) hbase
      _ = _ := (tripleInjectionChart_replace a k q).symm
  change Guard.average c j Q v a k' l = _
  simp only [Guard.average, ite_eq_left (And.intro hs hret), ite_eq_left (And.intro hs hr),
    hD, hinsert]

/-- Repeating the same guarded average preserves it pointwise, including on null cells. -/
theorem guardAverage_average {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (v : Sector n)
    (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    Guard.average c j Q (fun k' l' => Guard.average c j Q v a k' l') a k l =
      Guard.average c j Q v a k l := by
  by_cases h : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
  · by_cases hnull : volume (Guard.fibre c j Q (k ∘ a)) = 0
    · rw [guardAverage_eq_zero_of_null _ _ _ _ _ _ _ hnull,
        guardAverage_eq_zero_of_null _ _ _ _ _ _ _ hnull]
    · refine guardAverage_const c j Q _ a k l _ h.1 h.2 (pos_iff_ne_zero.mpr hnull)
        (guardFibre_volume_lt_top c j Q (k ∘ a)) ?_
      filter_upwards [ae_restrict_mem (measurable_guardFibre c j Q (k ∘ a))] with p hp
      exact guardAverage_same_cell c j Q v a k l h.1 h.2 p hp
  · simp only [Guard.average, ite_eq_right h]

theorem guardFibre_integrable_ae {n : ℕ} (c : Constants) (j : ℕ)
    (a : Fin 3 ↪ Fin n) {f : Shell n → ℂ} (hf : MemLp f 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ Q,
      IntegrableOn (fun q => f (Guard.insertThree k a (Guard.third (k ∘ a) q)))
        (Guard.fibre c j Q (k ∘ a)) volume := by
  let e := tripleInjectionChart a
  let g (z : TripleFormBase a × TripleFree) := f (e.symm z)
  have he := tripleInjectionChart_preserving a
  have hep : MeasurePreserving e.symm
      ((volume : Measure (TripleFormBase a)).prod (volume : Measure TripleFree)) volume := he.symm e
  have hg : MemLp g 2 ((volume : Measure (TripleFormBase a)).prod (volume : Measure TripleFree)) :=
    hf.comp_measurePreserving hep
  have hsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hbase : ∀ᵐ b ∂(volume : Measure (TripleFormBase a)),
      MemLp (fun q => g (b, q)) 2 volume := by
    filter_upwards [hsq.prod_right_ae, hg.aestronglyMeasurable.prodMk_left] with b hi hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have hprod : ∀ᵐ z ∂(volume : Measure (TripleFormBase a × TripleFree)),
      MemLp (fun q => g (z.1, q)) 2 volume :=
    Measure.quasiMeasurePreserving_fst.ae hbase
  have hk := he.quasiMeasurePreserving.ae hprod
  filter_upwards [hk] with k hk Q
  have hreplace (q : TripleFree) :
      e.symm ((tripleInjectionChart a k).1, q) =
        Guard.insertThree k a (Guard.third (k ∘ a) q) := by
    change (tripleInjectionChart a).symm ((tripleInjectionChart a k).1, q) = _
    rw [← tripleInjectionChart_replace a k q, MeasurableEquiv.symm_apply_apply]
  let D := Guard.fibre c j Q (k ∘ a)
  let : IsFiniteMeasure ((volume : Measure TripleFree).restrict D) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using guardFibre_volume_lt_top c j Q (k ∘ a)⟩
  have hD := (hk.mono_measure (Measure.restrict_le_self (s := D))).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simpa only [g, hreplace, D, IntegrableOn] using hD

/-- Addition commutes with the prescribed average on L² representatives. -/
theorem guardAverage_add_ae {n : ℕ} (c : Constants) (j : ℕ) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (v w : Sector n) (hv : MemLp (fun k => v k l) 2 volume) (hw : MemLp (fun k => w k l) 2 volume) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ Q,
      Guard.average c j Q (fun k' l' => v k' l' + w k' l') a k l =
        Guard.average c j Q v a k l + Guard.average c j Q w a k l := by
  filter_upwards [guardFibre_integrable_ae c j a hv, guardFibre_integrable_ae c j a hw]
    with k hk hk' Q
  by_cases h : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
  · simp only [Guard.average, ite_eq_left h]
    rw [integral_add (hk Q) (hk' Q), add_div]
  · simp only [Guard.average, ite_eq_right h, add_zero]

theorem guardAverage_smul {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (v : Sector n) (d : ℂ) (k : Shell n) :
    Guard.average c j Q (fun k' l' => d • v k' l') a k l = d • Guard.average c j Q v a k l := by
  by_cases h : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
  · let D := Guard.fibre c j Q (k ∘ a)
    let f (p : TripleFree) := v (Guard.insertThree k a (Guard.third (k ∘ a) p)) l
    simp only [Guard.average, ite_eq_left h]
    change (∫ p in D, d • f p) / (volume.real D : ℂ) = d • ((∫ p in D, f p) / (volume.real D : ℂ))
    rw [integral_smul d f]
    simp only [smul_eq_mul, mul_div_assoc]
  · simp only [Guard.average, ite_eq_right h, smul_zero]

/-- The Hilbert space of a single spin component of an ordered shell. -/
abbrev GuardShellL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

private def averageL2Value {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) (f : GuardShellL2 n) : GuardShellL2 n :=
  let v : Sector n := fun k _ => f k
  ((guardAverage_memLp_and_eLpNorm_le c j Q v a l (Lp.memLp f)).1).toLp
    (fun k => Guard.average c j Q v a k l)

private theorem averageL2Value_ae {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) (f : GuardShellL2 n) :
    (averageL2Value c j Q a l f : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.average c j Q (fun k' _ => f k') a k l :=
  MemLp.coeFn_toLp
    (guardAverage_memLp_and_eLpNorm_le c j Q (fun k _ => f k) a l (Lp.memLp f)).1

private theorem averageL2Value_norm {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) (f : GuardShellL2 n) : ‖averageL2Value c j Q a l f‖ ≤ ‖f‖ := by
  unfold averageL2Value
  rw [Lp.norm_toLp, Lp.norm_def f]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (guardAverage_memLp_and_eLpNorm_le c j Q (fun k _ => f k) a l (Lp.memLp f)).2

private def averageL2Linear {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) : GuardShellL2 n →ₗ[ℂ] GuardShellL2 n where
  toFun := averageL2Value c j Q a l
  map_add' f g := by
    apply Lp.ext
    have hc := guardAverage_congr_ae c j a l
      (v := fun k _ => (f + g) k) (w := fun k _ => f k + g k) (Lp.coeFn_add f g)
    have ha := guardAverage_add_ae c j a l (fun k _ => f k) (fun k _ => g k) (Lp.memLp f) (Lp.memLp g)
    filter_upwards [averageL2Value_ae c j Q a l (f + g), hc, ha,
      Lp.coeFn_add (averageL2Value c j Q a l f) (averageL2Value c j Q a l g),
      averageL2Value_ae c j Q a l f, averageL2Value_ae c j Q a l g] with k hs hc ha hp hf hg
    rw [hs, hc Q, ha Q, hp]
    exact congrArg₂ (· + ·) hf.symm hg.symm
  map_smul' d f := by
    apply Lp.ext
    have hc := guardAverage_congr_ae c j a l
      (v := fun k _ => (d • f) k) (w := fun k _ => d • f k) (Lp.coeFn_smul d f)
    filter_upwards [averageL2Value_ae c j Q a l (d • f), hc,
      Lp.coeFn_smul d (averageL2Value c j Q a l f), averageL2Value_ae c j Q a l f]
      with k hs hc hp hf
    change (averageL2Value c j Q a l (d • f)) k = (d • averageL2Value c j Q a l f) k
    rw [hs, hc Q, guardAverage_smul c j Q a l (fun k _ => f k) d k, hp]
    exact congrArg (d • ·) hf.symm

/-- The actual bounded operator obtained from the prescribed average of one sector component. -/
def guardAverageOp {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3) (a : Fin 3 ↪ Fin n)
    (l : Spins n) : GuardShellL2 n →L[ℂ] GuardShellL2 n :=
  (averageL2Linear c j Q a l).mkContinuous 1 fun f => by
    change ‖averageL2Value c j Q a l f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact averageL2Value_norm c j Q a l f

theorem guardAverageOp_apply_ae {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (f : GuardShellL2 n) :
    (guardAverageOp c j Q a l f : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.average c j Q (fun k' _ => f k') a k l :=
  averageL2Value_ae c j Q a l f

theorem guardAverageOp_apply_toLp_ae {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : Sector n) (hv : MemLp (fun k => v k l) 2 volume) :
    (guardAverageOp c j Q a l (hv.toLp (fun k => v k l)) : Shell n → ℂ) =ᵐ[volume]
      fun k => Guard.average c j Q v a k l :=
  (guardAverageOp_apply_ae c j Q a l _).trans
    ((guardAverage_congr_ae c j a l
      (v := fun k _ => (hv.toLp (fun x => v x l)) k) (w := v) (MemLp.coeFn_toLp hv)).mono
      fun _ h => h Q)

theorem guardAverageOp_norm_le_one {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : ‖guardAverageOp c j Q a l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by
      change ‖averageL2Value c j Q a l f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact averageL2Value_norm c j Q a l f)

theorem guardAverageOp_idempotent {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : IsIdempotentElem (guardAverageOp c j Q a l) := by
  let T := guardAverageOp c j Q a l
  change T * T = T
  ext1 f
  apply Lp.ext
  have h₁ := guardAverageOp_apply_ae c j Q a l (T f)
  have h₂ := guardAverageOp_apply_ae c j Q a l f
  have h₃ := guardAverage_congr_ae c j a l (v := fun k _ => T f k)
    (w := fun k l' => Guard.average c j Q (fun k' _ => f k') a k l') h₂
  filter_upwards [h₁, h₂, h₃] with k h₁ h₂ h₃
  change (T (T f)) k = (T f) k
  rw [h₁, h₃ Q, h₂]
  exact guardAverage_average c j Q (fun k _ => f k) a k l

private theorem isSelfAdjoint_of_idempotent_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : IsIdempotentElem T) (hn : ‖T‖ ≤ 1) : IsSelfAdjoint T := by
  apply T.isSelfAdjoint_iff_isSymmetric.mpr
  have hL := ContinuousLinearMap.IsIdempotentElem.toLinearMap hT
  apply (LinearMap.IsIdempotentElem.isSymmetric_iff_isOrtho_range_ker hL).mpr
  intro x hx
  let K := LinearMap.ker T.toLinearMap
  have hxT : T x = x := by
    obtain ⟨u, rfl⟩ := hx
    exact DFunLike.congr_fun (show T * T = T from hT) u
  have hmin : ∀ w : K, ‖x‖ ≤ ‖x - (w : E)‖ := by
    intro w
    have hzero : T (w : E) = 0 := w.property
    have h := T.le_opNorm (x - (w : E))
    rw [map_sub, hxT, hzero, sub_zero] at h
    exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hdist : ‖x - (0 : E)‖ = ⨅ w : K, ‖x - (w : E)‖ := by
    rw [sub_zero]
    refine le_antisymm (le_ciInf hmin) ?_
    simpa only [Submodule.coe_zero, sub_zero] using
      (ciInf_le (show BddBelow (Set.range (fun w : K => ‖x - (w : E)‖)) from
        ⟨‖x‖, fun _ ⟨w, hw⟩ => hw ▸ hmin w⟩) (0 : K))
  exact (K.mem_orthogonal' x).mpr (by simpa only [sub_zero] using
    (K.norm_eq_iInf_iff_inner_eq_zero (show (0 : E) ∈ K from K.zero_mem)).mp hdist)

theorem guardAverageOp_selfAdjoint {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : IsSelfAdjoint (guardAverageOp c j Q a l) :=
  isSelfAdjoint_of_idempotent_norm_le_one (guardAverageOp_idempotent c j Q a l)
    (guardAverageOp_norm_le_one c j Q a l)

theorem guardAverageOp_positive {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (a : Fin 3 ↪ Fin n) (l : Spins n) : (guardAverageOp c j Q a l).IsPositive :=
  (ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint
    (guardAverageOp_idempotent c j Q a l)).mpr (guardAverageOp_selfAdjoint c j Q a l)

end QG.Scalar.Fields

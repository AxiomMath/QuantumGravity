import QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

/-! Finite conditional sampling on the native padded six-observation tree. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories restrictRecord restrictRecord_at childEquiv)
open private history_cut nested_restrict before_update cut_update histories_zero histories_six
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

/-- At each actual padded parent the allowed children carry a normalized
law on the installed arm's integer residues. -/
structure PilotCyclicKernel (T : PilotPlan w P N L C) where
  enabled : ∀ i r, T.authorized i r
  weight : Fin 6 → Record → ℕ → ℝ
  nonneg : ∀ i (p : ↥(histories T i.val)), ∀ m < (T.arms i p.val).P, 0 ≤ weight i p.val m
  normalized : ∀ i (p : ↥(histories T i.val)),
    ∑ m : Fin (T.arms i p.val).P, weight i p.val m.val = 1

/-- The product over the observations retained at a given cut. -/
def pilotPrefixWeight (W : PilotCyclicKernel T) (n : ℕ) (r : Record) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val < n),
    W.weight i (prefixRecord r i) (r i)

/-- The terminal product probability on the original public records. -/
def pilotCyclicWeight (W : PilotCyclicKernel T) (r : Record) : ℝ :=
  pilotPrefixWeight W 6 r

theorem pilot_record_at_cut (r : ↥T.records) (n : ℕ) :
    restrictRecord n r.val ∈ histories T n :=
  Finset.mem_image_of_mem _ r.property

theorem pilot_record_prefix_mem (r : Record) (hr : r ∈ T.records) (i : Fin 6) :
    prefixRecord r i ∈ histories T i.val :=
  pilot_record_at_cut ⟨r, hr⟩ i.val

theorem pilot_prefixWeight_nonneg (W : PilotCyclicKernel T) (n : ℕ)
    (r : Record) (hr : r ∈ T.records) : 0 ≤ pilotPrefixWeight W n r := by
  apply Finset.prod_nonneg
  intro i _
  have hm := (T.all r).mp hr i
  have hg : T.permit i r = true ∧ ∀ j < i, T.permit j r = true := W.enabled i r
  rw [ite_eq_left hg, T.adaptive i r] at hm
  exact W.nonneg i ⟨prefixRecord r i, pilot_record_prefix_mem r hr i⟩ (r i) hm

private theorem pilot_prod_filter_succ (i : Fin 6) :
    Finset.univ.filter (fun j : Fin 6 => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin 6 => j.val < i.val)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem pilot_child_weight (W : PilotCyclicKernel T) (i : Fin 6)
    (p : ↥(histories T i.val)) (m : Fin (PilotAdmission.resultCount T i p.val)) :
    pilotPrefixWeight W (i.val + 1) ((childEquiv T i) ⟨p,m⟩).val =
      pilotPrefixWeight W i.val p.val * W.weight i p.val m.val := by
  let q := Function.update p.val i m.val
  change pilotPrefixWeight W (i.val + 1) q = _
  have hq : prefixRecord q i = p.val := cut_update p m.val
  have hm : q i = m.val := Function.update_self i m.val p.val
  unfold pilotPrefixWeight
  rw [pilot_prod_filter_succ, Finset.prod_insert (by simp), hq, hm, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j < i := (Finset.mem_filter.mp hj).2
  rw [show q j = p.val j from Function.update_of_ne hji.ne _ _,
    before_update p.val i j hji.le]

private theorem pilot_child_sum (W : PilotCyclicKernel T) (i : Fin 6)
    (p : ↥(histories T i.val)) (g : ℕ → ℝ) :
    (∑ m : Fin (PilotAdmission.resultCount T i p.val), W.weight i p.val m.val * g m.val) =
      ∑ m : Fin (T.arms i p.val).P, W.weight i p.val m.val * g m.val := by
  have hn : PilotAdmission.resultCount T i p.val = (T.arms i p.val).P := by
    simp only [PilotAdmission.resultCount, ite_eq_left (W.enabled i p.val)]
  rw [← hn]

private theorem pilot_expectation_step (W : PilotCyclicKernel T) (i : Fin 6)
    (f : Record → ℝ) (n : ℕ) (hn : n ≤ i.val) :
    (∑ q : ↥(histories T (i.val + 1)),
      pilotPrefixWeight W (i.val + 1) q.val * f (restrictRecord n q.val)) =
    ∑ p : ↥(histories T i.val), pilotPrefixWeight W i.val p.val * f (restrictRecord n p.val) := by
  rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  have hcut (m : Fin (PilotAdmission.resultCount T i p.val)) :
      restrictRecord n ((childEquiv T i) ⟨p,m⟩).val = restrictRecord n p.val := by
    rw [← nested_restrict hn ((childEquiv T i) ⟨p,m⟩).val]
    exact congrArg _ (cut_update p m.val)
  simp_rw [pilot_child_weight W i p, hcut, mul_assoc, ← Finset.mul_sum]
  rw [pilot_child_sum W i p (fun _ => f (restrictRecord n p.val)), ← Finset.sum_mul,
    W.normalized, one_mul]

/-- Summing out any number of future observations leaves the actual
earlier prefix law. The prefix observable may take arbitrary real values. -/
theorem pilot_prefix_marginal (W : PilotCyclicKernel T) {n k : ℕ} (hnk : n ≤ k)
    (hk : k ≤ 6) (f : Record → ℝ) :
    (∑ q : ↥(histories T k), pilotPrefixWeight W k q.val * f (restrictRecord n q.val)) =
      ∑ p : ↥(histories T n), pilotPrefixWeight W n p.val * f p.val := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact Finset.sum_congr rfl fun q _ => by rw [history_cut q]
  | succ k ih =>
    by_cases hn : n ≤ k
    · exact (pilot_expectation_step W ⟨k, by omega⟩ f n hn).trans (ih hn (by omega))
    · have hn' : n = k + 1 := by omega
      subst n
      exact Finset.sum_congr rfl fun q _ => by rw [history_cut q]

private theorem pilot_sum_histories_six (f : Record → ℝ) :
    (∑ r : ↥(histories T 6), f r.val) = ∑ r ∈ T.records, f r := by
  simp only [histories_six T, Finset.sum_coe_sort]

theorem pilot_cyclic_normalized (W : PilotCyclicKernel T) :
    ∑ r ∈ T.records, pilotCyclicWeight W r = 1 := by
  have h := pilot_prefix_marginal W (n := 0) (k := 6) (by decide) le_rfl (fun _ => 1)
  simp only [mul_one, pilot_sum_histories_six] at h
  have hzero (r : ↥(histories T 0)) : pilotPrefixWeight W 0 r.val = 1 := by
    simp [pilotPrefixWeight]
  simp only [hzero, Finset.sum_const, Finset.card_univ, Fintype.card_coe, histories_zero, Finset.card_singleton,
    one_nsmul] at h
  exact h

/-- The literal one-observation conditioning identity. The observable
can depend arbitrarily on the open prefix and the actual recorded residue. -/
theorem pilot_cyclic_condition (W : PilotCyclicKernel T) (i : Fin 6) (f : Record → ℕ → ℝ) :
    (∑ r ∈ T.records, pilotCyclicWeight W r * f (prefixRecord r i) (r i)) =
      ∑ p : ↥(histories T i.val), pilotPrefixWeight W i.val p.val *
        ∑ m : Fin (T.arms i p.val).P, W.weight i p.val m.val * f p.val m.val := by
  let g : Record → ℝ := fun q => f (prefixRecord q i) (q i)
  have h := pilot_prefix_marginal W (n := i.val+1) (k := 6) (by omega) le_rfl g
  have hg (r : Record) : g (restrictRecord (i.val + 1) r) = g r := by
    dsimp only [g]
    rw [← restrictRecord_at, ← restrictRecord_at, nested_restrict (Nat.le_succ _)]
    simp only [restrictRecord, ite_eq_left (Nat.lt_succ_self _)]
  simp_rw [hg] at h
  rw [pilot_sum_histories_six (fun r => pilotPrefixWeight W 6 r * g r)] at h
  change (∑ r ∈ T.records, pilotPrefixWeight W 6 r * g r) = _
  rw [h]
  rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  have hchild (m : Fin (PilotAdmission.resultCount T i p.val)) :
      g ((childEquiv T i) ⟨p,m⟩).val = f p.val m.val := by
    change f (prefixRecord (Function.update p.val i m.val) i)
      ((Function.update p.val i m.val) i) = _
    rw [show prefixRecord (Function.update p.val i m.val) i = p.val from cut_update p m.val,
      Function.update_self]
  simp_rw [pilot_child_weight W i p, hchild, mul_assoc, ← Finset.mul_sum]
  rw [pilot_child_sum W i p (f p.val)]

/-- Conditioning for an arbitrary observable defined only on the actual
native prefixes, including observables of the prefix alone. -/
theorem pilot_cyclic_condition_history (W : PilotCyclicKernel T) (i : Fin 6)
    (f : ↥(histories T i.val) → ℕ → ℝ) :
    (∑ r : ↥T.records, pilotCyclicWeight W r.val *
      f ⟨prefixRecord r.val i, pilot_record_prefix_mem r.val r.property i⟩ (r.val i)) =
      ∑ p : ↥(histories T i.val), pilotPrefixWeight W i.val p.val *
        ∑ m : Fin (T.arms i p.val).P, W.weight i p.val m.val * f p m.val := by
  let g (q : Record) (m : ℕ) := if h : q ∈ histories T i.val then f ⟨q,h⟩ m else 0
  have h := pilot_cyclic_condition W i g
  rw [← Finset.sum_coe_sort] at h
  have hg (r : ↥T.records) :
      g (prefixRecord r.val i) (r.val i) =
        f ⟨prefixRecord r.val i, pilot_record_prefix_mem r.val r.property i⟩ (r.val i) := by
    simp only [g, dite_eq_left (pilot_record_prefix_mem r.val r.property i)]
  have hg' (r : ↥(histories T i.val)) (m : ℕ) : g r.val m = f r m := by
    simp only [g, dite_eq_left r.property]
  simpa only [hg, hg'] using h

end QG.Scalar.Measurements.Stations

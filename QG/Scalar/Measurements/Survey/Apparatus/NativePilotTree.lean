import QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

/-! The canonical padded histories contain exactly all native outcomes. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotTree

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotBranches

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

def restrictRecord (n : ℕ) (r : Record) : Record := fun j => if j.val < n then r j else 0

theorem restrictRecord_at (i : Fin 6) (r : Record) :
    restrictRecord i.val r = prefixRecord r i := rfl

private theorem restrict_ge_six {n : ℕ} (h : 6 ≤ n) (r : Record) :
    restrictRecord n r = r := by
  funext j
  simp only [restrictRecord, ite_eq_left (j.isLt.trans_le h)]

private theorem restrict_mem (r : ↥T.records) (n : ℕ) :
    restrictRecord n r.val ∈ T.records := by
  by_cases h : n < 6
  · exact T.paddedRecord r.val r.property ⟨n, h⟩
  · rw [restrict_ge_six (by omega)]
    exact r.property

def histories (T : PilotPlan w P N L C) (n : ℕ) := T.records.image (restrictRecord n)

private theorem history_mem {n : ℕ} (p : ↥(histories T n)) : p.val ∈ T.records := by
  obtain ⟨r, h, hr⟩ := Finset.mem_image.mp p.property
  rw [← hr]
  exact restrict_mem ⟨r, h⟩ n

private theorem history_cut {n : ℕ} (p : ↥(histories T n)) :
    restrictRecord n p.val = p.val := by
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp p.property
  rw [← hr]
  funext j
  by_cases h : j.val < n <;> simp [restrictRecord, h]

private theorem nested_restrict {n m : ℕ} (h : n ≤ m) (r : Record) :
    restrictRecord n (restrictRecord m r) = restrictRecord n r := by
  funext j
  by_cases hj : j.val < n
  · simp [restrictRecord, hj, hj.trans_le h]
  · simp [restrictRecord, hj]

private theorem before_update (r : Record) (i j : Fin 6) (h : j ≤ i) (m : ℕ) :
    prefixRecord (Function.update r i m) j = prefixRecord r j := by
  funext k
  by_cases hk : k < j
  · have hki : k ≠ i := (hk.trans_le h).ne
    simp [prefixRecord, hk, hki]
  · simp [prefixRecord, hk]

private theorem update_mem (p : ↥(histories T i.val)) (m : Fin (PilotAdmission.resultCount T i p.val)) :
    Function.update p.val i m.val ∈ T.records := by
  let r := Function.update p.val i m.val
  have hp := history_mem p
  have hbefore (j : Fin 6) (hj : j ≤ i) : T.authorized j r ↔ T.authorized j p.val := by
    rw [← T.authorized_prefix j r, before_update _ _ _ hj, T.authorized_prefix]
  have harm (j : Fin 6) (hj : j ≤ i) : T.arms j r = T.arms j p.val := by
    rw [T.adaptive j r, before_update _ _ _ hj, ← T.adaptive]
  apply (T.all r).mpr
  intro j
  by_cases hj : j < i
  · have he : r j = p.val j := Function.update_of_ne hj.ne _ _
    have hx := (T.all p.val).mp hp j
    have hgate : (T.permit j r = true ∧ ∀ k < j, T.permit k r = true) ↔
        (T.permit j p.val = true ∧ ∀ k < j, T.permit k p.val = true) := hbefore j hj.le
    simpa only [he, harm j hj.le, hgate] using hx
  · by_cases hji : j = i
    · subst j
      have he : r i = m.val := Function.update_self i m.val p.val
      have hgate : (T.permit i r = true ∧ ∀ k < i, T.permit k r = true) ↔
          T.authorized i p.val := hbefore i le_rfl
      rw [he, harm i le_rfl]
      have hm := m.isLt
      by_cases hg : T.authorized i p.val
      · rw [ite_eq_left (hgate.mpr hg)]
        simpa only [ite_eq_left hg, PilotAdmission.resultCount] using hm
      · rw [ite_eq_right (fun h => hg (hgate.mp h))]
        simp only [PilotAdmission.resultCount, ite_eq_right hg] at hm
        omega
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm hji)
      have hpz : p.val j = 0 := by
        have hh := congrFun (history_cut p) j
        simpa only [restrictRecord, ite_eq_right (by omega : ¬ j.val < i.val)] using hh.symm
      have hrz : r j = 0 := (Function.update_of_ne hji _ _).trans hpz
      rw [hrz]
      split
      · exact (T.arms j r).levels_positive
      · rfl

private theorem update_histories {i : Fin 6} (p : ↥(histories T i.val))
    (m : Fin (PilotAdmission.resultCount T i p.val)) :
    Function.update p.val i m.val ∈ histories T (i.val+1) := by
  apply Finset.mem_image.mpr
  refine ⟨_, update_mem p m, ?_⟩
  funext j
  by_cases hj : j.val < i.val + 1
  · simp [restrictRecord, hj]
  · have hne : j ≠ i := by intro h; subst j; omega
    have hpz : p.val j = 0 := by
      have hh := congrFun (history_cut p) j
      simpa only [restrictRecord, ite_eq_right (by omega : ¬ j.val < i.val)] using hh.symm
    simp [restrictRecord, hj, hne, hpz]

private theorem parent_histories {i : Fin 6} (p : ↥(histories T (i.val+1))) :
    restrictRecord i.val p.val ∈ histories T i.val :=
  Finset.mem_image.mpr ⟨p.val, history_mem p, rfl⟩

private def toChild {i : Fin 6}
    (p : Σ r : ↥(histories T i.val), Fin (PilotAdmission.resultCount T i r.val)) :
    ↥(histories T (i.val+1)) :=
  ⟨Function.update p.1.val i p.2.val, update_histories p.1 p.2⟩

private def toParent {i : Fin 6} (p : ↥(histories T (i.val+1))) :
    Σ r : ↥(histories T i.val), Fin (PilotAdmission.resultCount T i r.val) :=
  ⟨⟨restrictRecord i.val p.val, parent_histories p⟩,
    ⟨p.val i, Finset.mem_range.mp (outcome_mem_range ⟨p.val, history_mem p⟩ i)⟩⟩

private theorem cut_update {i : Fin 6} (p : ↥(histories T i.val)) (m : ℕ) :
    restrictRecord i.val (Function.update p.val i m) = p.val := by
  rw [← history_cut p]
  funext j
  by_cases hj : j.val < i.val
  · have hne : j ≠ i := (show j < i from hj).ne
    simp [restrictRecord, hj, hne]
  · simp [restrictRecord, hj]

/-- The canonical next-level histories biject with the admissible outcome
range at every actual parent, including the single veto child. -/
def childEquiv (T : PilotPlan w P N L C) (i : Fin 6) :
    (Σ r : ↥(histories T i.val), Fin (PilotAdmission.resultCount T i r.val)) ≃
      ↥(histories T (i.val+1)) where
  toFun := toChild
  invFun := toParent
  left_inv p := by
    apply Sigma.ext
    · exact Subtype.ext (cut_update p.1 p.2.val)
    · apply (Fin.heq_ext_iff (congrArg (PilotAdmission.resultCount T i)
        (cut_update p.1 p.2.val))).mpr
      change Function.update p.1.val i p.2.val i = p.2.val
      exact Function.update_self i p.2.val p.1.val
  right_inv p := by
    apply Subtype.ext
    funext j
    change Function.update (restrictRecord i.val p.val) i (p.val i) j = p.val j
    by_cases hj : j = i
    · subst j
      exact Function.update_self i (p.val i) (restrictRecord i.val p.val)
    · rw [Function.update_of_ne hj]
      by_cases hji : j.val < i.val
      · simp [restrictRecord, hji]
      · have h : ¬ j.val < i.val + 1 := by
          have hv : j.val ≠ i.val := fun he => hj (Fin.ext he)
          omega
        have hz := congrFun (history_cut p) j
        simpa only [restrictRecord, ite_eq_right hji, ite_eq_right h] using hz

private theorem zero_mem (T : PilotPlan w P N L C) : (0 : Record) ∈ T.records := by
  apply (T.all 0).mpr
  intro i
  split
  · exact (T.arms i 0).levels_positive
  · rfl

private theorem histories_zero (T : PilotPlan w P N L C) : histories T 0 = {0} := by
  ext r
  constructor
  · rintro h
    obtain ⟨_, _, hr⟩ := Finset.mem_image.mp h
    rw [← hr]
    exact Finset.mem_singleton_self _
  · intro h
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_image.mpr ⟨0, zero_mem T, rfl⟩

private theorem histories_six (T : PilotPlan w P N L C) : histories T 6 = T.records := by
  have h : restrictRecord 6 = id := funext (restrict_ge_six (le_refl 6))
  rw [histories, h, Finset.image_id]

private def readPrefix (r : ↥T.records) (i : Fin 6) : NativePilot.Prefix T i :=
  ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩

private def before (r : Record) (i : Fin 6) : ℝ :=
  if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r).stop

private theorem before_prefix (r : Record) (i : Fin 6) :
    before (T := T) (prefixRecord r i) i = before (T := T) r i := by
  unfold before
  split
  · rfl
  · rename_i hi
    let j : Fin 6 := ⟨i.val-1, by omega⟩
    have hj : j ≤ i := by change i.val - 1 ≤ i.val; omega
    change (T.arms j (prefixRecord r i)).stop = (T.arms j r).stop
    rw [T.adaptive j (prefixRecord r i), StationPlacement.prefixRecord_nested r hj, ← T.adaptive]

private def prefixStage (F : NativePilot.Flights T) (κ : Native.Index x) (i : Fin 6)
    (p : NativePilot.Prefix T i) (m : ℕ) : Op x.H :=
  NativePilot.branch T F κ i p m *
    unitaryOp (κ.wait (L*((T.arms i p.val).start - before (T := T) p.val i)))

private theorem stage_eq_prefix (F : NativePilot.Flights T) (κ : Native.Index x)
    (r : ↥T.records) (i : Fin 6) :
    stage F κ r i = prefixStage F κ i (readPrefix r i) (r.val i) := by
  unfold stage prefixStage
  rw [show (readPrefix r i).val = prefixRecord r.val i from rfl, before_prefix, ← T.adaptive]
  rfl

private theorem stage_congr (F : NativePilot.Flights T) (κ : Native.Index x)
    (i : Fin 6) {r s : ↥T.records}
    (h : restrictRecord (i.val+1) r.val = restrictRecord (i.val+1) s.val) :
    stage F κ r i = stage F κ s i := by
  have hirm : r.val i = s.val i := by
    simpa only [restrictRecord, ite_eq_left (Nat.lt_succ_self _)] using congrFun h i
  have hpre : readPrefix r i = readPrefix s i := by
    apply Subtype.ext
    change restrictRecord i.val r.val = restrictRecord i.val s.val
    rw [← nested_restrict (Nat.le_succ i.val) r.val, h, nested_restrict]
    exact Nat.le_succ i.val
  rw [stage_eq_prefix, stage_eq_prefix, hpre, hirm]

private def prefixColumn (F : NativePilot.Flights T) (κ : Native.Index x) (r : ↥T.records) :
    ℕ → Op x.H
  | 0 => 1
  | n+1 =>
    if h : n < 6 then stage F κ r ⟨n,h⟩ * prefixColumn F κ r n
    else prefixColumn F κ r n

private theorem prefixColumn_congr (F : NativePilot.Flights T) (κ : Native.Index x)
    {r s : ↥T.records} {n : ℕ} (h : restrictRecord n r.val = restrictRecord n s.val) :
    prefixColumn F κ r n = prefixColumn F κ s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsmall : restrictRecord n r.val = restrictRecord n s.val := by
      rw [← nested_restrict (Nat.le_succ n) r.val, h, nested_restrict (Nat.le_succ n)]
    by_cases hn : n < 6
    · simp only [prefixColumn, dite_eq_left hn, stage_congr F κ ⟨n, hn⟩ h, ih hsmall]
    · simp only [prefixColumn, dite_eq_right hn, ih hsmall]

private theorem normalized_children {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (v : x.H.E)
    (i : Fin 6) (p : ↥(histories T i.val)) :
    ∑ m : Fin (PilotAdmission.resultCount T i p.val),
      ‖prefixColumn F κ
        (⟨(toChild ⟨p,m⟩).val, history_mem (toChild ⟨p,m⟩)⟩ : ↥T.records) (i.val+1) v‖ ^ 2 =
    ‖prefixColumn F κ (⟨p.val, history_mem p⟩ : ↥T.records) i.val v‖ ^ 2 := by
  let prior : NativePilot.Prefix T i :=
    ⟨p.val, by
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp p.property
      exact Finset.mem_image.mpr ⟨r, hr, he⟩⟩
  let u := prefixColumn F κ (⟨p.val, history_mem p⟩ : ↥T.records) i.val v
  let u' := κ.wait (L*((T.arms i p.val).start - before (T := T) p.val i)) u
  symm
  calc
    _ = ‖u'‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∑ m : Fin (PilotAdmission.resultCount T i p.val),
        ‖NativePilot.branch T F κ i prior m.val u'‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ‖NativePilot.branch T F κ i prior m u'‖ ^ 2)]
      exact (stage_normalized hJ κ i prior u').symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      let q : ↥T.records := ⟨(toChild ⟨p,m⟩).val, history_mem (toChild ⟨p,m⟩)⟩
      have hp : readPrefix q i = prior := Subtype.ext (cut_update p m.val)
      have hm : q.val i = m.val := by
        change Function.update p.val i m.val i = m.val
        exact Function.update_self i m.val p.val
      have hq := prefixColumn_congr F κ
        (r := q) (s := ⟨p.val, history_mem p⟩) (n := i.val)
        ((cut_update p m.val).trans (history_cut p).symm)
      change _ = ‖prefixColumn F κ q (i.val+1) v‖ ^ 2
      simp only [prefixColumn, dite_eq_left i.isLt, hq, stage_eq_prefix, hp, hm, prefixStage,
        mul_apply_eq_comp]
      rfl

private def mass (F : NativePilot.Flights T) (κ : Native.Index x) (v : x.H.E) (n : ℕ) :=
  ∑ p : ↥(histories T n), ‖prefixColumn F κ (⟨p.val, history_mem p⟩ : ↥T.records) n v‖ ^ 2

private theorem mass_eq {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (v : x.H.E)
    (n : ℕ) (hn : n ≤ 6) : mass F κ v n = ‖v‖ ^ 2 := by
  induction n with
  | zero =>
    unfold mass
    simp [prefixColumn, histories_zero]
  | succ n ih =>
    let i : Fin 6 := ⟨n, by omega⟩
    rw [← ih (by omega)]
    change mass F κ v (i.val+1) = mass F κ v i.val
    unfold mass
    rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun p _ => normalized_children hJ κ v i p

/-- The exact native retained histories form a normalized Kraus column.
All six singleton results are accounted for by the actual adaptive tree. -/
theorem outcome_normalized {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (v : x.H.E) :
    ∑ r : ↥T.records, ‖outcome F κ r v‖ ^ 2 = ‖v‖ ^ 2 := by
  have he (r : ↥T.records) : outcome F κ r =
      unitaryOp (κ.wait (L*(T.finish-(T.arms 5 r.val).stop))) * prefixColumn F κ r 6 := by
    simp [outcome, List.ofFn_succ, prefixColumn, mul_assoc]
  have hh := mass_eq hJ κ v 6 le_rfl
  rw [← hh]
  unfold mass
  let e : ↥T.records ≃ ↥(histories T 6) :=
    Equiv.subtypeEquivRight (fun _ => by rw [histories_six])
  apply Fintype.sum_equiv e
  intro r
  rw [he, mul_apply_eq_comp]
  change ‖κ.wait _ (prefixColumn F κ r 6 v)‖ ^ 2 =
    ‖prefixColumn F κ (⟨(e r).val, history_mem (e r)⟩ : ↥T.records) 6 v‖ ^ 2
  rw [LinearIsometryEquiv.norm_map]
  rfl

end QG.Scalar.Laboratory.NativePilotTree

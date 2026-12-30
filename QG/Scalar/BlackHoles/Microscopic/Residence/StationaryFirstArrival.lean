import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots

/-! First-arrival decomposition on the installed exterior stationary walk. The bound
concerns the actual vector surviving outside ground and the terminal body band through the
common cutoff. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StationaryFirstArrival

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s}

private abbrev Body (d : Mesh s) := visitHilbert d x.H
private abbrev Past := visitBodySpace x H d (1 ≤ ·)

/-- Ground and terminal body indices with the physical field in the
positive past on every coordinate. -/
def terminalSpace (d : Mesh s) : Submodule ℂ (Body x d).E where
  carrier := {v | v ∈ Past (d := d) x H ∧ terminalBodySupport x v}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => rfl⟩
  add_mem' {v w} hv hw := by
    refine ⟨Submodule.add_mem _ hv.1 hw.1, fun i hi h => ?_⟩
    change v i + w i = 0
    rw [hv.2 i hi h, hw.2 i hi h, add_zero]
  smul_mem' a v hv := by
    refine ⟨Submodule.smul_mem _ a hv.1, fun i hi h => ?_⟩
    change a • v i = 0
    rw [hv.2 i hi h, smul_zero]

private abbrev eval (i : VisitBodyIndex d) :=
  lp.evalCLM ℂ (fun _ : VisitBodyIndex d => x.H.E) 2 i

private theorem terminalSpace_closed : IsClosed (terminalSpace x H d : Set (Body x d).E) := by
  let P := visitSlotSpace x H d (1 ≤ ·)
  let Q : VisitBodyIndex d → Set (Body x d).E := fun i => eval x i ⁻¹' (P : Set x.H.E)
  let R : {i : VisitBodyIndex d // 0 < i.1 ∧ ¬boundary d i.1} → Set (Body x d).E :=
    fun i => eval x i.val ⁻¹' ({0} : Set x.H.E)
  have he : (terminalSpace x H d : Set (Body x d).E) = (⋂ i, Q i) ∩ (⋂ i, R i) := by
    ext v
    constructor
    · rintro ⟨hp, ht⟩
      exact ⟨mem_iInter.mpr hp, mem_iInter.mpr fun i => ht i.val i.property.1 i.property.2⟩
    · intro hv
      refine ⟨mem_iInter.mp hv.1, fun i hi hb => ?_⟩
      exact mem_iInter.mp hv.2 ⟨i, hi, hb⟩
  rw [he]
  exact (isClosed_iInter fun i =>
    (Submodule.isClosed_topologicalClosure _).preimage (eval x i).continuous).inter
      (isClosed_iInter fun i => isClosed_singleton.preimage (eval x i.val).continuous)

private instance : CompleteSpace (terminalSpace x H d) :=
  (terminalSpace_closed (d := d) x H).completeSpace_coe

/-- Orthogonal projection testing the actual terminal body band and
the positive-past field on the physical Hilbert sum. -/
def terminalProjection : Op (Body x d) := (terminalSpace x H d).starProjection

theorem terminalProjection_support (v : (Body x d).E) :
    terminalProjection x H v ∈ Past x H ∧ terminalBodySupport x (terminalProjection x H v) :=
  (terminalSpace x H d).starProjection_apply_mem v

private theorem terminalProjection_inner_sub (v : (Body x d).E)
    {u : (Body x d).E} (hu : u ∈ terminalSpace x H d) :
    ⟪u, v - terminalProjection x H v⟫_ℂ = 0 :=
  ((terminalSpace x H d).mem_orthogonal _).mp
    ((terminalSpace x H d).sub_starProjection_mem_orthogonal v) u hu

private theorem basis_past {z : x.H.E} (hz : z ∈ visitSlotSpace x H d (1 ≤ ·))
    (i : VisitBodyIndex d) : visitBody d x.H i.1 i.2 z ∈ Past x H := by
  intro j
  rw [visitBody_apply]
  by_cases he : j = i
  · subst j
    rw [lp.single_apply_self]
    exact hz
  · rw [lp.single_apply_ne _ _ _ he]
    exact Submodule.zero_mem _

/-- On positive-past inputs the orthogonal projection is the literal
coordinate cutoff at ground and the terminal band. -/
theorem terminalProjection_coordinate (v : (Body x d).E) (hv : v ∈ Past x H)
    (i : VisitBodyIndex d) :
    terminalProjection x H v i = if i.1 = 0 ∨ boundary d i.1 then v i else 0 := by
  let a := v - terminalProjection x H v
  by_cases hi : i.1 = 0 ∨ boundary d i.1
  · have hp := (Past x H).sub_mem hv (terminalProjection_support x H v).1
    have htest : visitBody d x.H i.1 i.2 (a i) ∈ terminalSpace x H d := by
      refine ⟨basis_past x H (hp i) i, fun j hj hjb => ?_⟩
      rw [visitBody_apply, lp.single_apply_ne _ _ _]
      intro he
      subst j
      exact hi.elim (Nat.ne_of_gt hj) hjb
    have hz := terminalProjection_inner_sub x H v htest
    rw [visitBody_apply, lp.inner_single_left, inner_self_eq_zero] at hz
    rw [ite_eq_left hi]
    exact (sub_eq_zero.mp hz).symm
  · rw [ite_eq_right hi]
    exact (terminalProjection_support x H v).2 i
      (Nat.pos_of_ne_zero fun he => hi (Or.inl he)) (fun he => hi (Or.inr he))

private theorem terminalProjection_energy (v : (Body x d).E) :
    ‖v - terminalProjection x H v‖ ^ 2 + ‖terminalProjection x H v‖ ^ 2 = ‖v‖ ^ 2 := by
  have ho := terminalProjection_inner_sub x H v
    ((terminalSpace x H d).starProjection_apply_mem v)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (terminalProjection x H v) (v - terminalProjection x H v) ho
  rw [show terminalProjection x H v + (v - terminalProjection x H v) = v by abel] at he
  rw [pow_two, pow_two, pow_two, add_comm]
  exact he.symm

section Walk

variable (G : StationaryContactData d) (A : Allocation d)
  (F : Barrier) (B : ExteriorFallbackMargins d)

private abbrev U := visitStep x H d G.spacing_pos (stationaryGatesWithExterior (F := F) G A B)

/-- The vector about to be tested at the next first-arrival slot. Each
step evolves only the remainder from the preceding test. -/
def candidate (v : (Body x d).E) : ℕ → (Body x d).E
  | 0 => v
  | n + 1 => U x H G A F B (candidate v n - terminalProjection x H (candidate v n))

/-- The contribution that first enters the ground or terminal band at this slot. -/
def arrival (v : (Body x d).E) (n : ℕ) : (Body x d).E :=
  terminalProjection x H (candidate x H G A F B v n)

/-- The actual upper column surviving the first-arrival tests up to
and including this slot. -/
def upper (v : (Body x d).E) (n : ℕ) : (Body x d).E :=
  candidate x H G A F B v n - arrival x H G A F B v n

private theorem candidate_succ (v : (Body x d).E) (n : ℕ) :
    candidate x H G A F B v (n + 1) = U x H G A F B (upper x H G A F B v n) := rfl

/-- The surviving upper vector is the exact power of the installed step
compressed after each visit by the complement of the terminal projection. -/
theorem upper_iterate (v : (Body x d).E) (n : ℕ) :
    upper x H G A F B v n =
      (((1 - terminalProjection x H).comp (unitaryOp (U x H G A F B)) : Op (Body x d)) : _ → _)^[n]
        ((1 - terminalProjection x H : Op (Body x d)) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    change candidate x H G A F B v (n + 1) - terminalProjection x H (candidate x H G A F B v (n + 1)) = _
    rw [candidate_succ]
    rfl

private theorem split (v : (Body x d).E) (n : ℕ) :
    candidate x H G A F B v n = upper x H G A F B v n + arrival x H G A F B v n := by
  rw [upper, sub_add_cancel]

private theorem step_past {v : (Body x d).E} (hv : v ∈ Past x H) :
    U x H G A F B v ∈ Past x H := by
  simpa only [min_eq_right (by decide : (0 : ℤ) ≤ 1), zero_add] using
    visitStep_support x H d G.spacing_pos (stationaryGatesWithExterior (F := F) G A B) 1 hv

theorem candidate_past {v : (Body x d).E} (hv : v ∈ Past x H) (n : ℕ) :
    candidate x H G A F B v n ∈ Past x H := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [candidate_succ]
    exact step_past x H G A F B ((Past x H).sub_mem ih
      (terminalProjection_support x H (candidate x H G A F B v n)).1)

theorem arrival_support (v : (Body x d).E) (n : ℕ) :
    arrival x H G A F B v n ∈ Past x H ∧
      terminalBodySupport x (arrival x H G A F B v n) :=
  terminalProjection_support x H _

/-- In each tested column the upper survivor is the actual restriction
to the strictly positive nonterminal body indices. -/
theorem upper_coordinate {v : (Body x d).E} (hv : v ∈ Past x H)
    (n : ℕ) (i : VisitBodyIndex d) :
    upper x H G A F B v n i =
      if i.1 = 0 ∨ boundary d i.1 then 0 else candidate x H G A F B v n i := by
  change candidate x H G A F B v n i - arrival x H G A F B v n i = _
  rw [arrival, terminalProjection_coordinate x H _ (candidate_past x H G A F B hv n)]
  split <;> simp

/-- Duhamel's sum on the installed exterior walk, with the actual
unmeasured unitary applied to each first-arrival contribution after its
arrival date. -/
theorem decompose (v : (Body x d).E) (n : ℕ) :
    (U x H G A F B)^[n] v = upper x H G A F B v n +
      ∑ j : Fin (n + 1), (U x H G A F B)^[n - j.val] (arrival x H G A F B v j.val) := by
  let W := U x H G A F B
  let a := arrival x H G A F B v
  let b := upper x H G A F B v
  change W^[n] v = b n + ∑ j : Fin (n + 1), W^[n - j.val] (a j.val)
  induction n with
  | zero =>
    change v = b 0 + ∑ j : Fin 1, a j.val
    rw [Fin.sum_univ_one]
    exact split x H G A F B v 0
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_sum]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Function.iterate_zero_apply]
    have hsum : (∑ j : Fin (n + 1), W (W^[n - j.val] (a j.val))) =
        ∑ j : Fin (n + 1), W^[n + 1 - j.val] (a j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show n + 1 - j.val = (n - j.val) + 1 by have := j.isLt; omega,
        Function.iterate_succ_apply']
    rw [hsum]
    have hb : W (b n) = b (n + 1) + a (n + 1) := split x H G A F B v (n + 1)
    rw [hb]
    abel

/-- The sum of the squares of all first-arrival norms and the upper
residence norm is the initial squared physical Hilbert norm. -/
theorem arrival_energy (v : (Body x d).E) (n : ℕ) :
    ‖upper x H G A F B v n‖ ^ 2 +
      ∑ j : Fin (n + 1), ‖arrival x H G A F B v j.val‖ ^ 2 = ‖v‖ ^ 2 := by
  let a := arrival x H G A F B v
  let b := upper x H G A F B v
  change ‖b n‖ ^ 2 + ∑ j : Fin (n + 1), ‖a j.val‖ ^ 2 = _
  induction n with
  | zero =>
    change ‖b 0‖ ^ 2 + ∑ j : Fin 1, ‖a j.val‖ ^ 2 = ‖v‖ ^ 2
    rw [Fin.sum_univ_one]
    exact terminalProjection_energy (d := d) x H v
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have he : ‖b (n + 1)‖ ^ 2 + ‖a (n + 1)‖ ^ 2 = ‖b n‖ ^ 2 := by
      have h := terminalProjection_energy x H (candidate x H G A F B v (n + 1))
      change ‖b (n + 1)‖ ^ 2 + ‖a (n + 1)‖ ^ 2 =
        ‖candidate x H G A F B v (n + 1)‖ ^ 2 at h
      rwa [candidate_succ, (U x H G A F B).norm_map] at h
    calc
      _ = (‖b (n + 1)‖ ^ 2 + ‖a (n + 1)‖ ^ 2) + ∑ j : Fin (n + 1), ‖a j.val‖ ^ 2 := by
        ring
      _ = ‖v‖ ^ 2 := by rw [he, ih]

/-- Square-root slot budget from the first-arrival norm identity. -/
theorem arrival_sum_le (v : (Body x d).E) (n : ℕ) :
    (∑ j : Fin (n + 1), ‖arrival x H G A F B v j.val‖) ≤
      Real.sqrt (n + 1) * ‖v‖ := by
  have hs : (∑ j : Fin (n + 1), ‖arrival x H G A F B v j.val‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    linarith [arrival_energy x H G A F B v n, sq_nonneg ‖upper x H G A F B v n‖]
  calc
    _ ≤ Real.sqrt (∑ j : Fin (n + 1), (1 : ℝ) ^ 2) *
        Real.sqrt (∑ j : Fin (n + 1), ‖arrival x H G A F B v j.val‖ ^ 2) := by
      simpa only [one_mul] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n + 1)))
        (f := fun _ => (1 : ℝ)) (g := fun j => ‖arrival x H G A F B v j.val‖)
    _ ≤ _ := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hs).trans_eq
        (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _)

private theorem vacuum_past : x.o ∈ visitSlotSpace x H d (1 ≤ ·) := by
  unfold visitSlotSpace visitCoherentSubspace
  apply Submodule.le_topologicalClosure _ (Submodule.subset_span _)
  exact ⟨0, QG.Boson.zero_amplitude, fun _ _ => by simp [pairAmp], x.Q.vacuum.trans
    (visitSectors_expVec x _ QG.Boson.zero_amplitude).symm⟩

private theorem initial_norm (initial : ℕ) (i : Fin (dimension d initial)) :
    ‖visitBody d x.H initial i x.o‖ = 1 :=
  ((visitBody d x.H initial i).norm_map x.o).trans (QG.Cutoffs.vacuumNorm x.D)

/-- The unmeasured first-arrival sum yields the terminal-slot estimate under the upper
residence bound at the cutoff. -/
theorem terminalCutoff (initial cutoff : ℕ) {p : ℝ}
    (hslots : Real.sqrt (cutoff + 1) ≤ r s.1 ^ p)
    (hupper : ∀ i : Fin (dimension d initial),
      ‖upper x H G A F B (visitBody d x.H initial i x.o) cutoff‖ ≤
        r s.1 ^ (-Real.log (Real.log (r s.1))) / 2) :
    StationaryTerminalCutoff x H (U x H G A F B) initial cutoff p := by
  intro i
  let v := visitBody d x.H initial i x.o
  refine ⟨0, upper x H G A F B v cutoff, fun j => arrival x H G A F B v j.val,
    Submodule.zero_mem _, fun j => (arrival_support x H G A F B v j.val).1,
    fun j => (arrival_support x H G A F B v j.val).2, ?_, hupper i, ?_⟩
  · rw [map_zero, zero_add]
    exact decompose x H G A F B v cutoff
  · exact (arrival_sum_le x H G A F B v cutoff).trans
      (by rw [show ‖v‖ = 1 from initial_norm x initial i, mul_one]; exact hslots)

/-- The vacuum-loaded body column lies in the physical past. This
identifies its survivor via `upper_coordinate` at every cutoff. -/
theorem initial_past (initial : ℕ) (i : Fin (dimension d initial)) :
    visitBody d x.H initial i x.o ∈ Past x H :=
  basis_past x H (vacuum_past x H) ⟨initial, i⟩

end Walk

end QG.Scalar.Microscopic.StationaryFirstArrival

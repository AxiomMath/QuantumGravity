import QG.Scalar.Laboratory.Controls.LabSpareVacuumReset

/-! A common natural-number index for the full installed vacuum marginal
and the ordinary working and spare vacuum reset. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.AlignedReset

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step pilotShift)
open private labVacuumResetIndex from QG.Scalar.Laboratory.Controls.LabVacuumReset
open private labSpareResetColumn from QG.Scalar.Laboratory.Controls.LabSpareVacuumReset

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r j : ℕ} {ε : ℝ}

/-- The full occupation set is countably infinite, including when the
working sector is empty. -/
def occupationEnumeration (ι : Type) [Fintype ι] (m r : ℕ) :
    ℕ ≃ Occupations ι m r := by
  let α := Occupations ι m r
  have : Infinite α := Infinite.of_injective (fun n : ℕ => (fun _ => n) : ℕ → α)
    (fun _ _ h => congrFun h (.inr 0))
  have : Finite Preset := Fields.preset_finite
  have : Countable α := by
    dsimp [α, Occupations, Low, Clock]
    infer_instance
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ α))

variable {U : StockBand A j ε} {F : Canonical.Spares.Frame U.D m} {order : ℕ}
  {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- Every installed occupation contributes its original vacuum coordinate,
with the exact shifted preparation on that coordinate. -/
def physicalState (e : ℕ ≃ Occupations ι m U.r)
    (P : Frame U F order) (H : Circle U.D S ε y g t)
    (hw : 0 < H.weight U.r) (s : Preset) : State x.H where
  vec i := P.shiftedColumn H s ((P.V (e i)).toContinuousLinearMap.adjoint x.o)
  trace_one := by
    let f (a : Occupations ι m U.r) := P.shiftedColumn H s ((P.V a).toContinuousLinearMap.adjoint x.o)
    have hs : HasSum (fun a => ‖f a‖ ^ 2) 1 := by
      simpa only [f, QG.Scalar.Laboratory.shiftedColumn_norm P H s hw, QG.Cutoffs.vacuumNorm x.D, one_pow]
        using QG.Scalar.Laboratory.columnCoefficients_hasSum P.toColumns x.o
    exact e.hasSum_iff.mpr hs

theorem physicalState_vec (e : ℕ ≃ Occupations ι m U.r)
    (P : Frame U F order) (H : Circle U.D S ε y g t)
    (hw : 0 < H.weight U.r) (s : Preset) (i : ℕ) :
    (physicalState e P H hw s).vec i =
      P.shiftedColumn H s ((P.V (e i)).toContinuousLinearMap.adjoint x.o) := rfl

theorem physicalState_prepared (e : ℕ ≃ Occupations ι m U.r)
    (P : Frame U F order) (H : Circle U.D S ε y g t)
    (hw : 0 < H.weight U.r) (s : Preset) :
    P.prepared H s (physicalState e P H hw s) :=
  fun B => e.tsum_eq (fun a => ev (P.shiftedColumn H s ((P.V a).toContinuousLinearMap.adjoint x.o)) B)

omit [Fintype ι] in
/-- Embed the ordinary occupations with all clock, mate and high
coordinates set to zero. -/
def resetOccupation (ι : Type) (m r : ℕ) : ((ι ⊕ Fin m) → ℕ) ↪ Occupations ι m r where
  toFun a := Sum.elim (Sum.elim a 0) 0
  inj' := by
    intro a b h
    exact funext fun i => congrFun h (.inl (.inl i))

omit [Fintype ι] in
/-- The occupied indices of the ordinary reset in the common enumeration. -/
def ordinaryResetIndex (e : ℕ ≃ Occupations ι m r) : ((ι ⊕ Fin m) → ℕ) ↪ ℕ :=
  (resetOccupation ι m r).trans e.symm.toEmbedding

omit [Fintype ι] in
private theorem extend_zero_map {α β γ δ : Type*} [Zero γ] [Zero δ]
    (i : α → β) (f : α → γ) (p : γ → δ) (hp : p 0 = 0) (a : β) :
    p (Function.extend i f 0 a) = Function.extend i (p ∘ f) 0 a := by
  have hzero : p ∘ (0 : β → γ) = 0 := funext fun _ => hp
  rw [Function.apply_extend p i 0 a, hzero]

variable (G : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r)

/-- The ordinary reset uses the original spare vacuum columns, padded
with zeros on the complement of the embedded ordinary occupations. -/
def ordinaryReset : State x.H where
  vec := Function.extend (ordinaryResetIndex e) (labSpareResetColumn G) 0
  trace_one := by
    have hs : HasSum (fun a => ‖labSpareResetColumn G a‖ ^ 2) 1 := by
      simpa only [labSpareResetColumn, (G.V 0).norm_map, QG.Cutoffs.vacuumNorm x.D, one_pow]
        using QG.Scalar.Laboratory.columnCoefficients_hasSum G.toColumns x.o
    simp_rw [extend_zero_map _ _ (fun v : x.H.E => ‖v‖ ^ 2) (by simp)]
    exact (hasSum_extend_zero (ordinaryResetIndex e).injective).mpr hs

omit [Fintype ι] in
theorem ordinaryReset_vec_at (a : (ι ⊕ Fin m) → ℕ) :
    (ordinaryReset G e).vec (e.symm (resetOccupation ι m r a)) =
      G.V 0 ((G.V a).toContinuousLinearMap.adjoint x.o) :=
  (ordinaryResetIndex e).injective.extend_apply _ _ a

omit [Fintype ι] in
theorem ordinaryReset_vec_outside {i : ℕ} (hi : i ∉ range (ordinaryResetIndex e)) :
    (ordinaryReset G e).vec i = 0 :=
  Function.extend_apply' (f := ordinaryResetIndex e) (labSpareResetColumn G) 0 i hi

omit [Fintype ι] in
private theorem index_of_clock_high_zero (e : ℕ ≃ Occupations ι m r) (i : ℕ)
    (hz : (∀ k : Clock r, e i (.inl (.inr k)) = 0) ∧
      ∀ k : Fin 40, e i (.inr k) = 0) :
    e.symm (resetOccupation ι m r (fun k => e i (.inl (.inl k)))) = i := by
  apply e.injective
  rw [e.apply_symm_apply]
  funext k
  rcases k with (k | k)
  · rcases k with (k | k)
    · rfl
    · exact (hz.1 k).symm
  · exact (hz.2 k).symm

omit [Fintype ι] in
theorem ordinaryReset_vec (i : ℕ) :
    (ordinaryReset G e).vec i =
      if (∀ k : Clock r, e i (.inl (.inr k)) = 0) ∧ ∀ k : Fin 40, e i (.inr k) = 0
      then G.V 0 ((G.V (fun k => e i (.inl (.inl k)))).toContinuousLinearMap.adjoint x.o)
      else 0 := by
  split_ifs with hz
  · conv_lhs => rw [← index_of_clock_high_zero e i hz]
    rw [ordinaryReset_vec_at]
  · apply ordinaryReset_vec_outside
    rintro ⟨a, rfl⟩
    apply hz
    change (∀ k : Clock r, e (e.symm (resetOccupation ι m r a)) (.inl (.inr k)) = 0) ∧
      ∀ k : Fin 40, e (e.symm (resetOccupation ι m r a)) (.inr k) = 0
    rw [e.apply_symm_apply]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Every original reset column occurs at its canonical occupation index
in the prior presentation. -/
private theorem labSpareVacuumReset_vec_at (a : (ι ⊕ Fin m) → ℕ) :
    (QG.Scalar.Laboratory.labSpareVacuumReset G).vec (labVacuumResetIndex (ι ⊕ Fin m) a) =
      G.V 0 ((G.V a).toContinuousLinearMap.adjoint x.o) :=
  (labVacuumResetIndex (ι ⊕ Fin m)).injective.extend_apply _ _ a

/-- Reindex any zero-preserving column quantity between the two
presentations of the ordinary reset. -/
theorem ordinaryReset_tsum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : x.H.E → α) (hf : f 0 = 0) :
    (∑' i, f ((ordinaryReset G e).vec i)) = ∑' i, f ((QG.Scalar.Laboratory.labSpareVacuumReset G).vec i) := by
  let old := labVacuumResetIndex (ι ⊕ Fin m)
  change (∑' i, f (Function.extend (ordinaryResetIndex e) (labSpareResetColumn G) 0 i)) =
    ∑' i, f (Function.extend old (labSpareResetColumn G) 0 i)
  simp_rw [extend_zero_map _ _ f hf, tsum_extend_zero (ordinaryResetIndex e).injective,
    tsum_extend_zero old.injective]

theorem ordinaryReset_reset : Canonical.Spares.reset G.toColumns 0 x.o (ordinaryReset G e) := by
  intro B
  exact (ordinaryReset_tsum G e (fun v => ev v B) (by simp [ev])).trans
    (QG.Scalar.Laboratory.labSpareVacuumReset_reset G B)

theorem ordinaryReset_pilotShift_mem_zero (T : Columns x.H (Clock r → ℕ)) (y : Means ι)
    (hZero : ∀ i, pilotShift A y ((QG.Scalar.Laboratory.labSpareVacuumReset G).vec i) ∈ range (T.V 0)) :
    ∀ i, pilotShift A y ((ordinaryReset G e).vec i) ∈ range (T.V 0) := by
  intro i
  by_cases hi : i ∈ range (ordinaryResetIndex e)
  · obtain ⟨a, rfl⟩ := hi
    have h := hZero (labVacuumResetIndex (ι ⊕ Fin m) a)
    rw [labSpareVacuumReset_vec_at] at h
    change pilotShift A y ((ordinaryReset G e).vec (e.symm (resetOccupation ι m r a))) ∈ _
    rwa [ordinaryReset_vec_at]
  · rw [ordinaryReset_vec_outside G e hi, map_zero]
    exact ⟨0, (T.V 0).map_zero⟩

/-- A pilot shift of the aligned reset has zero ordinary clock occupation
for the supplied disjoint clock ladders. -/
theorem ordinaryReset_pilotShift_mem_dialZero
    (a : Shear c) (K : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary K b)
    (B : DialBank x r) (hB : Canonical.Spares.disjointClock G B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (y : Means ι) :
    ∀ i, pilotShift A y ((ordinaryReset G e).vec i) ∈ range (T.V 0) :=
  ordinaryReset_pilotShift_mem_zero G e T y
    (QG.Scalar.Laboratory.labSpareVacuumReset_pilotShift_mem_dialZero G a K b hx B hB T hL y)

end QG.Scalar.Measurements.Laboratory.AlignedReset

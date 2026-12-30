import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerInstallation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFallbackWord
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFallbackTwoExit

/-! Exterior fallback blocks can be changed without changing any
reached contact column or the selected ordinary mixer. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private BlockAt BlockAt.mk BlockAt.label BlockAt.gate chosenBlock blocksOfAt tableBlocks
  vacuum vacuum_valid fallback_valid attachVacuum word_ne_zero_of_index unitary_decEq_congr BlockAt.valid
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- These levels are beyond the possible ordinary first-crossing
interval and outside all the prescribed stationary regimes. -/
def exteriorFallback (d : Mesh s) (m : ℕ) : Prop :=
  0 < m ∧ ¬ (main d m ∨ lowRange d m) ∧ ¬ boundary d m ∧
    (10/9 : ℝ) * threshold s < IdleLaw.mass s m

theorem exteriorFallback_not_used {m : ℕ} (h : exteriorFallback d m) :
    m ∉ stationaryUsed d := by
  rintro (hzero | hmain | hlow | hb)
  · exact h.1.ne' hzero
  · exact h.2.1 (Or.inl hmain)
  · exact h.2.1 (Or.inr hlow)
  · exact h.2.2.1 hb

private def exteriorBlocks (G : StationaryContactData d) (A : Allocation d)
    (E : ∀ m, exteriorFallback d m → BlockAt d m) : GateBlocks d :=
  blocksOfAt d fun m => if he : exteriorFallback d m then E m he else chosenBlock G A F m

private theorem exteriorBlocks_unchanged (G : StationaryContactData d) (A : Allocation d)
    (E : ∀ m, exteriorFallback d m → BlockAt d m) {m : ℕ} (hm : ¬ exteriorFallback d m)
    {a : Address} (ha : acceptable d m a) (b : Address) :
    (exteriorBlocks (F := F) G A E).C b a = (stationaryGates G A F).C b a := by
  by_cases hb : acceptable d m b
  · rw [GateBlocks.C_at_charge _ hb ha]
    change extendContact _ _ b a = (tableBlocks G A F).C b a
    rw [GateBlocks.C_at_charge _ hb ha]
    change extendContact
      (BlockAt.label (if he : exteriorFallback d m then E m he else chosenBlock G A F m))
      (BlockAt.gate (if he : exteriorFallback d m then E m he else chosenBlock G A F m)) b a = _
    rw [dite_eq_right hm]
    rfl
  · have h₁ : (exteriorBlocks (F := F) G A E).C b a = 0 := by
      by_contra h
      exact hb ((exteriorBlocks (F := F) G A E).C_charge ha h)
    have h₂ : (stationaryGates G A F).C b a = 0 := by
      by_contra h
      exact hb ((stationaryGates G A F).charge m a ha b h)
    rw [h₁,h₂]

private theorem exteriorBlocks_unchanged_vacuum (G : StationaryContactData d) (A : Allocation d)
    (E : ∀ m, exteriorFallback d m → BlockAt d m) {m : ℕ} (hm : ¬ exteriorFallback d m)
    (j : Fin (dimension d m)) (b : Address) :
    (exteriorBlocks (F := F) G A E).C b (m,j.val,0) =
      (stationaryGates G A F).C b (m,j.val,0) :=
  exteriorBlocks_unchanged G A E hm (vacuum_valid d m j) b

private theorem exteriorBlocks_ground (G : StationaryContactData d) (A : Allocation d)
    (E : ∀ m, exteriorFallback d m → BlockAt d m) :
    (exteriorBlocks (F := F) G A E).C (0,0,0) (0,0,0) = 1 := by
  have hzero : acceptable d 0 (0,0,0) :=
    vacuum_valid d 0 ⟨0, by simp [IdleLaw.dimension, Driven.dim]⟩
  rw [exteriorBlocks_unchanged G A E (fun h => h.1.false) hzero]
  exact (stationaryGates G A F).ground

/-- Replace only specified exterior blocks. The canonical gate keeps
the allocation, common mixer, ground contact and every ordinary
and terminal vacuum column. -/
private def stationaryGatesOfExterior (G : StationaryContactData d) (A : Allocation d)
    (E : ∀ m, exteriorFallback d m → BlockAt d m)
    (hemit : ∀ m (_he : exteriorFallback d m), ∃ j : Fin (dimension d m),
      (exteriorBlocks (F := F) G A E).C (0,0,PartnerPorts.mono m) (m,j.val,0) ≠ 0) :
    Gates F d where
  slots := A
  mix := G.mix
  one := (stationaryGates G A F).one
  C := (exteriorBlocks (F := F) G A E).C
  symmetric := (exteriorBlocks (F := F) G A E).C_symmetric
  charge := fun _ _ ha _ h => (exteriorBlocks (F := F) G A E).C_charge ha h
  unitary := fun _ _ _ ha hb => (exteriorBlocks (F := F) G A E).C_columns hb ha
  ground := exteriorBlocks_ground G A E
  positive m h j b hb := by
    rw [exteriorBlocks_unchanged_vacuum G A E (fun he => he.2.1 h) j b]
    exact (stationaryGates G A F).positive m h j b hb
  last m h := by
    obtain ⟨w,hw⟩ := (stationaryGates G A F).last m h
    refine ⟨w,fun j => ⟨(hw j).1, ?_, ?_⟩⟩
    · rw [exteriorBlocks_unchanged_vacuum G A E (fun he => he.2.2.1 h) j _]
      exact (hw j).2.1
    · intro b hb
      rw [exteriorBlocks_unchanged_vacuum G A E (fun he => he.2.2.1 h) j _] at hb
      exact (hw j).2.2 b hb
  extend m hm ho hl hb := by
    by_cases he : exteriorFallback d m
    · obtain ⟨j,hj⟩ := hemit m he
      exact ⟨j.val,j.isLt,hj⟩
    · obtain ⟨j,hj,h⟩ := (stationaryGates G A F).extend m hm ho hl hb
      refine ⟨j,hj,?_⟩
      rw [exteriorBlocks_unchanged_vacuum G A E he ⟨j,hj⟩ _]
      exact h

private def monoSlope (F : Barrier) (m : ℕ) : ℂ :=
  Real.sqrt (Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m))

private def extraSlope (F : Barrier) (m : ℕ) : ℂ :=
  Real.sqrt (allTrigger F m (partnerFallbackWord m) s)

private structure ExteriorFinite (s : IdleLaw.Setting) (F : Barrier) (m n : ℕ) (hn : 0 < n) where
  M : Matrix (Fin n ⊕ (Unit ⊕ Unit)) (Fin n ⊕ (Unit ⊕ Unit)) ℂ
  unitary : M ∈ Matrix.unitaryGroup _ ℂ
  symmetric : Mᵀ = M
  selected : ∀ i, M i (.inl ⟨0,hn⟩) =
    match i with
    | .inl j => if j.val = 0 then
        (Real.sqrt (1 - Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ) else 0
    | .inr (.inl _) => monoSlope (s := s) F m
    | .inr (.inr _) => 0
  extraActive : ∃ i : Fin n, M (.inr (.inr ())) (.inl i) ≠ 0
  decay : Tendsto (fun k : ℕ => ‖M.toBlocks₁₁ ^ k‖) atTop (𝓝 0)

private def exteriorFinite (F : Barrier) (hspace : 0 < spacing s) {m n : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ExteriorFinite s F m n (by omega) := by
  let z := IdleLaw.mass s m * IdleLaw.mass s m
  have hz : 0 < z := by unfold z IdleLaw.mass; positivity
  have ht := partnerFallbackMonopoleSlope_norm F hz
  have hu := partnerFallbackWord_trigger (s := s) F hspace hm
  have hu' : ‖extraSlope (s := s) F m‖ ∈ Set.Ioc (0 : ℝ) 1 := by
    unfold extraSlope
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨Real.sqrt_pos.mpr hu.1, Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hu.2⟩⟩
  cases n with
  | zero => omega
  | succ n =>
    let a : Fin n := ⟨0,by omega⟩
    have h := exists_partnerFallbackTwoExit a (norm_pos_iff.mp ht.1)
      (norm_pos_iff.mp hu'.1) ht.2 hu'.2
    let U := h.choose
    have hU := h.choose_spec
    refine ⟨partnerFallbackTwoExit a (monoSlope (s := s) F m) (extraSlope (s := s) F m) U,
      hU.1.1,hU.1.2,?_,?_,?_⟩
    · intro i
      have hsel := partnerFallbackTwoExit_monopole_selected a F hz (extraSlope (s := s) F m) U i
      have h0 : (0 : Fin (n+1)) = ⟨0,by omega⟩ := Fin.ext (by simp)
      cases i with
      | inl j => simpa only [h0, Fin.ext_iff, Fin.val_zero, z, monoSlope] using hsel
      | inr w => cases w <;> simpa only [h0, z, monoSlope] using hsel
    · exact ⟨hU.2.1.choose.succ,hU.2.1.choose_spec⟩
    · obtain ⟨t,ht,ht'⟩ := hU.2.2
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ht'
        (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2)

private def exteriorAddress (m : ℕ) (hm : 3 ≤ m) : (Unit ⊕ Unit) ↪ Address :=
  ⟨Sum.elim (fun _ => (0,0,PartnerPorts.mono m)) (fun _ => (0,0,partnerFallbackWord m)), by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact False.elim ((partnerFallbackWord_ne_mono hm)
        (congrArg (fun a : Address => a.2.2) h).symm)
    · exact False.elim ((partnerFallbackWord_ne_mono hm)
        (congrArg (fun a : Address => a.2.2) h))
    · exact congrArg Sum.inr (Subsingleton.elim i j)⟩

private theorem exteriorAddress_nonempty {m : ℕ} (hm : 3 ≤ m) (k : Unit ⊕ Unit) :
    (exteriorAddress m hm k).2.2 ≠ 0 := by
  apply word_ne_zero_of_index (by omega : 0 < m)
  cases k with
  | inl k => simp [exteriorAddress, PartnerPorts.mono, index]
  | inr k => exact partnerFallbackWord_index m

private def exteriorBlock (G : StationaryContactData d) (F : Barrier) {m : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ dimension d m) : BlockAt d m := by
  let M := exteriorFinite (s := s) F G.spacing_pos hm hn
  refine BlockAt.mk (Fin (dimension d m) ⊕ (Unit ⊕ Unit)) inferInstance
    (attachVacuum d (exteriorAddress m hm) (exteriorAddress_nonempty hm)) ?_ M.M ?_ M.symmetric
  · rintro (i | i | i)
    · exact vacuum_valid d m i
    · exact fallback_valid d (by omega : 0 < m)
    · exact partnerFallbackWord_acceptable hm
  · have h := M.unitary
    convert h using 1
    exact unitary_decEq_congr _ _ _

/-- The original grid spacing and rate guarantee that the exterior
source admits three positive monopoles and has a residual row. -/
structure ExteriorFallbackMargins (d : Mesh s) : Prop where
  price : 2 * spacing s ≤ threshold s
  rank : Real.log 2 ≤ d.rate * threshold s ^ 2

private theorem exterior_sizes (G : StationaryContactData d) (B : ExteriorFallbackMargins d)
    {m : ℕ} (h : exteriorFallback d m) : 3 ≤ m ∧ 2 ≤ dimension d m := by
  have hp : 0 < threshold s := by unfold threshold r; positivity
  have hm : threshold s < IdleLaw.mass s m := by linarith only [h.2.2.2, hp]
  constructor
  · by_contra! hn
    have hcast : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ (2 : ℕ) by omega)
    exact hm.not_ge ((mul_le_mul_of_nonneg_right hcast G.spacing_pos.le).trans B.price)
  · have hrate := d.allowed.2.2.2.2.1.1.le
    change 2 ≤ ⌊Real.exp (d.rate * IdleLaw.mass s m ^ 2)⌋₊
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    exact Real.le_exp_of_log_le <| B.rank.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le hm.le 2) hrate)

private def actualExteriorBlocks (G : StationaryContactData d) (B : ExteriorFallbackMargins d)
    (m : ℕ) (h : exteriorFallback d m) : BlockAt d m :=
  exteriorBlock G F (exterior_sizes G B h).1 (exterior_sizes G B h).2

private theorem actualExterior_read (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) {m : ℕ} (h : exteriorFallback d m)
    (i j : Fin (dimension d m) ⊕ (Unit ⊕ Unit)) :
    let T := actualExteriorBlocks (F := F) G B m h
    (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)).C
      (BlockAt.label T i) (BlockAt.label T j) = BlockAt.gate T i j := by
  dsimp only
  let T := actualExteriorBlocks (F := F) G B m h
  change (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)).C
      (BlockAt.label T i) (BlockAt.label T j) = BlockAt.gate T i j
  rw [GateBlocks.C_at_charge _ (BlockAt.valid T i) (BlockAt.valid T j)]
  change extendContact
    (BlockAt.label (if he : exteriorFallback d m then actualExteriorBlocks (F := F) G B m he
      else chosenBlock G A F m))
    (BlockAt.gate (if he : exteriorFallback d m then actualExteriorBlocks (F := F) G B m he
      else chosenBlock G A F m)) (BlockAt.label T i) (BlockAt.label T j) = _
  rw [dite_eq_left h]
  exact extendContact_active (BlockAt.label T) (BlockAt.gate T) i j

private theorem actualExterior_mono_active (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) (m : ℕ) (h : exteriorFallback d m) :
    ∃ j : Fin (dimension d m),
      (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)).C
        (0,0,PartnerPorts.mono m) (m,j.val,0) ≠ 0 := by
  have hs := exterior_sizes G B h
  let j : Fin (dimension d m) := ⟨0,by omega⟩
  refine ⟨j,?_⟩
  have hread := actualExterior_read (F := F) G A B h (.inr (.inl ())) (.inl j)
  change (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)).C
    (0,0,PartnerPorts.mono m) (m,j.val,0) =
      (exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2).M (.inr (.inl ())) (.inl j) at hread
  rw [hread, (exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2).selected]
  have hmass : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr h.1) G.spacing_pos
  have hz := mul_pos hmass hmass
  exact norm_pos_iff.mp (partnerFallbackMonopoleSlope_norm F hz).1

/-- The exterior replacement changes only the unused positive regimes beyond the crossing
interval and retains the canonical monopole exit. -/
def stationaryGatesWithExterior (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) : Gates F d :=
  stationaryGatesOfExterior G A (actualExteriorBlocks (F := F) G B) (actualExterior_mono_active G A B)

theorem stationaryGatesWithExterior_vacuum_unchanged (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) {m : ℕ} (h : ¬ exteriorFallback d m)
    (j : Fin (dimension d m)) (b : Address) :
    (stationaryGatesWithExterior (F := F) G A B).C b (m,j.val,0) =
      (stationaryGates G A F).C b (m,j.val,0) :=
  exteriorBlocks_unchanged_vacuum G A (actualExteriorBlocks (F := F) G B) h j b

private theorem stationaryGatesWithExterior_selected (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) {m : ℕ} (h : exteriorFallback d m)
    (i : Fin (dimension d m) ⊕ (Unit ⊕ Unit)) :
    let T := actualExteriorBlocks (F := F) G B m h
    (stationaryGatesWithExterior (F := F) G A B).C (BlockAt.label T i) (m,0,0) =
    match i with
    | .inl j => if j.val = 0 then
        (Real.sqrt (1 - Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ) else 0
    | .inr (.inl _) => monoSlope (s := s) F m
    | .inr (.inr _) => 0 := by
  have hs := exterior_sizes G B h
  have hread := actualExterior_read (F := F) G A B h i (.inl ⟨0,by omega⟩)
  change (stationaryGatesWithExterior (F := F) G A B).C
    (BlockAt.label (actualExteriorBlocks (F := F) G B m h) i) (m,0,0) =
      (exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2).M i
        (.inl ⟨0,by omega⟩) at hread
  have hsel := (exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2).selected i
  cases i with
  | inl j =>
    by_cases hj : j.val = 0
    · simpa only [ite_eq_left hj] using hread.trans (by simpa only [ite_eq_left hj] using hsel)
    · simpa only [ite_eq_right hj] using hread.trans (by simpa only [ite_eq_right hj] using hsel)
  | inr k => cases k <;> exact hread.trans hsel

/-- The selected exterior column in the original address type. The
same vacuum row and its literal monopole exhaust the entire column,
even though the other vacuum columns can use the second word. -/
theorem stationaryGatesWithExterior_selected_column (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d) {m : ℕ} (h : exteriorFallback d m) (b : Address) :
    (stationaryGatesWithExterior (F := F) G A B).C b (m,0,0) =
      if b = (m,0,0) then
        (Real.sqrt (1 - Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ)
      else if b = (0,0,PartnerPorts.mono m) then
        (Real.sqrt (Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ)
      else 0 := by
  have hs := exterior_sizes G B h
  let j : Fin (dimension d m) := ⟨0,by omega⟩
  let T := actualExteriorBlocks (F := F) G B m h
  let e : Fin (dimension d m) ⊕ (Unit ⊕ Unit) ↪ Address := BlockAt.label T
  have hj : e (.inl j) = (m,0,0) := rfl
  have ha : e (.inr (.inl ())) = (0,0,PartnerPorts.mono m) := rfl
  rw [← hj, ← ha]
  by_cases hb : acceptable d m b
  · by_cases he : b ∈ Set.range e
    · obtain ⟨i,rfl⟩ := he
      rw [hj]
      have hsel := stationaryGatesWithExterior_selected (F := F) G A B h i
      change (stationaryGatesWithExterior (F := F) G A B).C (e i) (m,0,0) = _ at hsel
      rw [hsel, ← hj]
      simp only [e.injective.eq_iff]
      rcases i with i | i | i
      · have hiff : i = j ↔ i.val = 0 := Fin.ext_iff
        simp [hiff]
      · cases i
        simp [monoSlope]
      · simp
    · have hbj : b ≠ e (.inl j) := fun he' => he ⟨_,he'.symm⟩
      have hba : b ≠ e (.inr (.inl ())) := fun he' => he ⟨_,he'.symm⟩
      change (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G B)).C b
        (BlockAt.label T (.inl j)) = _
      rw [GateBlocks.C_at_charge _ hb (BlockAt.valid T (.inl j))]
      change extendContact
        (BlockAt.label (if he : exteriorFallback d m then actualExteriorBlocks (F := F) G B m he
          else chosenBlock G A F m))
        (BlockAt.gate (if he : exteriorFallback d m then actualExteriorBlocks (F := F) G B m he
          else chosenBlock G A F m)) b (BlockAt.label T (.inl j)) = _
      rw [dite_eq_left h]
      let K : Matrix (Fin (dimension d m) ⊕ (Unit ⊕ Unit))
          (Fin (dimension d m) ⊕ (Unit ⊕ Unit)) ℂ := BlockAt.gate T
      change extendContact e K b (e (.inl j)) = _
      rw [extendContact_outside_left _ _ he]
      simp [hbj,hba]
  · have hz : (stationaryGatesWithExterior (F := F) G A B).C b (BlockAt.label T (.inl j)) = 0 := by
      by_contra hn
      exact hb ((stationaryGatesWithExterior (F := F) G A B).charge m _
        (BlockAt.valid T (.inl j)) b hn)
    have hbj : b ≠ e (.inl j) := fun he => hb (he.symm ▸ BlockAt.valid T (.inl j))
    have hba : b ≠ e (.inr (.inl ())) :=
      fun he => hb (he.symm ▸ BlockAt.valid T (.inr (.inl ())))
    change (stationaryGatesWithExterior (F := F) G A B).C b (e (.inl j)) = 0 at hz
    rw [hz, ite_eq_right hbj, ite_eq_right hba]

theorem stationaryGatesWithExterior_decay (G : StationaryContactData d) (A : Allocation d)
    (B : ExteriorFallbackMargins d)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖)
      atTop (𝓝 0)) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A B) m ^ n‖)
      atTop (𝓝 0) := by
  by_cases h : exteriorFallback d m
  · have hs := exterior_sizes G B h
    let M := exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2
    have hmatrix : visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A B) m =
        M.M.toBlocks₁₁ := by
      ext i j
      exact actualExterior_read (F := F) G A B h (.inl i) (.inl j)
    rw [hmatrix]
    exact M.decay
  · have hmatrix : visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A B) m =
        visitVacuumMatrix d (stationaryGates G A F) m := by
      ext i j
      exact stationaryGatesWithExterior_vacuum_unchanged G A B h j _
    rw [hmatrix]
    exact decay m hm

end QG.Scalar.Microscopic

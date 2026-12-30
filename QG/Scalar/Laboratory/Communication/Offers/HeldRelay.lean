import QG.Scalar.Laboratory.Communication.Offers.PressedRelay
import QG.Scalar.Laboratory.Communication.Offers.StageActions

/-! The held relay station is a spectator through partial landing and terminal gates. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private localGates_commute labExchange_local labExchange_spectator
  labPropagate_local from QG.Scalar.Laboratory.Controls.LabOccupationGate
open private pointerWord pointerCoefficient pointerWord_local pointerWord_spectator
  pointerCoefficient_congr pointer_sum from QG.Scalar.Laboratory.Controls.LabPointer
open private real_inner_skew from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private zeroOccupation_closed from QG.Scalar.Laboratory.Communication.Offers.GateSpectator
open private project_commute_of_selfAdjoint from QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory
open private slotStart slotEnd relay_windows_order start_le_end from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

section Ordinary

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}

omit [Fintype ι] in
private theorem occupation_commute_pressed (R : Rails ι) (hR : live R) (l : Lab.Letter)
    {T : Set ι} {F : (ι → ℕ) → ι → ℕ} (hDisjoint : Disjoint T (range (Function.uncurry R)))
    (hFixed : ∀ a i, i ∉ T → F a i = a i)
    (hLocal : ∀ a b, EqOn a b T → EqOn (F a) (F b) T) :
    Function.Commute F (pressed R l) := by
  apply localGates_commute hDisjoint hFixed (fun a _ h => QG.Scalar.Laboratory.labPressed_apply_off_rails R l a h) hLocal
  rintro a b h _ ⟨⟨t, k⟩, rfl⟩
  change pressed R l a (R t k) = pressed R l b (R t k)
  have hRail : a (R t k) = b (R t k) := h (mem_range_self (t,k))
  rw [QG.Scalar.Laboratory.labPressed_apply_rail R hR, QG.Scalar.Laboratory.labPressed_apply_rail R hR, hRail]

omit [Fintype ι] in
/-- Every gate certified on the ordinary columns commutes with pressing
a letter on rails disjoint from its actual occupation addresses. -/
theorem pressedWriter_does_commute (D : Ordinary A) (R : Rails ι) (hR : live R)
    (l : Lab.Letter) {m : Step ι} {U : Unitary x.H x.H}
    (hU : Canonical.Timing.does D U m) (hSlot : Disjoint (gateSlots m) (range (Function.uncurry R))) :
    Commute (unitaryOp U) (QG.Scalar.Laboratory.labPressedWriter D.toColumns R hR l).toContinuousLinearMap := by
  let P := QG.Scalar.Laboratory.labPressedWriter D.toColumns R hR l
  have hOnTotal (V : Unitary x.H x.H)
      (hV : ∀ a v, V (P (D.V a v)) = P (V (D.V a v))) :
      Commute (unitaryOp V) P.toContinuousLinearMap := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    exact hV a v
  have hPress (a : ι → ℕ) (v : D.rem.E) : P (D.V a v) = D.V (pressed R l a) v :=
    QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns R hR l a v
  cases m with
  | transfer I J =>
    let F (b : Bool) := exchangeOne (I b) (J b)
    have hf (b : Bool) : Function.Commute (F b) (pressed R l) :=
      occupation_commute_pressed R hR l
        (hSlot.mono_left fun _ h => mem_iUnion.mpr ⟨b, h⟩)
        (fun a _ h => labExchange_spectator (I b) (J b) a h) (labExchange_local (I b) (J b))
    have hAct (a : ι → ℕ) (v : D.rem.E) :
        U (D.V a v) = D.V (F true (F false a)) v := hU a v
    apply hOnTotal U
    intro a v
    rw [hPress, hAct, hAct, hPress, hf false a, hf true (F false a)]
  | copy J =>
    let F (b : Bool) := Canonical.Timing.propagate (J false b) (J true b)
    have hf (b : Bool) : Function.Commute (F b) (pressed R l) :=
      occupation_commute_pressed R hR l
        (hSlot.mono_left fun _ h => mem_iUnion.mpr ⟨b, h⟩)
        (fun a _ h => Canonical.Timing.propagate_spectator (a := a) _ (fun hm => h (mem_union_right _ hm)))
        (labPropagate_local (J false b) (J true b))
    have hAct (a : ι → ℕ) (v : D.rem.E) :
        U (D.V a v) = D.V (F true (F false a)) v := hU a v
    apply hOnTotal U
    intro a v
    rw [hPress, hAct, hAct, hPress, hf false a, hf true (F false a)]
  | detect b I J =>
    obtain ⟨V, rfl, hV⟩ := hU
    have hPart (j : Bool) : Commute (unitaryOp (V j)) P.toContinuousLinearMap := by
      apply hOnTotal (V j)
      intro a v
      have hDis : Disjoint (range (I j) ∪ range (J false j)) (range (Function.uncurry R)) :=
        hSlot.mono_left (fun _ h => mem_iUnion.mpr ⟨j, h⟩)
      have hWord (q : Fin 4 × Fin 4) :
          Function.Commute (pointerWord (I j) (J false j) q) (pressed R l) :=
        occupation_commute_pressed R hR l hDis (pointerWord_spectator (I j) (J false j) q)
          (pointerWord_local (I j) (J false j) q)
      have hCoeff (q : Fin 4 × Fin 4) :
          pointerCoefficient (b j) (I j) (pressed R l a) q = pointerCoefficient (b j) (I j) a q :=
        pointerCoefficient_congr (fun k => QG.Scalar.Laboratory.labPressed_apply_off_rails R l a
          (disjoint_left.mp hDis (mem_union_left _ (mem_range_self k))))
      rw [hPress, hV, hV, pointer_sum, pointer_sum]
      simp only [map_sum, map_smul, hPress, hCoeff, fun q => hWord q a]
    change Commute (unitaryOp (V true) * unitaryOp (V false)) P.toContinuousLinearMap
    exact (hPart true).mul_left (hPart false)

private theorem gatePart_same_on_segment {H : Hilbert} {B : ℝ → Op H} {a b : ℝ}
    (hab : a ≤ b) (hB : ∀ t ∈ Icc a b, (B t).adjoint = -B t)
    {F E : ℝ → H.E}
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (B t (F t)) t)
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (B t (E t)) t)
    (hStart : F a = E a) : F b = E b := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ _
  let d (t : ℝ) := F t - E t
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt d (B t (d t)) t := by
    simpa only [d, Pi.sub_def, map_sub] using (hF t ht).sub (hE t ht)
  have hN (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun u => ‖d u‖ ^ 2) 0 t := by
    have he : ⟪d t, B t (d t)⟫_ℝ = 0 := by
      rw [real_inner_eq_re_inner ℂ, real_inner_skew (hB t ht)]
    simpa only [he, mul_zero] using (hD t ht).norm_sq
  have h : ‖‖d b‖^2 - ‖d a‖^2‖ ≤ 0 * ‖b-a‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hN t ht).hasDerivWithinAt) (fun _ _ => by simp)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h.trans_eq (zero_mul _)) (norm_nonneg _)))
  change ‖F b - E b‖^2 = ‖F a - E a‖^2 at he
  rw [hStart, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (F b - E b)]))

variable {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}

/-- On a closed interval, active gates may be in any partial stage. If
their addresses avoid the retained rails, pressing intertwines the
evolution and every retained zero occupation is preserved. -/
theorem gatePart_pressed_spectator (C : Canonical.Timing.Circle D S ε y g slots)
    (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ j : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get j))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (R : Rails ι) (hR : live R) {a b : ℝ} (hab : a ≤ b)
    (hSlots : ∀ j : Fin g.length, Disjoint (gateSlots (g.get j)) (range (Function.uncurry R)) ∨
      ∀ u ∈ Icc a b, C.rate j u = 0) :
    (∀ l v, G b ((G a).symm (QG.Scalar.Laboratory.labPressedWriter D.toColumns R hR l (G a v))) =
      QG.Scalar.Laboratory.labPressedWriter D.toColumns R hR l (G b v)) ∧
    ∀ i ∈ range (Function.uncurry R), ∀ v,
      G a v ∈ zeroOccupation D.toColumns i → G b v ∈ zeroOccupation D.toColumns i := by
  let K (t : ℝ) : Op x.H := ∑ j, C.rate j t • C.K j
  let B (t : ℝ) : Op x.H := (-Complex.I) • K t
  have hSelf (u : ℝ) : IsSelfAdjoint (K u) := by
    unfold IsSelfAdjoint K
    simp only [star_sum, star_smul, star_trivial, fun j => (C.gates j).1.star_eq]
  have hSkew (u : ℝ) (_ : u ∈ Icc a b) : (B u).adjoint = -B u := by
    change star ((-Complex.I) • K u) = -((-Complex.I) • K u)
    simp [star_smul, Complex.conj_I, (hSelf u).star_eq]
  let Gu (v : x.H.E) := (G a).symm v
  constructor
  · intro l v
    let P : Op x.H := (QG.Scalar.Laboratory.labPressedWriter D.toColumns R hR l).toContinuousLinearMap
    have hComm (u : ℝ) (hu : u ∈ Icc a b) (z : x.H.E) : B u (P z) = P (B u z) := by
      simp only [B, K, sum_apply, smul_apply, ← Complex.coe_smul, map_smul, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rcases hSlots j with h | h
      · obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D S (g.get j) (hSep j)
        have hPK : Commute (C.K j) P := by
          rw [(hUse j).1, hK]
          exact ((Commute.one_left _).sub_left (pressedWriter_does_commute D R hR l hU h)).smul_left _
        exact congrArg (fun z : x.H.E => ((C.rate j u : ℝ) : ℂ) • z) (DFunLike.congr_fun hPK.eq z)
      · simp [h u hu]
    let z := Gu (P (G a v))
    have hDeriv (u : ℝ) (hu : u ∈ Icc a b) :
        HasDerivAt (fun t => P (G t v)) (B u (P (G u v))) u := by
      rw [hComm u hu]
      exact (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hG u v)
    have hStart : G a z = P (G a v) := (G a).apply_symm_apply _
    have hEq := gatePart_same_on_segment hab hSkew (fun u _ => hG u z) hDeriv hStart
    exact hEq
  · intro i hi v hv
    let P := zeroOccupation D.toColumns i
    let : CompleteSpace P := (zeroOccupation_closed D.toColumns i).completeSpace_coe
    have hGate (u : ℝ) (hu : u ∈ Icc a b) (j : Fin g.length) :
        MapsTo (C.rate j u • C.K j) P P := by
      intro z hz
      rcases hSlots j with h | h
      · obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D S (g.get j) (hSep j)
        rw [(hUse j).1, hK]
        change C.rate j u • ((Real.pi / 2) • (z - U z)) ∈ P
        rw [← Complex.coe_smul, ← Complex.coe_smul]
        exact P.smul_mem _ (P.smul_mem _ (P.sub_mem hz (zeroOccupation_does D
          (fun he => disjoint_left.mp h he hi) hU hz)))
      · simp [h u hu]
    have hK (u : ℝ) (hu : u ∈ Icc a b) : MapsTo (K u) P P := by
      intro z hz
      simp only [K, sum_apply]
      exact P.sum_mem fun j _ => hGate u hu j hz
    have hProjection (u : ℝ) (hu : u ∈ Icc a b) (z : x.H.E) :
        P.starProjection (B u z) = B u (P.starProjection z) := by
      change P.starProjection ((-Complex.I) • K u z) = (-Complex.I) • K u (P.starProjection z)
      rw [map_smul, project_commute_of_selfAdjoint P _ (hSelf u) (hK u hu)]
    have hProjected (u : ℝ) (hu : u ∈ Icc a b) :
        HasDerivAt (fun t => P.starProjection (G t v)) (B u (P.starProjection (G u v))) u := by
      rw [← hProjection u hu]
      exact (P.starProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hG u v)
    exact P.starProjection_eq_self_iff.mp
      (gatePart_same_on_segment hab hSkew hProjected (fun u _ => hG u v)
        (P.starProjection_eq_self_iff.mpr hv))

end Ordinary

section Long

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}

private theorem held_transfer_disjoint (I J R : Rails (StageIndex n))
    (hI : separate I R) (hJ : separate J R) :
    Disjoint (gateSlots (.transfer I J)) (range (Function.uncurry R)) := by
  apply disjoint_left.mpr
  intro i hi hr
  obtain ⟨b, h⟩ := mem_iUnion.mp hi
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact disjoint_left.mp hI ⟨(b,k), hk⟩ hr
  · exact disjoint_left.mp hJ ⟨(b,k), hk⟩ hr

private theorem held_port_disjoint (r : ℕ) (k : Use) :
    separate ((StageLayout.wiring n).port s k) (StageLayout.station r) :=
  StageLayout.rail_separate (by intro h; cases h)

private theorem held_writer_disjoint (r : ℕ) :
    Disjoint (range (fun k : Bool × Bool × Fin 4 =>
      (StageLayout.wiring n).memories s k.1 k.2.1 k.2.2))
      (range (Function.uncurry (StageLayout.station r))) :=
  (StageLayout.rail_writers_disjoint _ _).symm

private theorem held_write_disjoint (r : ℕ) (k : Bool) :
    Disjoint (gateSlots (mainWriteStep (StageLayout.wiring n) s k))
      (range (Function.uncurry (StageLayout.station r))) := by
  cases hc : s.coherent <;> cases k <;> simp only [mainWriteStep, hc, Bool.false_eq_true, ite_false, ite_true]
  · apply disjoint_left.mpr
    intro i hi hr
    obtain ⟨b, h⟩ := mem_iUnion.mp hi
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact disjoint_left.mp (held_port_disjoint (s := s) r .entry) ⟨(b,k), hk⟩ hr
    · exact disjoint_left.mp (held_writer_disjoint (s := s) r) ⟨(false,b,k), hk⟩ hr
  · apply disjoint_left.mpr
    intro i hi hr
    obtain ⟨b, h⟩ := mem_iUnion.mp hi
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact disjoint_left.mp (held_writer_disjoint (s := s) r) ⟨(false,b,k), hk⟩ hr
    · exact disjoint_left.mp (held_writer_disjoint (s := s) r) ⟨(true,b,k), hk⟩ hr
  · exact held_transfer_disjoint _ _ _ (held_port_disjoint r .entry) (held_port_disjoint r .first)
  · exact held_transfer_disjoint _ _ _ (held_port_disjoint r .first) (held_port_disjoint r .second)

variable (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))

/-- For the early delayed long program the last completed station stays
blank on the bare column and carries the pressed input letter at every
date from its completed relay cut to the end of the second read window. -/
theorem gatePart_pressed_early_hold (hLong : s.trial = .long)
    (he : s.early = true) (htf : s.through = false)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    (hUse : uses C (StageParity.drive D S))
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {a : ℝ} (ha : a ∈ Icc (longRelayCut s S n t (n/4))
      (terminal s S n .second + window S n)) (v : D.rem.E) (l : Lab.Letter) :
    (∀ i ∈ range (Function.uncurry (StageLayout.station (n := n) (n/4))),
      G (a/S) (D.V 0 v) ∈ zeroOccupation D.toColumns i) ∧
    G (a/S) (relayPressedWriter D 0 l (D.V 0 v)) =
      relayPressedWriter D (n/4) l (G (a/S) (D.V 0 v)) := by
  have hCount : completedRelayCount s n = n/4 := by simp [completedRelayCount, he, htf]
  have hStage : (StageLayout.wiring n).stage s = StageLayout.station n := by
    rw [StageLayout.station_last]
    simp only [StageLayout.wiring, StageLayout.stage, StageLayout.readRelay, hLong]
    rfl
  have hSlots (j : Fin (actions (StageLayout.wiring n) s n).length) :
      Disjoint (gateSlots ((actions (StageLayout.wiring n) s n).get j))
        (range (Function.uncurry (StageLayout.station (n := n) (n/4)))) ∨
        ∀ u ∈ Icc (longRelayCut s S n t (n/4) / S) (a/S), C.rate j u = 0 := by
    rcases main_slot_index_cases j with ⟨h, i, rfl⟩ | ⟨h, _⟩ | rfl | ⟨hw, k, rfl⟩
    · right
      intro u hu
      by_cases hi : i.val < n/4
      · apply circle_rate_zero C
        rw [longRelayIndex_command C h]
        right
        have hEnd : slotEnd (slot s S n (i.val+1)) ≤ longRelayCut s S n t (n/4) := by
          rw [longRelayCut, ite_eq_right (by omega)]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hEq | hLt
          · rw [show i.val + 1 = n/4 from hEq]
          · exact (relay_windows_order s hS hn hLt).le.trans
              (start_le_end (QG.Scalar.Laboratory.relay_interior s hS hn (by omega) (by omega)).1.le)
        exact hEnd.trans (by simpa [mul_comm] using (div_le_iff₀ hS).mp hu.1)
      · apply longRelay_rate_zero_through_read C h hS hn hd i (by omega)
        exact (by simpa [mul_comm] using (le_div_iff₀ hS).mp hu.2 : S*u ≤ a).trans ha.2
    · exact Trial.noConfusion (hLong.symm.trans h)
    · left
      rw [mainLandingIndex_action, hStage]
      exact held_transfer_disjoint _ _ _ (StageLayout.station_separate le_rfl (by omega) (by omega))
        (held_port_disjoint (s := s) _ .entry)
    · left
      rw [mainWriteIndex_action hw]
      exact held_write_disjoint _ _
  have hSep (j : Fin (actions (StageLayout.wiring n) s n).length) :=
    StageActions.main_separated s (List.get_mem (actions (StageLayout.wiring n) s n) j)
  obtain ⟨hBlank, hPress⟩ := gatePart_pressed_relay_cut C hLong hS hn hd ht hG hInit
    (n/4) hCount.ge v l
  obtain ⟨hMove, hZero⟩ := gatePart_pressed_spectator C hUse hSep hG _ (StageLayout.station_live (n/4))
    (div_le_div_of_nonneg_right ha.1 hS.le) hSlots
  constructor
  · intro i hi
    apply hZero i hi (D.V 0 v)
    rw [hBlank]
    exact column_mem_zeroOccupation D.toColumns rfl v
  · have h := hMove l (D.V 0 v)
    change G (a/S) ((G (longRelayCut s S n t (n/4)/S)).symm
      (relayPressedWriter D (n/4) l (G (longRelayCut s S n t (n/4)/S) (D.V 0 v)))) = _
      at h
    rw [hBlank, ← hPress, (G _).symm_apply_apply] at h
    exact h

/-- The original `LinkChecks` dates all have the same pressed comparison
column and its bare counterpart is blank on the read station. -/
theorem gatePart_pressed_link (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    (hUse : uses C (StageParity.drive D S))
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {r : ℕ} (hr : r ∈ Finset.range (n+1)) {a : ℝ}
    (ha : a ∈ relayLinkInterval s S n t r) (v : D.rem.E) (l : Lab.Letter) :
    (∀ i ∈ range (Function.uncurry (StageLayout.station (n := n) r)),
      G (a/S) (D.V 0 v) ∈ zeroOccupation D.toColumns i) ∧
    G (a/S) (relayPressedWriter D 0 l (D.V 0 v)) =
      relayPressedWriter D r l (G (a/S) (D.V 0 v)) := by
  by_cases hStop : r = completedRelayCount s n → a ≤ slotStart (delivery s S n)
  · obtain ⟨hBlank, hPress⟩ := gatePart_pressed_link_quiet C hLong hS hn hd ht hG hInit hr ha hStop v l
    refine ⟨fun i _ => ?_, hPress⟩
    rw [hBlank]
    exact column_mem_zeroOccupation D.toColumns rfl v
  · push Not at hStop
    obtain ⟨hrEq, hAfter⟩ := hStop
    have hne : r ≠ n := by
      intro h
      apply not_lt_of_ge _ hAfter
      exact ha.2.trans (min_le_left ..) |>.trans (by rw [ite_eq_left h])
    have he : s.early = true ∧ s.through = false := by
      by_contra! h
      exact hne (hrEq.trans (ite_eq_right (fun h' => h h'.1 h'.2)))
    have hr' : r = n/4 := by simpa [completedRelayCount, he.1, he.2] using hrEq
    subst r
    rw [hr'] at ha ⊢
    apply gatePart_pressed_early_hold C hLong he.1 he.2 hS hn hd hUse ht hG hInit _ v l
    refine ⟨ha.1, (ha.2.trans (min_le_right ..)).trans ?_⟩
    have := (link_bounds hS hn).1
    unfold window cell
    linarith

end Long

end QG.Scalar.Measurements.Laboratory

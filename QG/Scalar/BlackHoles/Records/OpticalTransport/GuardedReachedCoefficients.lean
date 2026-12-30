import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedPacketEvolution
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltForcing

/-! The finite reached coefficient chart uses the actual written inlet. -/

noncomputable section

set_option maxHeartbeats 1200000

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open private axisOccupation_at axisOccupation_change from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
open private contactLaunchTarget_involutive contactReadTarget_involutive from
  QG.Scalar.BlackHoles.Records.Histories.ContactFlightBlocks
open private flightPhase flightStay flightCross from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation
open private twice_guard_le from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltForcing

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type}
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}

namespace ReachedPacketLabel

theorem stock_le_total (z : ReachedPacketLabel t ι) (u : t.Port) (j : Fin (relays d R + 1)) :
    z.stock u j ≤ z.total := by
  have hj : z.stock u j ≤ ∑ j', z.stock u j' :=
    Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.zero_le (z.stock u i)) (Finset.mem_univ _)
  have hu : (∑ j', z.stock u j') ≤ ∑ u', ∑ j', z.stock u' j' :=
    Finset.single_le_sum (fun u' (_ : u' ∈ Finset.univ) =>
      Nat.zero_le (∑ j', z.stock u' j')) (Finset.mem_univ _)
  unfold total
  omega

theorem guide_le_total (z : ReachedPacketLabel t ι) (u : t.Port) :
    z.guideCount u + z.guideTail u ≤ z.total := by
  have hu : z.guideCount u + z.guideTail u ≤ ∑ v, (z.guideCount v + z.guideTail v) :=
    Finset.single_le_sum (fun v (_ : v ∈ Finset.univ) => Nat.zero_le (z.guideCount v + z.guideTail v))
      (Finset.mem_univ _)
  unfold total
  omega

theorem onRow_inlet (z : ReachedPacketLabel t ι) (u : t.Port) (k : ℕ) :
    (z.onRow u k).stock u 0 = k :=
  PortOccupations.write_here ..

theorem onRow_eq_of_inlet (z : ReachedPacketLabel t ι) (u : t.Port) (k : ℕ)
    (h : z.stock u 0 = k) : z.onRow u k = z := by
  have hr : z.stock.write u 0 k = z.stock := by
    funext v j
    by_cases h' : v = u ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h'
      rw [PortOccupations.write_here, h]
    · simp only [PortOccupations.write, ite_eq_right h']
  simp only [onRow, hr]

private theorem updatePacketOccupation_twice (a : ι →₀ ℕ) (i : ι) (n m : ℕ) :
    updatePacketOccupation (updatePacketOccupation a i n) i m = updatePacketOccupation a i m := by
  ext j
  by_cases h : j = i <;> simp [h]

private theorem update_guide_twice (a : t.Port → ℕ) (i : t.Port) (n : ℕ) :
    Function.update (Function.update a i n) i (a i) = a := by
  rw [Function.update_idem, Function.update_eq_self]

theorem launch_involutive {v : t.Port} {q : ℝ} {x : Realized c}
    (A : Opening x H L v q 1 δ) (i : ι) :
    Function.Involutive (fun z : ReachedPacketLabel t ι => z.launch A i) := by
  intro z
  let n := axisOccupation A.active (z.word i)
  let out := contactLaunchTarget A z.stock n
  have haxis : axisOccupation A.active (out.1 A.active) = out.1 := by
    dsimp only [out, contactLaunchTarget]
    split_ifs
    · simpa only [n, changeNumber, Function.update_self] using
        (axisOccupation_change A.active (z.word i) (z.stock v (Fin.last (relays d R)))).symm
    · change axisOccupation A.active (n A.active) = n
      simp only [n, axisOccupation_at]
  have he := contactLaunchTarget_involutive A z.stock n
  change contactLaunchTarget A out.2 out.1 = (n, z.stock) at he
  change { z.launch A i with
      word := updatePacketOccupation (updatePacketOccupation z.word i (out.1 A.active)) i
        ((contactLaunchTarget A out.2 (axisOccupation A.active
          (updatePacketOccupation z.word i (out.1 A.active) i))).1 A.active),
      stock := (contactLaunchTarget A out.2 (axisOccupation A.active
        (updatePacketOccupation z.word i (out.1 A.active) i))).2 } = z
  simp only [updatePacketOccupation_at, haxis, he, updatePacketOccupation_twice,
    n, axisOccupation_at, updatePacketOccupation_self]
  cases z
  rfl

theorem relay_involutive (u : t.Port) (j : Fin (relays d R)) :
    Function.Involutive (fun z : ReachedPacketLabel t ι => z.relay u j) := by
  intro z
  have h := relayHop_involutive u j z.stock
  cases z
  simp only [ReachedPacketLabel.relay, h]

theorem read_involutive {v : t.Port} {q : ℝ} {x : Realized c}
    (A : Opening x H L v q 4 δ) (i : ι) :
    Function.Involutive (fun z : ReachedPacketLabel t ι => z.read A i) := by
  intro z
  let n := axisOccupation A.active (z.word i)
  let out := contactReadTarget A n (z.guideCount v) z.digit (z.guideTail v)
  have haxis : axisOccupation A.active (out.1 A.active) = out.1 := by
    have hx (m : ℕ) : axisOccupation A.active (changeNumber n A.active m A.active) =
        changeNumber n A.active m := by
      simpa only [n, changeNumber, Function.update_self] using
        (axisOccupation_change A.active (z.word i) m).symm
    exact hx _
  have he := contactReadTarget_involutive A n (z.guideCount v) z.digit (z.guideTail v)
  change contactReadTarget A out.1 out.2.1 out.2.2 (z.guideTail v) =
    (n, z.guideCount v, z.digit) at he
  let out' := contactReadTarget A (axisOccupation A.active
    (updatePacketOccupation z.word i (out.1 A.active) i))
    (Function.update z.guideCount v out.2.1 v) out.2.2 (z.guideTail v)
  change { z with
    word := updatePacketOccupation (updatePacketOccupation z.word i (out.1 A.active)) i (out'.1 A.active)
    guideCount := Function.update (Function.update z.guideCount v out.2.1) v out'.2.1
    digit := out'.2.2 } = z
  have he' : out' = (n, z.guideCount v, z.digit) := by
    simpa only [out', updatePacketOccupation_at, haxis, Function.update_self] using he
  simp only [he', n, axisOccupation_at, updatePacketOccupation_twice,
    updatePacketOccupation_self, update_guide_twice]

end ReachedPacketLabel

/-- Bounded literal labels. The inlet stores the number actually written in
the selected retained row, so that every physical occupation is counted. -/
abbrev GuardedReachedLabel (t : Schedule F d R s₀) (ι : Type) (u : t.Port) (k cap : ℕ) :=
  {z : ReachedPacketLabel t ι // z.stock u 0 = k ∧ z.total ≤ cap}

private theorem reachedLabel_ext {v w : ReachedPacketLabel t ι}
    (hword : v.word = w.word) (hstock : v.stock = w.stock)
    (hcount : v.guideCount = w.guideCount) (htail : v.guideTail = w.guideTail)
    (hdigit : v.digit = w.digit) : v = w := by
  cases v
  cases w
  simp_all only

instance [Fintype ι] (u : t.Port) (k cap : ℕ) : Fintype (GuardedReachedLabel t ι u k cap) := by
  let J := Fin (cap + 1)
  let idx := fun z : GuardedReachedLabel t ι u k cap =>
    ((fun i => (⟨z.val.word i, Nat.lt_succ_of_le
      ((z.val.component_le_word i).trans (z.val.word_le_total.trans z.property.2))⟩ : J)),
      (fun v j => (⟨z.val.stock v j, Nat.lt_succ_of_le ((z.val.stock_le_total v j).trans z.property.2)⟩ : J)),
      (fun v => (⟨z.val.guideCount v, Nat.lt_succ_of_le
        ((Nat.le_add_right _ _).trans ((z.val.guide_le_total v).trans z.property.2))⟩ : J)),
      (fun v => (⟨z.val.guideTail v, Nat.lt_succ_of_le
        ((Nat.le_add_left _ _).trans ((z.val.guide_le_total v).trans z.property.2))⟩ : J)),
      z.val.digit)
  have hi : Function.Injective idx := by
    intro v w h
    apply Subtype.ext
    have hword : v.val.word = w.val.word := by
      ext i
      exact congrArg (fun p => (p.1 i).val) h
    have hstock : v.val.stock = w.val.stock := by
      funext u j
      exact congrArg (fun p => (p.2.1 u j).val) h
    have hcount : v.val.guideCount = w.val.guideCount := by
      funext u
      exact congrArg (fun p => (p.2.2.1 u).val) h
    have htail : v.val.guideTail = w.val.guideTail := by
      funext u
      exact congrArg (fun p => (p.2.2.2.1 u).val) h
    have hdigit : v.val.digit = w.val.digit := congrArg (fun p => p.2.2.2.2) h
    exact reachedLabel_ext hword hstock hcount htail hdigit
  letI := Finite.of_injective idx hi
  exact Fintype.ofFinite _

private theorem involutive_flightBlend_norm {K : Hilbert} (S : Unitary K K)
    (hS : Function.Involutive S) (τ : ℝ) (v : K.E) :
    ‖flightBlend τ v (S v)‖ = ‖v‖ := by
  let a := (1 / 2 : ℂ) • (v + S v)
  let b := (1 / 2 : ℂ) • (v - S v)
  have ha : S a = a := by simp only [a, map_smul, map_add, hS v, add_comm (S v) v]
  have hb : S b = -b := by
    simp only [b, map_smul, map_sub, hS v, ← smul_neg, neg_sub]
  have horth : ⟪a, b⟫_ℂ = 0 := by
    have hi := S.inner_map_map a b
    rw [ha, hb, inner_neg_right] at hi
    linear_combination (-1 / 2 : ℂ) * hi
  have hx : a + b = v := by
    dsimp only [a, b]
    rw [← smul_add, show v + S v + (v - S v) = v + v by abel,
      ← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hy : a - b = S v := by
    dsimp only [a, b]
    rw [← smul_sub, show v + S v - (v - S v) = S v + S v by abel,
      ← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hs : flightStay τ + flightCross τ = 1 := by unfold flightStay flightCross; ring
  have hc : flightStay τ - flightCross τ = flightPhase τ := by unfold flightStay flightCross; ring
  have hb' : flightBlend τ v (S v) = a + flightPhase τ • b := calc
    _ = flightBlend τ (a + b) (a - b) := by rw [hx, hy]
    _ = (flightStay τ + flightCross τ) • a + (flightStay τ - flightCross τ) • b := by
      simp only [flightBlend, smul_add, smul_sub, add_smul, sub_smul]
      abel
    _ = _ := by rw [hs, hc, one_smul]
  have hphase : ‖flightPhase τ‖ = 1 := QG.Scalar.Barriers.norm_cis _
  have hortho : ⟪a, flightPhase τ • b⟫_ℂ = 0 := by rw [inner_smul_right, horth, mul_zero]
  have hnorm : ‖flightPhase τ • b‖ = ‖b‖ := by rw [norm_smul, hphase, one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hb', pow_two, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a _ hortho,
    hnorm, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b horth, hx]

namespace ScheduledPacketMove

variable {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R}

theorem target_onRow (move : ScheduledPacketMove A u hR ι) (z : ReachedPacketLabel t ι) (k : ℕ) :
    (move.target z).onRow u k = move.target (z.onRow u k) := by
  cases move with
  | launch v hv q hq i => exact z.launch_onRow (A.launch v q hq) i hv k
  | rail v hv j q hq => exact z.relay_onRow hv j k
  | read v q hq i => exact z.read_onRow (A.read v q hq) i u k

theorem target_involutive (move : ScheduledPacketMove A u hR ι) :
    Function.Involutive move.target := by
  cases move with
  | launch v hv q hq i => exact ReachedPacketLabel.launch_involutive (A.launch v q hq) i
  | rail v hv j q hq => exact ReachedPacketLabel.relay_involutive v j
  | read v q hq i => exact ReachedPacketLabel.read_involutive (A.read v q hq) i

/-- The installed branch permutations act in precisely the same finite
written row at any selected date. -/
def guardedTarget [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ) :
    Equiv.Perm (GuardedReachedLabel t ι u k cap) :=
  Function.Involutive.toPerm (f := fun z =>
    ⟨move.target z.val, by
      have hrow := z.val.onRow_eq_of_inlet u k z.property.1
      have hout := (move.target_onRow z.val k).trans (congrArg move.target hrow)
      have htotal := move.target_row_total z.val k
      rw [hout, hrow] at htotal
      exact ⟨hout ▸ (move.target z.val).onRow_inlet u k, htotal.trans_le z.property.2⟩⟩)
    (fun z => Subtype.ext (move.target_involutive z.val))

/-- The exchange of finite labels is unitary in the coefficient Hilbert norm. -/
def guardedTargetUnitary [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ) :
    Unitary (Register (GuardedReachedLabel t ι u k cap)) (Register (GuardedReachedLabel t ι u k cap)) :=
  let b := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
  b.equiv b (move.guardedTarget k cap)

theorem guardedTargetUnitary_basis [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ)
    (z : GuardedReachedLabel t ι u k cap) :
    let b := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
    move.guardedTargetUnitary k cap (b z) = b (move.guardedTarget k cap z) :=
  OrthonormalBasis.equiv_apply_basis ..

theorem guardedTargetUnitary_involutive [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ) :
    Function.Involutive (move.guardedTargetUnitary k cap) := by
  let b := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
  let U := move.guardedTargetUnitary k cap
  have h : U.trans U = LinearIsometryEquiv.refl ℂ _ := by
    apply b.toBasis.ext_linearIsometryEquiv
    intro z
    change move.guardedTargetUnitary k cap (move.guardedTargetUnitary k cap (b z)) = b z
    rw [guardedTargetUnitary_basis, guardedTargetUnitary_basis]
    exact congrArg b (Subtype.ext (move.target_involutive z.val))
  exact fun z => DFunLike.congr_fun h z

/-- The written exchange is self-adjoint on the same coefficient register. -/
theorem guardedTargetUnitary_adjoint [Fintype ι] (move : ScheduledPacketMove A u hR ι)
    (k cap : ℕ) : (unitaryOp (move.guardedTargetUnitary k cap)).adjoint =
      unitaryOp (move.guardedTargetUnitary k cap) := by
  let U := move.guardedTargetUnitary k cap
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro z
  change U.symm z = U z
  apply U.injective
  rw [U.apply_symm_apply, move.guardedTargetUnitary_involutive k cap z]

/-- A partial flight rotation preserves the coefficient norm of every
coherent input in the guarded finite register. -/
def guardedRotation [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ) (τ : ℝ) :
    Op (Register (GuardedReachedLabel t ι u k cap)) :=
  flightStay τ • 1 + flightCross τ • (move.guardedTargetUnitary k cap).toContinuousLinearMap

theorem guardedRotation_norm [Fintype ι] (move : ScheduledPacketMove A u hR ι) (k cap : ℕ) (τ : ℝ)
    (v : (Register (GuardedReachedLabel t ι u k cap)).E) :
    ‖move.guardedRotation k cap τ v‖ = ‖v‖ :=
  involutive_flightBlend_norm _ (move.guardedTargetUnitary_involutive k cap) τ v

/-- Every finite sequence of comparison rotations is norm-preserving.
The input coefficients are propagated as a single vector. -/
def guardedRotationPath [Fintype ι] (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (k cap : ℕ) :
    Op (Register (GuardedReachedLabel t ι u k cap)) :=
  moves.foldr (fun move next => next.comp (move.guardedRotation k cap
    (flightPulseProgress (move.pulse pose hm) move.date))) 1

theorem guardedRotationPath_norm [Fintype ι] (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q)
    (moves : List (ScheduledPacketMove A u hR ι)) (k cap : ℕ)
    (v : (Register (GuardedReachedLabel t ι u k cap)).E) :
    ‖guardedRotationPath pose hm moves k cap v‖ = ‖v‖ := by
  induction moves generalizing v with
  | nil => simp only [guardedRotationPath, List.foldr_nil, one_apply_eq_self]
  | cons move rest ih =>
    change ‖guardedRotationPath pose hm rest k cap (move.guardedRotation k cap _ v)‖ = ‖v‖
    rw [ih, guardedRotation_norm]

/-- Synthesis intertwines the coefficient rotations and the reached-word
sum. The evaluator is only called on the guarded written labels. -/
theorem guardedRotationPath_rows [Fintype ι] {K : Hilbert}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (moves : List (ScheduledPacketMove A u hR ι))
    (k cap : ℕ) (row : (Register (GuardedReachedLabel t ι u k cap)).E →L[ℂ] K.E)
    (z : GuardedReachedLabel t ι u k cap) :
    let b := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
    let evaluate := fun w : ReachedPacketLabel t ι =>
      if h : w.stock u 0 = k ∧ w.total ≤ cap then row (b ⟨w, h⟩) else 0
    row (guardedRotationPath pose hm moves k cap (b z)) =
      coherentBlend pose hm moves evaluate z.val := by
  let b := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k cap) ℂ
  let evaluate := fun w : ReachedPacketLabel t ι =>
    if h : w.stock u 0 = k ∧ w.total ≤ cap then row (b ⟨w, h⟩) else 0
  change row (guardedRotationPath pose hm moves k cap (b z)) =
    coherentBlend pose hm moves evaluate z.val
  induction moves generalizing z with
  | nil =>
    simp only [guardedRotationPath, coherentBlend, List.foldr_nil, one_apply_eq_self,
      evaluate, dite_eq_left z.property]
  | cons move rest ih =>
    let τ := flightPulseProgress (move.pulse pose hm) move.date
    let W := guardedRotationPath pose hm rest k cap
    change row (W (move.guardedRotation k cap τ (b z))) =
      flightBlend τ (coherentBlend pose hm rest evaluate z.val)
        (coherentBlend pose hm rest evaluate (move.target z.val))
    have hg : move.guardedRotation k cap τ (b z) =
        flightBlend τ (b z) (b (move.guardedTarget k cap z)) := by
      change flightBlend τ (b z) (move.guardedTargetUnitary k cap (b z)) = _
      rw [guardedTargetUnitary_basis]
    rw [hg, flightBlend_map W, flightBlend_map row, ih z, ih (move.guardedTarget k cap z)]
    rfl

end ScheduledPacketMove

/-- At macroscopic scale the relay guard is inactive across the whole
reached chart, including at the two written stock slots. -/
theorem guardedReachedLabel_rail_live {u : t.Port} {k : ℕ}
    (hR : 2 ≤ R) (z : GuardedReachedLabel t ι u k (2 * guard d R))
    (v : t.Port) (j : Fin (relays d R)) :
    z.val.stock v j.castSucc ≤ ⌊R ^ 6⌋₊ ∧ z.val.stock v j.succ ≤ ⌊R ^ 6⌋₊ := by
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR
  have hp : (4 : ℝ) ≤ R ^ 5 := (by norm_num : (4 : ℝ) ≤ 2 ^ 5).trans
    (pow_le_pow_left₀ (by norm_num) hR _)
  have hp' : 4 * R ≤ R ^ 6 := calc
    _ ≤ R ^ 5 * R := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring
  have h : 2 * guard d R ≤ ⌊R ^ 6⌋₊ := Nat.le_floor ((twice_guard_le d hR₁).trans hp')
  exact ⟨(z.val.stock_le_total v j.castSucc).trans (z.property.2.trans h),
    (z.val.stock_le_total v j.succ).trans (z.property.2.trans h)⟩

end QG.Scalar.Records

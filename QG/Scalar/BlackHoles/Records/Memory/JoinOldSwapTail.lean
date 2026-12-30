import QG.Scalar.BlackHoles.Records.Memory.JoinCenteredOldTail
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountReceipt
import QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumWeight
import QG.Witness.MatrixEntries

/-! The receipt's joint count and transfer control the old digit tail. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open Canonical.RelayBank
open private numberProjection_atom from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountReceipt
open private columnGram_form occupiedProjection_form from QG.Scalar.BlackHoles.Records.Memory.JoinCenteredOldTail
open private loadCoeff_zero_schmidt from QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumWeight

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private def placedFieldColumn (E : Base x d R) (stock : E.internal.E) :
    Between x.H E.kit.H :=
  E.placed.toLinearIsometry.toContinuousLinearMap.comp
    (pairWith E.kit.split (E.extras.pair stock E.frame.initial))

private def placedStockColumn (E : Base x d R) (fieldVector : x.H.E) :
    Between E.internal E.kit.H :=
  E.placed.toLinearIsometry.toContinuousLinearMap.comp
    ((pairWith (swapLegs E.kit.split) fieldVector).comp (pairWith E.extras E.frame.initial))

private def placedOldMemory (V : Run Q r) (q : ℝ) (fieldVector : x.H.E) :
    Between (OldRegister Q.radiation) Q.base.kit.H :=
  (placedStockColumn Q.base fieldVector).comp
    ((pairWith V.line.system V.oldReceipt.vacuum).comp
      (V.oldReceipt.memory q).toContinuousLinearMap)

private def oldMemoryExcess (V : Run Q r) : Op V.line.guides :=
  1 - V.oldReceipt.guideCount.P (Set.Iic (V.oldReceipt.cap : ℝ))

private def placedOldExcess (V : Run Q r) : Op Q.base.kit.H :=
  placedGuideOperator V.line (oldMemoryExcess V)

private def oldDigitExcess (V : Run Q r) : Op (OldRegister Q.radiation) :=
  occupiedProjection (Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a))

private def jointOldCap (V : Run Q r) : Op Q.base.kit.H :=
  V.oldReceipt.jointCount.P (Set.Iic (V.oldReceipt.cap : ℝ))

private theorem zero_of_hasSum_map {H K : Hilbert} (T : Between H K) {u : ℕ → H.E} {v : H.E}
    (h : HasSum u v) (hz : ∀ i, T (u i) = 0) : T v = 0 := by
  have ht := h.mapL T
  simp only [hz] at ht
  exact ht.unique hasSum_zero

private theorem receiptColumns_total {H : Hilbert} {ι : Type} (F : Columns H ι) :
    Total (fun p : ι × F.rem.E => F.V p.1 p.2) := by
  rw [totalSpan]
  have he : Set.range (fun p : ι × F.rem.E => F.V p.1 p.2) = ⋃ i, Set.range (F.V i) := by
    ext a
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, v⟩, rfl⟩
      exact ⟨i, v, rfl⟩
    · rintro ⟨i, v, rfl⟩
      exact ⟨(i, v), rfl⟩
  rw [he]
  exact F.total

set_option maxHeartbeats 850000 in
private theorem recordedOccupation_sum (V : Run Q r) (a : OldString Q.radiation) :
    (∑ i : Fin V.oldReceipt.rank, ∑ j : OldIndex Q.radiation,
      if V.oldReceipt.recorded j = i then (a j).val else 0) = oldNumber Q.radiation a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

set_option maxHeartbeats 2000000 in
private theorem jointOldCap_placedOldMemory_ket (V : Run Q r) (q : ℝ) (fieldVector : x.H.E)
    (a : OldString Q.radiation) (ha : V.oldReceipt.cap < oldNumber Q.radiation a) :
    jointOldCap V (placedOldMemory V q fieldVector (ket a)) = 0 := by
  let D := V.oldReceipt
  let F := D.fieldList.frame q
  let M := D.memoryFrame.columns q
  let occ (i : Fin D.rank) := ∑ j : OldIndex Q.radiation,
    if D.recorded j = i then (a j).val else 0
  obtain ⟨v, _, hv⟩ := D.memoryCode q
  have hocc : D.cap < ∑ i, occ i := (recordedOccupation_sum V a).symm ▸ ha
  change jointOldCap V (placed Q.base fieldVector
    (V.line.system.pair (D.memory q (ket a)) D.vacuum) Q.base.frame.initial) = 0
  rw [hv a]
  let fresh := D.guides.freshFock.vacuum
  let stock := V.line.system.pair (D.guides.split.pair (M.V occ v) fresh) D.vacuum
  let J := jointOldCap V
  let f := (J.comp (placedFieldColumn Q.base stock))
  have hf : f = 0 := by
    apply onTotal (receiptColumns_total F)
    rintro ⟨n, u⟩
    rw [zero_apply]
    let frow := f.comp (F.V n).toContinuousLinearMap
    change frow u = 0
    apply zero_of_hasSum_map frow (D.fieldList.complete q u)
    intro l
    let field := F.V n (D.fieldList.complement q l u)
    let mrow := J.comp ((placedStockColumn Q.base field).comp
      ((pairWith V.line.system D.vacuum).comp
        ((pairWith D.guides.split fresh).comp (M.V occ).toContinuousLinearMap)))
    change mrow v = 0
    apply zero_of_hasSum_map mrow (D.memoryFrame.complete q v)
    intro k
    change D.jointCount.P (Set.Iic (D.cap : ℝ))
      (placed Q.base field (V.line.system.pair
        (D.guides.split.pair (M.V occ (D.memoryFrame.complement q k v)) fresh) D.vacuum)
        Q.base.frame.initial) = 0
    have hlarge : D.cap < (∑ i, n i) + (∑ i, occ i) + l + k := by omega
    have hnot : ¬ (((∑ i, n i) + (∑ i, occ i) + l + k : ℕ) : ℝ) ∈ Set.Iic (D.cap : ℝ) := by
      change ¬ (((∑ i, n i) + (∑ i, occ i) + l + k : ℕ) : ℝ) ≤ (D.cap : ℝ)
      exact not_le_of_gt (by exact_mod_cast hlarge)
    rw [D.countBoth q _ measurableSet_Iic n occ l k u v fresh D.vacuum Q.base.frame.initial,
      ite_eq_right hnot]
  change f fieldVector = 0
  rw [hf, zero_apply]

set_option maxHeartbeats 1250000 in
private theorem placedOldExcess_afterMemory (V : Run Q r) (q : ℝ) (fieldVector : x.H.E) :
    (placedOldExcess V).comp (placedOldMemory V q fieldVector) =
      (placedOldMemory V q fieldVector).comp (oldDigitExcess V) := by
  apply onTotal (ket_total (OldString Q.radiation))
  intro a
  let D := V.oldReceipt
  change placedGuideOperator V.line (oldMemoryExcess V)
      (placed Q.base fieldVector (V.line.system.pair (D.memory q (ket a)) D.vacuum)
        Q.base.frame.initial) = placedOldMemory V q fieldVector (oldDigitExcess V (ket a))
  rw [placedGuideOperator_apply]
  have hcap := numberProjection_atom D.guideCount (bound := D.cap) (D.occupations q a)
  change placed Q.base fieldVector
      (V.line.system.pair ((1 - D.guideCount.P (Set.Iic (D.cap : ℝ))) (D.memory q (ket a))) D.vacuum)
        Q.base.frame.initial = _
  rw [sub_apply, one_apply_eq_self, hcap]
  rw [show oldDigitExcess V (ket a) = _ from
    occupiedProjection_ket (Finset.univ.filter (fun b => D.cap < oldNumber Q.radiation b)) a]
  by_cases ha : D.cap < oldNumber Q.radiation a
  · have hmem : a ∈ Finset.univ.filter (fun b => D.cap < oldNumber Q.radiation b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [ite_eq_right (not_le_of_gt ha), sub_zero, ite_eq_left hmem]
    rfl
  · have hnmem : a ∉ Finset.univ.filter (fun b => D.cap < oldNumber Q.radiation b) :=
      fun hb => ha (Finset.mem_filter.mp hb).2
    rw [ite_eq_left (le_of_not_gt ha), sub_self, ite_eq_right hnmem, map_zero]
    change placedStockColumn Q.base fieldVector
      (pairWith V.line.system D.vacuum (0 : V.line.guides.E)) = 0
    rw [map_zero, map_zero]

set_option maxHeartbeats 1000000 in
private theorem jointOldCap_placedOldMemory_excess (V : Run Q r) (q : ℝ) (fieldVector : x.H.E) :
    (jointOldCap V).comp ((placedOldExcess V).comp (placedOldMemory V q fieldVector)) = 0 := by
  rw [placedOldExcess_afterMemory]
  apply onTotal (ket_total (OldString Q.radiation))
  intro a
  change jointOldCap V (placedOldMemory V q fieldVector (oldDigitExcess V (ket a))) = 0
  rw [show oldDigitExcess V (ket a) = _ from
    occupiedProjection_ket (Finset.univ.filter (fun b => V.oldReceipt.cap < oldNumber Q.radiation b)) a]
  by_cases ha : V.oldReceipt.cap < oldNumber Q.radiation a
  · have hm : a ∈ Finset.univ.filter (fun b => V.oldReceipt.cap < oldNumber Q.radiation b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [ite_eq_left hm]
    exact jointOldCap_placedOldMemory_ket V q fieldVector a ha
  · have hm : a ∉ Finset.univ.filter (fun b => V.oldReceipt.cap < oldNumber Q.radiation b) :=
      fun hb => ha (Finset.mem_filter.mp hb).2
    rw [ite_eq_right hm, map_zero, map_zero]

set_option maxHeartbeats 1300000 in
private theorem jointOldCap_afterExcess (V : Run Q r) (q : ℝ) (u : Q.load.H.E) :
    jointOldCap V (placedOldExcess V (V.oldReceipt.after q 0 u)) = 0 := by
  let T : Between Q.load.H Q.base.kit.H := (jointOldCap V).comp
    ((placedOldExcess V).comp (V.oldReceipt.after q 0).toContinuousLinearMap)
  have hT : T = 0 := by
    apply onTotal (pairTotal Q.load.split)
    rintro ⟨a, v⟩
    change jointOldCap V (placedOldExcess V (V.oldReceipt.after q 0 (Q.load.split.pair a v))) = 0
    rw [V.oldReceipt.afterAction, sub_zero]
    let w := x.J (Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt q 0 v))
    let L := (jointOldCap V).comp ((placedOldExcess V).comp (placedOldMemory V q w))
    change L (V.inverse.oldInput a) = 0
    rw [show L = 0 from jointOldCap_placedOldMemory_excess V q w, zero_apply]
  change T u = 0
  rw [hT, zero_apply]

set_option maxHeartbeats 1150000 in
private theorem placedOldExcess_before (V : Run Q r) (q : ℝ) (u : Q.load.H.E) :
    placedOldExcess V (V.oldReceipt.before q 0 u) = 0 := by
  let T : Between Q.load.H Q.base.kit.H :=
    (placedOldExcess V).comp (V.oldReceipt.before q 0).toContinuousLinearMap
  have hT : T = 0 := by
    apply onTotal (pairTotal Q.load.split)
    rintro ⟨a, v⟩
    change placedOldExcess V (V.oldReceipt.before q 0 (Q.load.split.pair a v)) = 0
    rw [V.oldReceipt.beforeAction, Q.base.supply, V.oldReceipt.stock]
    let z : OldString Q.radiation := fun j => ⟨0, Q.tape.positive j.val⟩
    have hz : oldNumber Q.radiation z = 0 := by simp [oldNumber, z]
    have hcap := numberProjection_atom V.oldReceipt.guideCount (bound := V.oldReceipt.cap)
      (V.oldReceipt.occupations (loadTime R) z)
    rw [hz, ite_eq_left (Nat.zero_le _)] at hcap
    let w := x.J (Q.load.frame.divide.pair
      (V.oldReceipt.oldPrice.bounded (forward 1 (q - 0 - loadTime R)) (Q.load.O a))
      (V.commands.row.bodyAt q 0 v))
    change placedGuideOperator V.line (oldMemoryExcess V)
      (placed Q.base w (V.line.system.pair (V.oldReceipt.memory (loadTime R) (ket z))
        V.oldReceipt.vacuum) Q.base.frame.initial) = 0
    rw [placedGuideOperator_apply, oldMemoryExcess, sub_apply, one_apply_eq_self, hcap, sub_self]
    change placedStockColumn Q.base w (pairWith V.line.system V.oldReceipt.vacuum 0) = 0
    rw [map_zero, map_zero]
  change T u = 0
  rw [hT, zero_apply]

private theorem receiptLeft_mul {A B H : Hilbert} (J : Split A B H) (S T : Op A) :
    J.left.pull (S * T) = J.left.pull S * J.left.pull T := by
  apply onTotal (pairTotal J)
  rintro ⟨u, v⟩
  simp only [J.first, mul_apply_eq_comp]

private theorem receiptPull_mul {H : Hilbert} (U : Unitary H H) (S T : Op H) :
    pullOp U (S * T) = pullOp U S * pullOp U T := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (S (T (U v))) = U.symm (S (U (U.symm (T (U v)))))
  rw [U.apply_symm_apply]

private theorem receiptUnitary_adjoint {H : Hilbert} (U : Unitary H H) :
    (unitaryOp U).adjoint = unitaryOp U.symm := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  change ⟪U.symm v, u⟫_ℂ = ⟪v, U u⟫_ℂ
  rw [← U.inner_map_map (U.symm v) u, U.apply_symm_apply]

private theorem receiptPull_adjoint {H : Hilbert} (U : Unitary H H) (T : Op H) :
    (pullOp U T).adjoint = pullOp U T.adjoint := by
  rw [pullOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul]
  simp only [pullOp, ContinuousLinearMap.star_eq_adjoint, receiptUnitary_adjoint,
    LinearIsometryEquiv.symm_symm, mul_assoc]

set_option maxHeartbeats 900000 in
private theorem placedOldExcess_adjoint (V : Run Q r) :
    (placedOldExcess V).adjoint = placedOldExcess V := by
  have hp := (V.oldReceipt.guideCount.symm (Set.Iic (V.oldReceipt.cap : ℝ)) measurableSet_Iic).adjoint_eq
  have he : (oldMemoryExcess V).adjoint = oldMemoryExcess V := by
    rw [oldMemoryExcess, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one,
      ContinuousLinearMap.star_eq_adjoint, hp]
  simp only [placedOldExcess, placedGuideOperator, receiptPull_adjoint, ← pullAdjoint, he]

set_option maxHeartbeats 850000 in
private theorem placedOldExcess_mul (V : Run Q r) :
    placedOldExcess V * placedOldExcess V = placedOldExcess V := by
  let P := V.oldReceipt.guideCount.P (Set.Iic (V.oldReceipt.cap : ℝ))
  have hp : P * P = P := by
    let S := Set.Iic (V.oldReceipt.cap : ℝ)
    change V.oldReceipt.guideCount.P S * V.oldReceipt.guideCount.P S = V.oldReceipt.guideCount.P S
    simpa only [Set.inter_self] using
      (V.oldReceipt.guideCount.inter S S measurableSet_Iic measurableSet_Iic).symm
  have ho : oldMemoryExcess V * oldMemoryExcess V = oldMemoryExcess V := by
    change (1 - P) * (1 - P) = 1 - P
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  let J := swapLegs Q.base.kit.split
  change pullOp Q.base.placed.symm (J.left.pull (Q.base.extras.left.pull
    (V.line.system.left.pull (oldMemoryExcess V)))) * _ = _
  rw [placedOldExcess, placedGuideOperator]
  change pullOp Q.base.placed.symm (J.left.pull (Q.base.extras.left.pull
    (V.line.system.left.pull (oldMemoryExcess V)))) *
    pullOp Q.base.placed.symm (J.left.pull (Q.base.extras.left.pull
      (V.line.system.left.pull (oldMemoryExcess V)))) = _
  rw [← receiptPull_mul, ← receiptLeft_mul, ← receiptLeft_mul, ← receiptLeft_mul, ho]
  rfl

private theorem placedOldExcess_norm_sq (V : Run Q r) (u : Q.base.kit.H.E) :
    (⟪u, placedOldExcess V u⟫_ℂ).re = ‖placedOldExcess V u‖ ^ 2 := by
  calc
    _ = (⟪placedOldExcess V u, placedOldExcess V u⟫_ℂ).re := by
      rw [← ContinuousLinearMap.adjoint_inner_right, placedOldExcess_adjoint, ← mul_apply_eq_comp,
        placedOldExcess_mul]
    _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) (placedOldExcess V u)).symm

set_option maxHeartbeats 950000 in
private theorem placedOldExcess_transfer (V : Run Q r) (u : Q.load.H.E) (hu : ‖u‖ ≤ 1) :
    ‖placedOldExcess V (V.oldReceipt.after V.commands.guides.first 0 u)‖ ≤ δ := by
  let q := V.commands.guides.first
  let before := V.oldReceipt.before q 0 u
  let after := V.oldReceipt.after q 0 u
  let P := placedOldExcess V
  let y := P after
  let U := V.oldReceipt.swap q
  have hj : jointOldCap V y = 0 := jointOldCap_afterExcess V q u
  have hfix : U y = y := by
    have hov := V.oldReceipt.overflow q y
    change U ((1 - jointOldCap V) y) = (1 - jointOldCap V) y at hov
    simpa only [sub_apply, one_apply_eq_self, hj, sub_zero] using hov
  have horth : ⟪y, U before⟫_ℂ = 0 := by
    rw [← hfix, U.inner_map_map]
    change ⟪P after, before⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, placedOldExcess_adjoint,
      show P before = 0 from placedOldExcess_before V q u, inner_zero_right]
  have herror : ‖U before - after‖ ≤ δ := by
    have hq : q ∈ Set.Icc V.commands.guides.first V.commands.guides.last :=
      ⟨le_rfl, V.commands.guides.inside.le⟩
    have hwidth : 0 ≤ width R := Real.rpow_nonneg ((zero_lt_one.trans A.floor).trans_le h).le _
    have hzero : (0 : ℝ) ∈ Set.Icc (-width R) (width R) := ⟨neg_nonpos.mpr hwidth, hwidth⟩
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (V.oldReceipt.transfer q hq 0 hzero u hu)
  have hinner : ⟪y, after⟫_ℂ = ⟪y, y⟫_ℂ := by
    change ⟪P after, after⟫_ℂ = ⟪P after, P after⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left P after (P after), placedOldExcess_adjoint,
      ← mul_apply_eq_comp, placedOldExcess_mul]
  have hbound : ‖y‖ ^ 2 ≤ ‖y‖ * δ := by
    calc
      ‖y‖ ^ 2 = ‖⟪y, y⟫_ℂ‖ :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) y).trans (inner_self_re_eq_norm y)
      _ = ‖⟪y, U before - after⟫_ℂ‖ := by rw [inner_sub_right, horth, zero_sub, norm_neg, hinner]
      _ ≤ ‖y‖ * ‖U before - after‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * δ := mul_le_mul_of_nonneg_left herror (norm_nonneg _)
  change ‖y‖ ≤ δ
  by_cases hy : ‖y‖ = 0
  · rw [hy]
    exact (norm_nonneg _).trans herror
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hbound) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))

private def receiptAfterField (V : Run Q r) (q : ℝ) (v : (Dits Q.load.rem).E) : x.H.E :=
  x.J (Q.load.frame.divide.pair V.oldReceipt.empty (V.commands.row.bodyAt q 0 v))

set_option maxHeartbeats 1300000 in
private theorem placedOldMemory_inner (V : Run Q r) (q : ℝ) (v w : (Dits Q.load.rem).E)
    (l : Fin Q.load.old) (a b : (OldRegister Q.radiation).E) :
    ⟪placedOldMemory V q (receiptAfterField V q v) a,
      placedOldMemory V q (receiptAfterField V q w) b⟫_ℂ = ⟪v, w⟫_ℂ * ⟪a, b⟫_ℂ := by
  let D := V.oldReceipt
  let f := receiptAfterField V q
  let z := V.inverse.oldInput (ket l)
  let s := ⟪f v, f w⟫_ℂ * ⟪D.vacuum, D.vacuum⟫_ℂ *
    ⟪Q.base.frame.initial, Q.base.frame.initial⟫_ℂ
  have hp (a b : (OldRegister Q.radiation).E) :
      ⟪placedOldMemory V q (f v) a, placedOldMemory V q (f w) b⟫_ℂ = s * ⟪a, b⟫_ℂ := by
    change ⟪placed Q.base (f v) (V.line.system.pair (D.memory q a) D.vacuum) Q.base.frame.initial,
      placed Q.base (f w) (V.line.system.pair (D.memory q b) D.vacuum) Q.base.frame.initial⟫_ℂ = _
    rw [placed, placed, Q.base.placed.inner_map_map, Q.base.kit.split.inner, Q.base.extras.inner,
      V.line.system.inner, (D.memory q).inner_map_map]
    dsimp only [s]
    ring
  have ha (u : (Dits Q.load.rem).E) :
      D.after q 0 (Q.load.split.pair (ket l) u) = placedOldMemory V q (f u) z := by
    rw [D.afterAction, sub_zero]
    rfl
  have hz : ⟪z, z⟫_ℂ = 1 := by
    dsimp only [z]
    rw [V.inverse.oldInput.inner_map_map, ket_inner, ite_eq_left rfl]
  have hs := hp z z
  rw [← ha, ← ha, (D.after q 0).inner_map_map, Q.load.split.inner,
    ket_inner, ite_eq_left rfl, one_mul, hz, mul_one] at hs
  exact (hp a b).trans (congrArg (fun t : ℂ => t * ⟪a, b⟫_ℂ) hs.symm)

set_option maxHeartbeats 950000 in
private theorem placedOldExcess_after_entry (V : Run Q r) (q : ℝ) (l k : Fin Q.load.old)
    (u v : (Dits Q.load.rem).E) :
    ⟪V.oldReceipt.after q 0 (Q.load.split.pair (ket l) u),
      placedOldExcess V (V.oldReceipt.after q 0 (Q.load.split.pair (ket k) v))⟫_ℂ =
      ⟪u, v⟫_ℂ * ⟪V.inverse.oldInput (ket l), oldDigitExcess V (V.inverse.oldInput (ket k))⟫_ℂ := by
  rw [V.oldReceipt.afterAction, V.oldReceipt.afterAction, sub_zero]
  let F := receiptAfterField V q
  let a := V.inverse.oldInput (ket l)
  let b := V.inverse.oldInput (ket k)
  let T := (placedOldExcess V).comp (placedOldMemory V q (F v))
  change ⟪placedOldMemory V q (F u) a, T b⟫_ℂ = _
  rw [show T = (placedOldMemory V q (F v)).comp (oldDigitExcess V) from
    placedOldExcess_afterMemory V q (F v)]
  exact placedOldMemory_inner V q u v l a (oldDigitExcess V b)

set_option maxHeartbeats 1400000 in
private theorem placedOldExcess_load_eq_admitted (V : Run Q r) (q : ℝ) (v : Letters.E) :
    ‖placedOldExcess V (V.oldReceipt.after q 0 (Q.load.ψ v))‖ ^ 2 =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
        ‖(admittedOldDigitVector V v j).ofLp a‖ ^ 2 := by
  let A := (V.oldReceipt.after q 0).toContinuousLinearMap
  let P := placedOldExcess V
  let s := fun l : Fin Q.load.old => schmidtSlice Q.load.split (Q.load.ψ v) (ket l)
  let u := fun l : Fin Q.load.old => Q.load.split.pair (ket l) (s l)
  have hsum : Q.load.ψ v = ∑ l, u l :=
    schmidtSlice_reconstruct Q.load.split (EuclideanSpace.basisFun (Fin Q.load.old) ℂ) (Q.load.ψ v)
  have hentry (l k : Fin Q.load.old) :
      ⟪A (u l), P (A (u k))⟫_ℂ =
        (∑ j, Q.load.coeff v k j 0 * conj (Q.load.coeff v l j 0)) *
          ⟪V.inverse.oldInput (ket l), oldDigitExcess V (V.inverse.oldInput (ket k))⟫_ℂ := by
    change ⟪V.oldReceipt.after q 0 (Q.load.split.pair (ket l) (s l)),
      placedOldExcess V (V.oldReceipt.after q 0 (Q.load.split.pair (ket k) (s k)))⟫_ℂ = _
    rw [placedOldExcess_after_entry]
    congr 1
    rw [← Q.load.W.inner_map_map]
    rw [← (EuclideanSpace.basisFun (Fin (D d R Q.start)) ℂ).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [loadCoeff_zero_schmidt, loadCoeff_zero_schmidt]
    change ⟪Q.load.W (s l), ket j⟫_ℂ * ⟪ket j, Q.load.W (s k)⟫_ℂ =
      ⟪ket j, Q.load.W (s k)⟫_ℂ * conj ⟪ket j, Q.load.W (s l)⟫_ℂ
    rw [← inner_conj_symm (Q.load.W (s l)) (ket j), mul_comm]
  rw [← placedOldExcess_norm_sq]
  change (⟪A (Q.load.ψ v), P (A (Q.load.ψ v))⟫_ℂ).re = _
  rw [hsum, map_sum, map_sum, sum_inner]
  simp only [inner_sum, hentry]
  rw [columnGram_form (oldDigitExcess V) (fun l => V.inverse.oldInput (ket l))
    (fun j l => Q.load.coeff v l j 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (⟪admittedOldDigitVector V v j, oldDigitExcess V (admittedOldDigitVector V v j)⟫_ℂ).re = _
  exact occupiedProjection_form _ _

set_option maxHeartbeats 850000 in
/-- The receipt transfer bounds complete admitted old-count rejection for each
unit-ball input, in the installed body grid and old-digit coordinates. -/
theorem admittedOld_countExcess_le_of_receipt (V : Run Q r) (v : Letters.E) (hv : ‖v‖ ≤ 1) :
    ∑ j, ∑ a ∈ Finset.univ.filter (fun a => V.oldReceipt.cap < oldNumber Q.radiation a),
      ‖(admittedOldDigitVector V v j).ofLp a‖ ^ 2 ≤ δ ^ 2 := by
  have hnorm := placedOldExcess_transfer V (Q.load.ψ v) (by simpa only [Q.load.ψ.norm_map] using hv)
  rw [← placedOldExcess_load_eq_admitted V V.commands.guides.first v]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm _

set_option maxHeartbeats 1100000 in
/-- The same-run old receipt pays the complete centered full-old count effect
for every logical density, with the squared transfer error. -/
theorem centeredFullOldCountExcess_le_of_receipt (V : Run Q r)
    (π : Path Q.timing) (ρ : State Letters) :
    (ρ.read (V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
      (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ δ ^ 2 := by
  let T := V.inverse.read 0 (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
    (occupations Q.radiation.old V.oldReceipt.cap))
  have hform (v : Letters.E) : (⟪v, T v⟫_ℂ).re ≤ δ ^ 2 * ‖v‖ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv]
    let w := NormedSpace.normalize v
    have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hv
    have hmean : (⟪w, T w⟫_ℂ).re ≤ δ ^ 2 := by
      dsimp only [T]
      rw [centeredFullOldCountExcess_eq_admitted V π w]
      exact admittedOld_countExcess_le_of_receipt V w hw.le
    have hvw : (‖v‖ : ℂ) • w = v := by
      rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
    calc
      _ = ‖v‖ ^ 2 * (⟪w, T w⟫_ℂ).re := by
        conv_lhs => rw [← hvw]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq (mul_comm _ _)
  exact hasSum_le (fun j => hform (ρ.vec j)) (Complex.hasSum_re (readSum ρ T))
    (by simpa only [mul_one] using ρ.trace_one.mul_left (δ ^ 2))

end QG.Scalar.Records

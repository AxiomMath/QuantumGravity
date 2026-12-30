import QG.Scalar.Measurements.Stations.Readout.StationPairUnit
import QG.Scalar.Measurements.Stations.Recovery.StationBandTag
import QG.Scalar.Measurements.Stations.Writing.StationPowerSupply

/-! A waited pair unit preserves tests and commutes with reader programs in disjoint bands. -/

noncomputable section
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Canonical
open QG.Canonical.StationRows
open private stationField_total from QG.Scalar.Measurements.Stations.Writing.StationFlagTests

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {k : Scale N} {Slot : Type}

local notation "Row[" A "]" => StationRows.Group k (Layout.rows A)
local notation "Tags[" A "]" => StationBatteryTag (Layout.Ports A) (Layout.Keys A) Row[A] Slot
local notation "cols[" A "]" => stationEquipmentColumns (Layout.Ports A) (Layout.Keys A) Row[A] Slot
local notation "basis[" A "]" => stationEquipmentBasis (Layout.Ports A) (Layout.Keys A) Row[A] Slot
local notation "lab[" x "," A "," D "," hL "]" =>
  stationBatteryApparatus (ι := Layout.Ports A) x D (stationReaderFlagKey A) hL

private def stationPairWait_change (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (p : Tags[A]) : Tags[A] :=
  (stationPairChange A Q j a p.1,p.2)

private theorem stationPairWait_number_other (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (p : Tags[A]) (i : A.Ports) (hi : i.2.1 ≠ j) :
    (stationPairWait_change A Q j a p).1.1 i = p.1.1 i := by
  change (stationPairChange A Q j a p.1).1 i = _
  rw [stationPairChange_number, dite_eq_right (fun h => hi h.1)]

private theorem stationPairWait_flag_other (A : Layout k) (Q : Mask) (j : Fin k.s)
    (a : StationPairLabel A Q) (p : Tags[A]) (i : A.Keys) (hi : i.1 ≠ j) :
    (stationPairWait_change A Q j a p).1.2 i = p.1.2 i := by
  obtain ⟨l,flag⟩ := i
  cases flag with
  | none => exact stationPairChange_none A Q j a p.1 l
  | some flag =>
    obtain ⟨d,r⟩ := flag
    change (stationPairChange A Q j a p.1).2 (l,some (d,r)) = _
    rw [stationPairChange_flag, dite_eq_right (fun h => hi h.1)]

variable [Fintype Slot]

private theorem stationPairWait_basis {c : Constants} (x : Realized c) (A : Layout k) (Q : Mask)
    (D : StationBatteryData Row[A] Slot) {L : ℝ} (hL : 0 < L)
    (F : StationColumnFactor cols[A] (stationPairIndex A Q)) (j : Fin k.s)
    (a b : StationPairLabel A Q) (t : ℝ) (p : Tags[A]) :
    let q := stationPairWait_change A Q j a p
    let energy := stationEquipmentLevel (ι := A.Ports) D (stationReaderFlagKey A)
    pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t) (F.split.left.pull (stationPairUnit j a b))
      (basis[A] p) =
      if stationPairPart A Q p.1 j = b then
        cis (t * (energy q - energy p) / L) • basis[A] q else 0 := by
  intro q energy
  let W := Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t
  let Y := F.split.left.pull (stationPairUnit j a b)
  have hW (p : Tags[A]) : W (basis[A] p) = cis (-t * energy p / L) • basis[A] p :=
    stationEquipmentSpectrum_wait c D (stationReaderFlagKey A) L t p
  have hY : Y (basis[A] p) = if stationPairPart A Q p.1 j = b then basis[A] q else 0 := by
    let : DecidableEq (Row[A]) := Classical.decEq _
    have h := stationPairUnit_column F j a b p.1 (ket p.2)
    change Y (cols[A].V p.1 (ket p.2)) =
      (if stationPairPart A Q p.1 j = b then cols[A].V q.1 (ket q.2) else 0) at h
    rwa [stationEquipmentColumns_ket, stationEquipmentColumns_ket] at h
  change W.symm (Y (W (basis[A] p))) = _
  apply W.symm_apply_eq.mpr
  rw [hW, map_smul, hY]
  by_cases h : stationPairPart A Q p.1 j = b
  · rw [ite_eq_left h, ite_eq_left h, map_smul, hW, smul_smul]
    have hPhase : cis (t * (energy q - energy p) / L) * cis (-t * energy q / L) =
        cis (-t * energy p / L) := by
      rw [cis, cis, ← Complex.exp_add, cis]
      congr 1
      push_cast
      ring
    rw [hPhase]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero]

theorem stationPairWait_tag {c : Constants} (x : Realized c) (A : Layout k) (Q : Mask)
    (D : StationBatteryData Row[A] Slot) {L : ℝ} (hL : 0 < L)
    (F : StationColumnFactor cols[A] (stationPairIndex A Q)) (j : Fin k.s)
    (a b : StationPairLabel A Q) (t : ℝ) (p : Tags[A] → Prop)
    (hp : ∀ u v, (∀ i, i.2.1 ≠ j → u.1.1 i = v.1.1 i) →
      (∀ i, i.1 ≠ j → u.1.2 i = v.1.2 i) →
      (∀ i, i.1 ≠ j → u.2 i = v.2 i) → (p u ↔ p v)) :
    Commute (stationTagTest p) (pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t)
      (F.split.left.pull (stationPairUnit j a b))) := by
  let Y := pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t) (F.split.left.pull (stationPairUnit j a b))
  show stationTagTest p * Y = Y * stationTagTest p
  apply onTotal (basisTotal (basis[A]))
  intro v
  let q := stationPairWait_change A Q j a v
  have hSame : p q ↔ p v :=
    hp q v (stationPairWait_number_other A Q j a v) (stationPairWait_flag_other A Q j a v)
      (fun _ _ => rfl)
  have hY : Y (basis[A] v) = if stationPairPart A Q v.1 j = b then
      cis (t * (stationEquipmentLevel D (stationReaderFlagKey A) q -
        stationEquipmentLevel D (stationReaderFlagKey A) v) / L) • basis[A] q else 0 :=
    stationPairWait_basis x A Q D hL F j a b t v
  change stationTagTest p (Y (basis[A] v)) = Y (stationTagTest p (basis[A] v))
  rw [stationTagTest_apply, hY]
  by_cases hPair : stationPairPart A Q v.1 j = b
  · rw [ite_eq_left hPair, map_smul, stationTagTest_apply]
    by_cases h : p v
    · rw [ite_eq_left h, ite_eq_left (hSame.mpr h), hY, ite_eq_left hPair]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hSame.mp h')), map_zero, smul_zero]
  · rw [ite_eq_right hPair, map_zero]
    split
    · rw [hY, ite_eq_right hPair]
    · rw [map_zero]

theorem stationPairWait_program {c : Constants} {x : Realized c} {w : Field x}
    (A : Layout k) (Q : Mask) {D : StationBatteryData Row[A] Slot} {L : ℝ} {hL : 0 < L}
    (F : StationColumnFactor cols[A] (stationPairIndex A Q)) (j : Fin k.s)
    (a b : StationPairLabel A Q) (t : ℝ) {i : Row[A]} (hi : i.1 ≠ j)
    {T : OscFrame w A.Ports} {cap : ℕ}
    (X : StationBatteryExchange x D (stationReaderFlagKey A) hL T (A.group i) i cap)
    (out : Slot) (u s : ℝ) :
    Commute (pullOp (stationCopyBattery (lab[x,A,D,hL]) L u s) (X.program out))
      ((lab[x,A,D,hL]).split.right.pull (pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t)
        (F.split.left.pull (stationPairUnit j a b)))) := by
  let C := pullOp (stationCopyBattery (lab[x,A,D,hL]) L u s) (X.program out)
  let Y := (lab[x,A,D,hL]).split.right.pull (pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t)
    (F.split.left.pull (stationPairUnit j a b)))
  let next : Tags[A] → Tags[A] := stationPairWait_change A Q j a
  let energy := stationEquipmentLevel (ι := A.Ports) D (stationReaderFlagKey A)
  let tag := stationProgramTag (A.group i) (stationReaderFlagKey A) i (D.nominal i) out
  let state (f : A.Ports → ℕ) (v : T.rem.E) (p : Tags[A]) :=
    (lab[x,A,D,hL]).split.pair (T.V f v) (basis[A] p)
  let field (f : A.Ports → ℕ) (p : Tags[A]) := maskReplace f p.1.1 (A.group i)
  let fires (f : A.Ports → ℕ) (p : Tags[A]) : Prop :=
    (∑ l ∈ A.group i, f l) ≤ cap ∧ (∑ l ∈ A.group i, p.1.1 l) ≤ cap
  let cphase (f : A.Ports → ℕ) (p : Tags[A]) := cis ((s-u) * (energy (tag f p) - energy p))
  let yphase (p : Tags[A]) := cis (t * (energy (next p) - energy p) / L)
  have hC (f : A.Ports → ℕ) (v : T.rem.E) (p : Tags[A]) :
      C (state f v p) = if fires f p then cphase f p • state (field f p) v (tag f p) else 0 :=
    X.programWait_basis out s u f v p
  have hY (f : A.Ports → ℕ) (v : T.rem.E) (p : Tags[A]) :
      Y (state f v p) = if stationPairPart A Q p.1 j = b then yphase p • state f v (next p) else 0 := by
    change Y ((lab[x,A,D,hL]).split.pair (T.V f v) (basis[A] p)) = _
    rw [show Y = (lab[x,A,D,hL]).split.right.pull (pullOp (Oscillator.waitUnitary c.hbar (lab[x,A,D,hL]).A t)
      (F.split.left.pull (stationPairUnit j a b))) from rfl, (lab[x,A,D,hL]).split.second,
      stationPairWait_basis x A Q D hL F j a b t p]
    by_cases h : stationPairPart A Q p.1 j = b
    · rw [ite_eq_left h, ite_eq_left h]
      exact (pairWith (Records.swapLegs (lab[x,A,D,hL]).split) (T.V f v)).map_smul _ _
    · rw [ite_eq_right h, ite_eq_right h]
      exact (pairWith (Records.swapLegs (lab[x,A,D,hL]).split) (T.V f v)).map_zero
  show C * Y = Y * C
  apply onTotal (stationField_total (T := T) (lab[x,A,D,hL]).split)
  rintro ⟨⟨f,v⟩,p⟩
  have hNextNum (q : Tags[A]) (l : A.Ports) (hl : l.2.1 ≠ j) : (next q).1.1 l = q.1.1 l :=
    stationPairWait_number_other A Q j a q l hl
  have hNextFlag (q : Tags[A]) (l : A.Keys) (hl : l.1 ≠ j) : (next q).1.2 l = q.1.2 l :=
    stationPairWait_flag_other A Q j a q l hl
  have hGroup (l : A.Ports) (hl : l ∈ A.group i) : l.2.1 ≠ j :=
    fun he => hi (((A.mem_group l i).mp hl).1.symm.trans he)
  have hTagNum (q : Tags[A]) (l : A.Ports) (hl : l.2.1 = j) : (tag f q).1.1 l = q.1.1 l := by
    have hn : l ∉ A.group i := fun hm => hGroup l hm hl
    simp [tag, stationProgramTag, stationExchangeTag, maskReplace, hn]
  let : DecidableEq A.Keys := Classical.decEq _
  have hTagFlag (q : Tags[A]) (l : A.Keys) (hl : l.1 = j) : (tag f q).1.2 l = q.1.2 l := by
    have hn : l ≠ stationReaderFlagKey A i := fun he => hi ((congrArg Prod.fst he).symm.trans hl)
    change FlagStock.flip q.1.2 (stationReaderFlagKey A i) l = _
    rw [FlagStock.flip, Function.update_of_ne hn]
  have hLabel : stationPairPart A Q (tag f p).1 j = stationPairPart A Q p.1 j := by
    apply Prod.ext
    · exact funext fun l => hTagNum p (l.1,j,l.2.val) rfl
    · exact funext fun l => hTagFlag p (j,some (l.1.val,l.2)) rfl
  have hCut : fires f (next p) ↔ fires f p := by
    have hSum : (∑ l ∈ A.group i, (next p).1.1 l) = ∑ l ∈ A.group i, p.1.1 l :=
      Finset.sum_congr rfl fun l hl => hNextNum p l (hGroup l hl)
    simp only [fires, hSum]
  have hField : field f (next p) = field f p := by
    funext l
    by_cases hl : l ∈ A.group i
    · simpa [field, maskReplace, hl] using hNextNum p l (hGroup l hl)
    · simp [field, maskReplace, hl]
  have hTag : tag f (next p) = next (tag f p) := by
    apply Prod.ext
    · apply Prod.ext
      · funext l
        by_cases hl : l.2.1 = j
        · rw [hTagNum (next p) l hl]
          change (stationPairChange A Q j a p.1).1 l =
            (stationPairChange A Q j a (tag f p).1).1 l
          rw [stationPairChange_number, stationPairChange_number, hTagNum p l hl]
        · rw [hNextNum (tag f p) l hl]
          change maskReplace (next p).1.1 f (A.group i) l = maskReplace p.1.1 f (A.group i) l
          rw [maskReplace, maskReplace, hNextNum p l hl]
      · funext l
        by_cases hl : l.1 = j
        · rw [hTagFlag (next p) l hl]
          obtain ⟨r,d⟩ := l
          cases d with
          | none =>
            change (stationPairChange A Q j a p.1).2 (r,none) =
              (stationPairChange A Q j a (tag f p).1).2 (r,none)
            rw [stationPairChange_none, stationPairChange_none, hTagFlag p _ hl]
          | some d =>
            obtain ⟨m,c⟩ := d
            change (stationPairChange A Q j a p.1).2 (r,some (m,c)) =
              (stationPairChange A Q j a (tag f p).1).2 (r,some (m,c))
            rw [stationPairChange_flag, stationPairChange_flag, hTagFlag p _ hl]
        · rw [hNextFlag (tag f p) l hl]
          change FlagStock.flip (next p).1.2 (stationReaderFlagKey A i) l =
            FlagStock.flip p.1.2 (stationReaderFlagKey A i) l
          by_cases hk : l = stationReaderFlagKey A i
          · subst l
            rw [FlagStock.flip, FlagStock.flip, Function.update_self, Function.update_self,
              hNextFlag p _ hi]
          · rw [FlagStock.flip, FlagStock.flip, Function.update_of_ne hk, Function.update_of_ne hk,
              hNextFlag p l hl]
    · rfl
  let level (q : Tags[A]) (l : Row[A]) := D.level l (q.1.2 (stationReaderFlagKey A l)) (q.2 l)
  have hLevelTag (q : Tags[A]) (l : Row[A]) (hl : l.1 = j) : level (tag f q) l = level q l := by
    have hn : l ≠ i := fun h => hi ((congrArg Prod.fst h).symm.trans hl)
    change D.level l ((tag f q).1.2 (stationReaderFlagKey A l))
      (stationSlotSwap i (D.nominal i) out q.2 l) = _
    rw [hTagFlag q _ hl, stationSlotSwap_apply, ite_eq_right hn]
  have hLevelNext (q : Tags[A]) (l : Row[A]) (hl : l.1 ≠ j) : level (next q) l = level q l := by
    change D.level l ((next q).1.2 (stationReaderFlagKey A l)) (q.2 l) = _
    rw [hNextFlag q _ hl]
  have hDelta : energy (tag f (next p)) - energy (next p) = energy (tag f p) - energy p := by
    change (∑ l, level (tag f (next p)) l) - (∑ l, level (next p) l) =
      (∑ l, level (tag f p) l) - (∑ l, level p l)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.1 = j
    · rw [hLevelTag (next p) l hl, hLevelTag p l hl, sub_self, sub_self]
    · rw [hTag, hLevelNext (tag f p) l hl, hLevelNext p l hl]
  have hDelta' : energy (next (tag f p)) - energy (tag f p) = energy (next p) - energy p := by
    rw [← hTag]
    linarith only [hDelta]
  have hCphase : cphase f (next p) = cphase f p := by simp only [cphase, hDelta]
  have hYphase : yphase (tag f p) = yphase p := by simp only [yphase, hDelta']
  change C (Y (state f v p)) = Y (C (state f v p))
  rw [hY, hC]
  by_cases hc : fires f p
  · rw [ite_eq_left hc, map_smul, hY, hLabel]
    by_cases hy : stationPairPart A Q p.1 j = b
    · rw [ite_eq_left hy, ite_eq_left hy, map_smul, hC, ite_eq_left (hCut.mpr hc),
        hField, hTag, hCphase, hYphase, smul_smul, smul_smul, mul_comm (yphase p)]
    · rw [ite_eq_right hy, ite_eq_right hy, map_zero, smul_zero]
  · rw [ite_eq_right hc, map_zero]
    by_cases hy : stationPairPart A Q p.1 j = b
    · rw [ite_eq_left hy, map_smul, hC, ite_eq_right (fun h => hc (hCut.mp h)), smul_zero]
    · rw [ite_eq_right hy, map_zero]

end QG.Scalar.Measurements.Stations

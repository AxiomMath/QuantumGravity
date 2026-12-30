import QG.Scalar.Measurements.Stations.Writing.StationFlagTransition
import QG.Scalar.Measurements.Stations.Writing.StationFlagSlice
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore

/-! The installed battery stock and its ordered sharp flag transitions. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {L : ℝ} {K Y Z : Hilbert}

theorem stationFlagStock {α : Type} [Fintype α] {U : Hilbert}
    (D : StationBatteryData Group Slot) (key : Group → Key) (out : Group → Slot)
    (J : Split (StationEquipment ι Key Group Slot) K Y)
    (T : (α → ℕ) → U.E → Y.E) (a : (α → ℕ) → (ι → ℕ))
    (b : (α → ℕ) → U.E → K.E)
    (hT : ∀ n v, T n v = J.pair
      (stationEquipmentBasis ι Key Group Slot ((a n,fun _ => true),D.nominal)) (b n v)) :
    let y := fun _ : Key => true
    ∀ v ∈ stationMomentCore T, J.left.pull (stationFlagSlice
      (stationEquipmentColumns ι Key Group Slot) y (ket (stationSlotPattern D key out y))) v = v := by
  intro y v hv
  have hSlot : stationSlotPattern D key out y = D.nominal := by
    funext i
    simp [stationSlotPattern, y]
  let R := stationEquipmentColumns ι Key Group Slot
  let z : R.rem.E := ket D.nominal
  have hKet : ‖z‖ = 1 := by
    change ‖(ket D.nominal : (Register (Group → Slot)).E)‖ = 1
    rw [← stationRegisterBasis_ket]
    exact (stationRegisterBasis _).orthonormal.1 _
  have hFix (n : ι → ℕ) :
      stationFlagSlice R y z (stationEquipmentBasis ι Key Group Slot ((n,y),D.nominal)) =
        stationEquipmentBasis ι Key Group Slot ((n,y),D.nominal) := by
    have hColumn := stationEquipmentColumns_ket (n,y) D.nominal
    change R.V (n,y) z = _ at hColumn
    have hInner : ⟪z,z⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hKet, RCLike.ofReal_one, one_pow]
    rw [← hColumn, stationFlagSlice_apply R y z hKet, ite_eq_left rfl, hInner, one_smul]
  rw [hSlot]
  change J.left.pull (stationFlagSlice R y z) v = v
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨n, u⟩, rfl⟩ := hv
    dsimp only
    rw [hT, J.first, hFix]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul t a _ ha => rw [map_smul, ha]

/-- A bit is true until its group first appears in the executed prefix. -/
def stationFlagPattern {m : ℕ} (key : Group → Key) (p : Fin m → Group) (n : ℕ) (k : Key) : Bool :=
  if ∃ j : Fin m, j.val < n ∧ key (p j) = k then false else true

omit [Fintype Group] [Fintype Key] in
private theorem stationFlagPattern_valid {m : ℕ} (key : Group → Key) (p : Fin m → Group) (n : ℕ) :
    FlagStock.Valid key (stationFlagPattern key p n) := by
  intro k hk
  apply ite_eq_right
  rintro ⟨j, _, hj⟩
  exact hk ⟨p j, hj⟩

omit [Fintype Group] [Fintype Key] in
private theorem stationFlagPattern_current {m : ℕ} (key : Group → Key) (p : Fin m → Group)
    (hp : Function.Injective (key ∘ p)) (j : Fin m) :
    stationFlagPattern key p j.val (key (p j)) = true := by
  apply ite_eq_right
  rintro ⟨i, hi, h⟩
  have hij : i = j := hp h
  exact (Nat.lt_irrefl _) (hij ▸ hi)

omit [Fintype Group] [Fintype Key] in
private theorem stationFlagPattern_succ {m : ℕ} (key : Group → Key) (p : Fin m → Group)
    (hp : Function.Injective (key ∘ p)) (j : Fin m) :
    stationFlagPattern key p (j.val + 1) = FlagStock.flip (stationFlagPattern key p j.val) (key (p j)) := by
  funext k
  by_cases hk : k = key (p j)
  · subst k
    rw [FlagStock.flip, Function.update_self, stationFlagPattern_current key p hp]
    exact ite_eq_left ⟨j, Nat.lt_succ_self _, rfl⟩
  · rw [FlagStock.flip, Function.update_of_ne hk]
    have hPrefix : (∃ i : Fin m, i.val < j.val + 1 ∧ key (p i) = k) ↔
        ∃ i : Fin m, i.val < j.val ∧ key (p i) = k := by
      constructor
      · rintro ⟨i, hi, hKey⟩
        have hne : i.val ≠ j.val := fun h => hk ((Fin.ext h : i = j) ▸ hKey).symm
        exact ⟨i, by omega, hKey⟩
      · rintro ⟨i, hi, hKey⟩
        exact ⟨i, by omega, hKey⟩
    simp only [stationFlagPattern, hPrefix]

/-- Every prefix occupies its actual programmed slice, with the physical energy
drop and the two wait phases determined by that slice's installed levels. -/
theorem stationFlagPrefix (x : Realized c) (w : Field x)
    (D : StationBatteryData Group Slot) (key : Group → Key) (hL : 0 < L)
    (hinj : Function.Injective key) (out : Group → Slot)
    {m : ℕ} (p : Fin m → Group) (hp : Function.Injective p) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let bank := stationBatteryBank (ι := ι) x D key hL hinj out
    ∀ (J : Split lab.H K Y) (E : Submodule ℂ Z.E) (V : ℕ → Unitary Z Y),
    let A := fun q => J.left.pull (lab.split.right.pull
      (stationFlagSlice R q (ket (stationSlotPattern D key out q))))
    let B := fun s => J.left.pull (unitaryOp (stationCopyBattery lab L 0 s))
    let W := fun q => stationEquipmentLevel (ι := ι) D key ((0,q),stationSlotPattern D key out q)
    let y := stationFlagPattern key p
    (∀ v ∈ E, A (fun _ => true) (V 0 v) = V 0 v) →
    (∀ j : Fin m, ∃ (T : OscFrame w ι) (I : Finset ι) (g : ℝ → AxisIndex ↥I → Amp)
        (U : Return lab T I g) (F : Unitary lab.H lab.H) (O : Op lab.H) (cap : ℕ) (a t : ℝ),
      bank.Exchange T I (p j) cap (unitaryOp F) O ∧
      let M := stationCopyBattery lab L a t
      V (j.val + 1) = (V j.val).trans
        (stationPrefixIdleLift J ((M.trans (stationPrefixReturned U F)).trans M.symm))) →
    (∀ n ≤ m, ∀ v ∈ E, A (y n) (V n v) = V n v) ∧
    ∀ j : Fin m, let n := j.val
      W (y n) - W (y (n+1)) = D.level (p j) true (D.nominal (p j)) -
        D.level (p j) false (out (p j)) ∧
      ∀ v ∈ E, (∀ s, B s (V n v) = cis (-s * W (y n)) • V n v) ∧
        (∀ s, B s (V (n+1) v) = cis (-s * W (y (n+1))) • V (n+1) v) ∧
        ∀ u ∈ E, ⟪V (n+1) v,V n u⟫_ℂ = 0 := by
  intro lab R bank J E V A B W y hStart hSchedule
  have hKey := hinj.comp hp
  have hZero : y 0 = (fun _ => true) := by
    funext k
    simp [y, stationFlagPattern]
  have hFlip (j : Fin m) : y (j.val + 1) = FlagStock.flip (y j.val) (key (p j)) :=
    stationFlagPattern_succ key p hKey j
  have hStep (j : Fin m) (v : Z.E) (hv : A (y j.val) (V j.val v) = V j.val v) :
      A (y (j.val + 1)) (V (j.val + 1) v) = V (j.val + 1) v ∧
      (∀ s, B s (V j.val v) = cis (-s * W (y j.val)) • V j.val v) ∧
      (∀ s, B s (V (j.val + 1) v) = cis (-s * W (y (j.val + 1))) • V (j.val + 1) v) ∧
      ∀ u, A (y j.val) u = u → ⟪V (j.val + 1) v,u⟫_ℂ = 0 := by
    obtain ⟨T, I, g, U, F, O, cap, a, t, hExchange, hV⟩ := hSchedule j
    have hValid : FlagStock.Valid key (y j.val) := stationFlagPattern_valid key p j.val
    have h := stationFlagTransition (I := I) (g := g) (cap := cap) x D key hL hinj out
      (p j) (y j.val) hValid a t J U F O hExchange (V j.val v) hv
    simpa only [hV, hFlip, LinearIsometryEquiv.trans_apply] using h
  have hSupport : ∀ n ≤ m, ∀ v ∈ E, A (y n) (V n v) = V n v := by
    intro n
    induction n with
    | zero =>
      intro _ v hv
      rw [hZero]
      exact hStart v hv
    | succ n ih =>
      intro hn v hv
      let j : Fin m := ⟨n, Nat.lt_of_succ_le hn⟩
      exact (hStep j v (ih (Nat.le_of_succ_le hn) v hv)).1
  refine ⟨hSupport, fun j => ⟨?_, ?_⟩⟩
  · let f := fun (q : Key → Bool) (i : Group) =>
      D.level i (q (key i)) (stationSlotPattern D key out q i)
    let rest := Finset.univ.erase (p j)
    change (∑ i, f (y j.val) i) - (∑ i, f (y (j.val + 1)) i) = _
    have hSum (q : Key → Bool) : (∑ i, f q i) = (∑ i ∈ rest, f q i) + f q (p j) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ (p j))).symm
    have hOther : (∑ i ∈ rest, f (y j.val) i) = ∑ i ∈ rest, f (y (j.val + 1)) i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : key i ≠ key (p j) :=
        fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      have hSame : y (j.val + 1) (key i) = y j.val (key i) := by
        rw [hFlip, FlagStock.flip, Function.update_of_ne hne]
      simp only [f, stationSlotPattern, hSame]
    have hAt : y j.val (key (p j)) = true := stationFlagPattern_current key p hKey j
    have hAfter : y (j.val + 1) (key (p j)) = false := by
      rw [hFlip, FlagStock.flip, Function.update_self, hAt]
      rfl
    rw [hSum (y j.val), hSum (y (j.val + 1)), hOther]
    simp only [f, stationSlotPattern, hAt, hAfter, ite_true, Bool.false_eq_true, ite_false]
    ring
  · intro v hv
    obtain ⟨_, hBefore, hAfter, hOrth⟩ :=
      hStep j v (hSupport j.val j.isLt.le v hv)
    exact ⟨hBefore, hAfter, fun u hu => hOrth (V j.val u) (hSupport j.val j.isLt.le u hu)⟩

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.Stations.Writing.StationFlagPrefixSchedule
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags
open scoped Classical InnerProductSpace

set_option autoImplicit false

/-- The last exchange determines the two wait phases and separates the two flag slices. -/
theorem stationFlagFold {ι Key Group Slot : Type}
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot] {c : Constants}
    {L : ℝ} {K Y Z : Hilbert} (x : Realized c) (w : Field x)
    (D : StationBatteryData Group Slot) (key : Group → Key) (hL : 0 < L)
    (hinj : Function.Injective key) (out : Group → Slot)
    (l : List Group) (i : Group) (hn : (l ++ [i]).Nodup) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let bank := stationBatteryBank (ι := ι) x D key hL hinj out
    ∀ (J : Split lab.H K Y) (E : Submodule ℂ Z.E) (U : Unitary Z Y) (F : Group → Unitary Y Y),
    let A := J.left.pull (lab.split.right.pull (stationFlagSlice R (fun _ => true)
      (ket (stationSlotPattern D key out (fun _ => true)))))
    let B := fun s => J.left.pull (unitaryOp (stationCopyBattery lab L 0 s))
    let V := l.foldl (fun v j => v.trans (F j)) U
    let V' := V.trans (F i)
    (∀ v ∈ E, A (U v) = U v) →
    (∀ j ∈ l ++ [i], ∃ (T : OscFrame w ι) (I : Finset ι) (g : ℝ → AxisIndex ↥I → Amp)
        (S : Return lab T I g) (W : Unitary lab.H lab.H) (O : Op lab.H) (cap : ℕ) (a t : ℝ),
      bank.Exchange T I j cap (unitaryOp W) O ∧ F j = stationWaitedExchange J S W L a t) →
    ∃ e₀ e₁ : ℝ, e₀-e₁ = D.level i true (D.nominal i) - D.level i false (out i) ∧
      ∀ v ∈ E, (∀ s, B s (V v) = cis (-s*e₀) • V v) ∧
        (∀ s, B s (V' v) = cis (-s*e₁) • V' v) ∧ ∀ u ∈ E, ⟪V' v,V u⟫_ℂ = 0 := by
  intro lab R bank J E U F A B V V' hStart hSchedule
  let rows := l ++ [i]
  let prefixAt (n : ℕ) := (rows.take n).foldl (fun v j => v.trans (F j)) U
  let last : Fin rows.length := ⟨l.length, by simp [rows]⟩
  have hLast : rows.get last = i := by
    change (l ++ [i])[l.length]'(by simp) = i
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hStep (j : Fin rows.length) :
      prefixAt (j.val+1) = (prefixAt j.val).trans (F (rows.get j)) := by
    simp only [prefixAt, List.take_succ_eq_append_getElem j.isLt, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.get_eq_getElem]
  have hBefore : prefixAt last.val = V := by
    change ((l ++ [i]).take l.length).foldl (fun v j => v.trans (F j)) U = V
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have hAfter : prefixAt (last.val+1) = V' := by
    rw [hStep, hBefore, hLast]
  have hPrefix := stationFlagPrefix (ι := ι) x w D key hL hinj out rows.get hn.injective_get
    J E prefixAt (by simpa only [prefixAt, List.take_zero, List.foldl_nil] using hStart)
    (fun j => by
      obtain ⟨T, I, g, S, W, O, cap, a, t, hExchange, hF⟩ :=
        hSchedule (rows.get j) (List.get_mem rows j)
      refine ⟨T, I, g, S, W, O, cap, a, t, hExchange, ?_⟩
      rw [hStep, hF]
      rfl)
  let energy (n : ℕ) :=
    let q := stationFlagPattern key rows.get n
    stationEquipmentLevel (ι := ι) D key ((0,q),stationSlotPattern D key out q)
  refine ⟨energy last.val, energy (last.val+1), ?_⟩
  simpa only [energy, hLast, hBefore, hAfter, B] using hPrefix.2 last

end QG.Scalar.Measurements.Stations

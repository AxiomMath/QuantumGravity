import QG.Scalar.Measurements.Stations.Writing.StationAppliedGroups
import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Writing.StationFlagTests
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait

/-! The installed writer operations preserve every other group's projection. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical
open QG.ScalarModel.Stations (groupAt)
open QG.Scalar.Records (swapLegs)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000

open private stationField_total from QG.Scalar.Measurements.Stations.Writing.StationFlagTests
open private StationBatteryExchange.equipmentWait from QG.Scalar.Measurements.Stations.Writing.StationProgramWait

theorem stationAppliedGroupExchange {N : ℕ} (k : Scale N) (D : StationBatteryData (Fin k.s) Unit) :
    let H := StationEquipment k.Ports (Key k) (Fin k.s) Unit
    let key := stationWriterFlagKey k
    ∃ Q : Fin k.s → Op H,
      (∀ i, (Q i).adjoint = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, Commute (Q i) (Q j)) ∧
      (∀ i b, Q i (stationLetterWord (Key := Key k) D.nominal k.level b) =
        stationLetterWord D.nominal k.level b) ∧
      (∀ v : H.E, (∀ i, Q i v = v) →
        ∃ z : k.Codewords → ℂ, v = ∑ b, z b • stationLetterWord (Key := Key k) D.nominal k.level b) ∧
      ∀ {c : Constants} {x : Realized c} {w : Field x} {L : ℝ} (hL : 0 < L)
        {T : OscFrame w k.Ports} {i : Fin k.s} {cap : ℕ}
        (A : StationBatteryExchange x D key hL T (groupAt k i none) i cap)
        (j : Fin k.s), i ≠ j →
      let lab := stationBatteryApparatus (ι := k.Ports) x D key hL
      let P := lab.split.right.pull (Q j)
      Commute (unitaryOp A.sharp) P ∧ Commute A.cut P ∧
      Commute (stationLevelIndicator (ι := k.Ports) x D key hL i (true,())) P ∧
      ∀ a t, Commute (unitaryOp (stationCopyBattery lab L a t)) P := by
  intro H key
  obtain ⟨Q, P, F, hQProj, hQComm, hQWord, hQRange, hPBasis, hFBasis, hQLift⟩ :=
    stationAppliedGroups k D.nominal
  refine ⟨Q, hQProj, hQComm, hQWord, hQRange, ?_⟩
  intro c x w L hL T i cap A j hij lab Qj
  let B := stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
  let Occ := k.Ports → ℕ
  let Flags := Key k → Bool
  let Slots := Fin k.s → Unit
  let column (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) : lab.H.E :=
    lab.split.pair (T.V n v) (B ((m,y),s))
  let site (p : k.Ports) := lab.split.right.pull (P p)
  let flag (f : Key k) := lab.split.right.pull (F f)
  have hSite (p : k.Ports) (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
      site p (column n v m y s) =
        if m p = k.level then column n v m y s
        else if m p = 0 ∨ m p = 2*k.level then
          (1/2:ℂ) • (column n v (Function.update m p 0) y s +
            column n v (Function.update m p (2*k.level)) y s) else 0 := by
    change lab.split.right.pull (P p) (lab.split.pair (T.V n v) (B ((m,y),s))) = _
    rw [lab.split.second]
    change (pairWith (swapLegs lab.split) (T.V n v)) (P p (B ((m,y),s))) = _
    rw [hPBasis p m y s]
    by_cases hA : m p = k.level
    · simp only [hA, ite_true]
      rfl
    · by_cases hSide : m p = 0 ∨ m p = 2*k.level
      · simp only [hA, hSide, ite_false, ite_true, map_smul, map_add]
        rfl
      · simp only [hA, hSide, ite_false, map_zero]
  have hFlag (f : Key k) (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
      flag f (column n v m y s) = if y f then column n v m y s else 0 := by
    change lab.split.right.pull (F f) (lab.split.pair (T.V n v) (B ((m,y),s))) = _
    rw [lab.split.second]
    change (pairWith (swapLegs lab.split) (T.V n v)) (F f (B ((m,y),s))) = _
    rw [hFBasis f m y s]
    cases y f
    · simp only [Bool.false_eq_true, ite_false, map_zero]
    · simp only [ite_true]
      rfl
  have hLocal (X : Op lab.H) (nextField nextOcc : Occ → Occ → Occ)
      (nextFlag : Flags → Flags) (factor : Occ → Occ → Flags → Slots → ℂ)
      (hAction : ∀ n v m y s,
        X (column n v m y s) = factor n m y s • column (nextField n m) v (nextOcc n m) (nextFlag y) s)
      (hOcc : ∀ p : k.Ports, p.2.1 = j → ∀ n m, nextOcc n m p = m p)
      (hFieldUpdate : ∀ p : k.Ports, p.2.1 = j → ∀ n m r,
        nextField n (Function.update m p r) = nextField n m)
      (hOccUpdate : ∀ p : k.Ports, p.2.1 = j → ∀ n m r,
        nextOcc n (Function.update m p r) = Function.update (nextOcc n m) p r)
      (hFactorUpdate : ∀ p : k.Ports, p.2.1 = j → ∀ n m r y s,
        factor n (Function.update m p r) y s = factor n m y s)
      (hKey : ∀ f : Key k, f.1 = j → ∀ y, nextFlag y f = y f) : Commute X Qj := by
    apply hQLift j x.H lab.H (swapLegs lab.split) X
    · intro p hp
      apply onTotal (stationField_total (T := T) lab.split)
      rintro ⟨⟨n,v⟩,⟨⟨m,y⟩,s⟩⟩
      change X (site p (column n v m y s)) = site p (X (column n v m y s))
      by_cases hA : m p = k.level
      · simp [hSite, hAction, hOcc p hp, hA]
      · by_cases hSide : m p = 0 ∨ m p = 2*k.level
        · simp only [hSite, hOcc p hp, hA, hSide, ite_true, ite_false, map_smul, map_add,
            hAction, hFieldUpdate p hp, hOccUpdate p hp, hFactorUpdate p hp,
            smul_add, smul_smul]
          rw [mul_comm ((1:ℂ)/2) (factor n m y s)]
        · simp [hSite, hAction, hOcc p hp, hA, hSide]
    · intro f hf
      apply onTotal (stationField_total (T := T) lab.split)
      rintro ⟨⟨n,v⟩,⟨⟨m,y⟩,s⟩⟩
      change X (flag f (column n v m y s)) = flag f (X (column n v m y s))
      cases hy : y f <;> simp [hFlag, hAction, hKey f hf, hy]
  let I := groupAt k i none
  let fieldExchange (n m : Occ) : Occ := maskReplace n m I
  let occExchange (n m : Occ) : Occ := maskReplace m n I
  let flagExchange (y : Flags) : Flags := FlagStock.flip y (key i)
  have hOutside (p : k.Ports) (hp : p.2.1 = j) : p ∉ I := by
    intro hIn
    have hi : p.2.1 = i := by simpa [I, groupAt] using hIn
    exact hij (hi.symm.trans hp)
  have hAway (p : k.Ports) (hp : p.2.1 = j) (q : k.Ports) (hq : q ∈ I) : q ≠ p := by
    intro h
    exact hOutside p hp (h ▸ hq)
  have hOcc (p : k.Ports) (hp : p.2.1 = j) (n m : Occ) : occExchange n m p = m p := by
    simp [occExchange, maskReplace, hOutside p hp]
  have hFieldUpdate (p : k.Ports) (hp : p.2.1 = j) (n m : Occ) (r : ℕ) :
      fieldExchange n (Function.update m p r) = fieldExchange n m := by
    funext q
    by_cases hq : q ∈ I
    · simp [fieldExchange, maskReplace, hq, hAway p hp q hq]
    · simp [fieldExchange, maskReplace, hq]
  have hOccUpdate (p : k.Ports) (hp : p.2.1 = j) (n m : Occ) (r : ℕ) :
      occExchange n (Function.update m p r) = Function.update (occExchange n m) p r := by
    funext q
    by_cases hqp : q = p
    · subst q
      simp [occExchange, maskReplace, hOutside p hp]
    · by_cases hq : q ∈ I <;> simp [occExchange, maskReplace, hqp, hq]
  have hKey (f : Key k) (hf : f.1 = j) (y : Flags) : flagExchange y f = y f := by
    have hne : f ≠ key i := fun h => hij ((congrArg Prod.fst h).symm.trans hf)
    simp [flagExchange, FlagStock.flip, hne]
  let sharp := unitaryOp A.sharp
  have hSharp (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
      sharp (column n v m y s) = column (fieldExchange n m) v (occExchange n m) (flagExchange y) s :=
    stationBatterySharp_basis A n v ((m,y),s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hLocal sharp fieldExchange occExchange flagExchange (fun _ _ _ _ => 1)
      (fun n v m y s => (hSharp n v m y s).trans (one_smul ℂ _).symm)
      hOcc hFieldUpdate hOccUpdate (fun _ _ _ _ _ _ _ => rfl) hKey
  · let test (n m : Occ) : Prop := (∑ q ∈ I, n q) ≤ cap ∧ (∑ q ∈ I, m q) ≤ cap
    let factor (n m : Occ) (_ : Flags) (_ : Slots) : ℂ := if test n m then 1 else 0
    have hAction (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
        A.cut (column n v m y s) = factor n m y s •
          column (fieldExchange n m) v (occExchange n m) (flagExchange y) s := by
      have hCut := stationBatteryCut_basis A n v ((m,y),s)
      change A.cut (column n v m y s) = (if test n m then sharp (column n v m y s) else 0) at hCut
      by_cases h : test n m <;> simp [hCut, factor, hSharp, h]
    refine hLocal A.cut fieldExchange occExchange flagExchange factor hAction
      hOcc hFieldUpdate hOccUpdate ?_ hKey
    intro p hp n m r y s
    have hSum : (∑ q ∈ I, Function.update m p r q) = ∑ q ∈ I, m q := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [hAway p hp q hq]
    simp only [factor, test, hSum]
  · let indicator := stationLevelIndicator (ι := k.Ports) x D key hL i (true,())
    let factor (_ _ : Occ) (y : Flags) (s : Slots) : ℂ := if (true,()) = (y (key i),s i) then 1 else 0
    have hAction (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
        indicator (column n v m y s) = factor n m y s • column n v m y s := by
      have hInd := stationLevelIndicator_basis x D key hL i (true,()) (T.V n v) ((m,y),s)
      split at hInd
      · rename_i h
        rw [show factor n m y s = 1 from ite_eq_left h, one_smul]
        exact hInd
      · rename_i h
        rw [show factor n m y s = 0 from ite_eq_right h, zero_smul]
        exact hInd
    exact hLocal indicator (fun n _ => n) (fun _ m => m) id factor hAction
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
  · intro a t
    let W := unitaryOp (stationCopyBattery lab L a t)
    let factor (_ : Occ) (m : Occ) (y : Flags) (s : Slots) : ℂ :=
      cis (-(t-a)*stationEquipmentLevel D key ((m,y),s))
    have hAction (n : Occ) (v : T.rem.E) (m : Occ) (y : Flags) (s : Slots) :
        W (column n v m y s) = factor n m y s • column n v m y s :=
      StationBatteryExchange.equipmentWait (D := D) (key := key) (hL := hL) t a (T.V n v) ((m,y),s)
    exact hLocal W (fun n _ => n) (fun _ m => m) id factor hAction
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl)

end QG.Scalar.Measurements.Stations

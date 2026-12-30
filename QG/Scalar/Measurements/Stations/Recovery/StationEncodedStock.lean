import QG.Scalar.Measurements.Stations.Recovery.StationEncodedWords
import QG.Scalar.Measurements.Stations.Writing.StationBatterySupport
import QG.Scalar.Measurements.Stations.Writing.StationFlagTests

/-! The encoded stock in the original writer equipment and its incoming projections. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical QG.Recognition QG.Witness
open private closedSpanProjection_fixes from QG.Canonical.FlagStock
open private stationSpectator stationSpectator_apply from QG.Scalar.Measurements.Stations.Writing.StationBatteryBank

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {Slot : Type} [Fintype Slot]
variable {c : Constants} (x : Realized c) (D : StationBatteryData (Fin k.s) Slot) {L : ℝ} (hL : 0 < L)

abbrev stationWriterFlagKey (k : Scale N) (j : Fin k.s) : Key k := (j, none)

theorem stationWriterFlagKey_injective (k : Scale N) : Function.Injective (stationWriterFlagKey k) :=
  fun _ _ h => congrArg Prod.fst h

local notation "Lab" => stationBatteryApparatus (ι := k.Ports) x D (stationWriterFlagKey k) hL
local notation "R" => stationBatteryColumns (ι := k.Ports) x D (stationWriterFlagKey k) hL
local notation "Stock" => stationBatteryIncoming (ι := k.Ports) x D (stationWriterFlagKey k) hL

private theorem stationLevel_pos (k : Scale N) : 0 < k.level := by have h := k.large; omega

def stationEncodedIsometry (E : Code k C₅) :
    Iso k.Message (StationEquipment k.Ports (Key k) (Fin k.s) Slot) :=
  (stationLetterEncode (ι := k.Ports) (Key := Key k) D.nominal (stationLevel_pos k)).comp E.encode

theorem stationEncodedIsometry_apply (E : Code k C₅) (v : k.Message.E) :
    stationEncodedIsometry D E v = ∑ b : k.Codewords,
      ⟪ket b, E.encode v⟫_ℂ • stationLetterWord (Key := Key k) D.nominal k.level b :=
  stationLetterEncode_apply (ι := k.Ports) (Key := Key k) D.nominal (stationLevel_pos k) (E.encode v)

private theorem letterCoeff_in_range {a n : ℕ} (b : Bit) (h : letterCoeff a b n ≠ 0) :
    ∃ t : Fin 3, a*t.val = n := by
  by_cases hb : b = 0
  · have hn : n = a := by
      by_contra hn
      simp [letterCoeff, hb, hn] at h
    exact ⟨1, by simpa using hn.symm⟩
  · have hn : n = 0 ∨ n = 2*a := by
      by_contra hn
      simp [letterCoeff, hb, hn] at h
    rcases hn with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp [mul_comm]⟩

private theorem stationLetterWeight_outside {ι : Type} [Fintype ι] {a : ℕ} (b : ι → Bit)
    (n : ι → ℕ) (hn : ¬∃ r : StationLetterIndex ι, stationLetterNumber a r = n) :
    (∏ i, letterCoeff a (b i) (n i) : ℝ) = 0 := by
  by_contra h
  have hne (i : ι) : letterCoeff a (b i) (n i) ≠ 0 :=
    fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  choose r hr using fun i => letterCoeff_in_range (b i) (hne i)
  exact hn ⟨r, funext hr⟩

open scoped Classical in
private theorem stationLetterWord_column {ι Key Group Slot : Type}
    [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    (slot : Group → Slot) {a : ℕ} (ha : 0 < a) (b : ι → Bit) (n : ι → ℕ)
    (y : Key → Bool) (z : (Register (Group → Slot)).E) :
    ⟪(stationEquipmentColumns ι (Key) (Group) Slot).V (n,y) z,
      stationLetterWord (Key := Key) slot a b⟫_ℂ =
      if y = (fun _ => true) then ⟪z,ket slot⟫_ℂ *
        ((∏ i, letterCoeff a (b i) (n i) : ℝ) : ℂ) else 0 := by
  let R₀ := stationEquipmentColumns ι (Key) (Group) Slot
  have hKet (r : StationLetterIndex ι) :
      stationLetterKet (Key := Key) slot a r =
        R₀.V (stationLetterNumber a r, fun _ => true) (ket slot) :=
    (stationEquipmentColumns_ket (stationLetterNumber a r, fun _ => true) slot).symm
  simp only [stationLetterWord, inner_sum, inner_smul_right, hKet]
  by_cases hy : y = (fun _ => true)
  · subst y
    rw [ite_eq_left rfl]
    have h (r : StationLetterIndex ι) :
        ⟪R₀.V (n, fun _ => true) z,
          R₀.V (stationLetterNumber a r, fun _ => true) (ket slot)⟫_ℂ =
        if n = stationLetterNumber a r then ⟪z, ket slot⟫_ℂ else 0 := by
      by_cases hn : n = stationLetterNumber a r
      · subst n
        rw [ite_eq_left rfl]
        exact (R₀.V _).inner_map_map _ _
      · rw [ite_eq_right hn]
        exact R₀.orthogonal _ _ (fun he => hn (congrArg Prod.fst he)) _ _
    change (∑ r : StationLetterIndex ι, stationLetterWeight a b r *
      ⟪R₀.V (n, fun _ => true) z,
        R₀.V (stationLetterNumber a r, fun _ => true) (ket slot)⟫_ℂ) = _
    simp_rw [h, mul_ite, mul_zero]
    by_cases hn : ∃ r : StationLetterIndex ι, stationLetterNumber a r = n
    · obtain ⟨r, rfl⟩ := hn
      simp_rw [(stationLetterNumber_injective ha).eq_iff]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ r), mul_comm]
      simp [stationLetterWeight]
    · have hNot (r : StationLetterIndex ι) : n ≠ stationLetterNumber a r :=
        fun he => hn ⟨r, he.symm⟩
      simp [hNot, stationLetterWeight_outside b n hn]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro r _
    rw [R₀.orthogonal _ _ (fun he => hy (congrArg Prod.snd he)), mul_zero]

open scoped Classical in
def stationLetterSlotKet {Group Slot : Type} [Fintype Group] [Fintype Slot] (slot : Group → Slot) :
    (Register (Group → Slot)).E := ket slot

open scoped Classical in
private theorem letterSlotKet_unit {Group Slot : Type} [Fintype Group] [Fintype Slot] (slot : Group → Slot) :
    ‖stationLetterSlotKet slot‖ = 1 := (EuclideanSpace.basisFun (Group → Slot) ℂ).norm_eq_one slot

theorem stationEncodedStock_valid (E : Code k C₅) :
    EncodedStock E (R) (isometry (stationEncodedIsometry D E)) := by
  let V := stationEncodedIsometry D E
  refine ⟨⟨inclusionChannel V, fun B => by simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]; rfl⟩,
    stationLetterSlotKet D.nominal, letterSlotKet_unit D.nominal, V, rfl, ?_⟩
  rintro i ⟨n,y⟩ z
  rw [stationEncodedIsometry_apply]
  simp only [inner_sum, inner_smul_right]
  have h b := stationLetterWord_column D.nominal (stationLevel_pos k) b n y z
  change (∑ b : k.Codewords, ⟪ket b,E.encode (ket i)⟫_ℂ *
    ⟪(stationEquipmentColumns k.Ports (Key k) (Fin k.s) Slot).V (n,y) z,
      stationLetterWord D.nominal k.level b⟫_ℂ) = _
  simp_rw [h]
  split
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold stationLetterSlotKet
    ring
  · simp_all

theorem stationEncodedStock_incoming (E : Code k C₅) :
    isometry (stationEncodedIsometry D E) (Stock).projection = 1 := by
  let V := stationEncodedIsometry D E
  let P := (Stock).projection
  have hKet (r : StationLetterIndex k.Ports) :
      stationLetterKet (Key := Key k) D.nominal k.level r =
        (Stock).column (stationLetterNumber k.level r) (1 : ℂ) := by
    change _ = (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Slot).V
      (stationLetterNumber k.level r, fun _ => true) (stationSpectator D.nominal (1 : ℂ))
    rw [stationSpectator_apply, one_smul, stationEquipmentColumns_ket]
    rfl
  have hFix (r : StationLetterIndex k.Ports) :
      P (stationLetterKet (Key := Key k) D.nominal k.level r) = stationLetterKet D.nominal k.level r := by
    rw [hKet]
    exact closedSpanProjection_fixes _ ⟨_, _, rfl⟩
  have hP (v : k.Message.E) : P (V v) = V v := by
    rw [show V v = _ from stationEncodedIsometry_apply D E v]
    simp only [stationLetterWord, map_sum, map_smul, hFix]
  apply operatorDiag
  intro v
  change ⟪v, V.toContinuousLinearMap.adjoint (P (V v))⟫_ℂ = ⟪v,v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, hP]
  exact V.inner_map_map v v

theorem stationEncodedStock_holds (E : Code k C₅) (j : Fin k.s) (u : x.H.E) (v : k.Message.E) :
    let F := stationBatteryFlag x D (stationWriterFlagKey k) hL (stationWriterFlagKey_injective k) j
    StationFlags.holds F F.incoming.vector ((Lab).split.pair u (stationEncodedIsometry D E v)) := by
  dsimp only
  let F := stationBatteryFlag (ι := k.Ports) x D (stationWriterFlagKey k) hL (stationWriterFlagKey_injective k) j
  let P := FlagStock.levelOp F F.incoming.vector
  let J := (Lab).split
  let f := pairWith (Records.swapLegs J) u
  change P (f (stationEncodedIsometry D E v)) = f (stationEncodedIsometry D E v)
  have h (r : StationLetterIndex k.Ports) :
      P (f (stationLetterKet (Key := Key k) D.nominal k.level r)) =
        f (stationLetterKet (Key := Key k) D.nominal k.level r) := by
    change FlagStock.levelOp F F.incoming.vector (J.pair u (stationLetterKet _ _ _)) = _
    rw [stationIncomingIndicator_eq]
    change stationLevelIndicator x D (stationWriterFlagKey k) hL j (true,D.nominal j)
      (J.pair u (stationEquipmentBasis k.Ports (Key k) (Fin k.s) Slot
        ((stationLetterNumber k.level r, fun _ => true), D.nominal))) = _
    rw [stationLevelIndicator_basis, ite_eq_left rfl]
    rfl
  rw [stationEncodedIsometry_apply]
  simp only [stationLetterWord, map_sum, map_smul, h]

end QG.Scalar.Measurements.Stations

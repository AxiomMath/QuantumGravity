import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalAdjacent
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

/-! The translated middle creator shifts the physical total count by one. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private hitOccColumns hitNumber from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBand_phase_remainder from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countOuterRow countMiddleTranslate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickSpatial_cancel wickPhysicalRemoval_sector from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut
open private bounded_on_number_atom number_atom_bounded from QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalAdjacent

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

set_option maxHeartbeats 1000000 in
private theorem hit_contact_middle_phase (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (t : ℝ) :
    let M := relativeEntry_countMiddle (hitOccColumns e he ho) cap j F
    let U := hitNumber.bounded (wave t)
    U * M = wave t 1 • (M * U) := by
  intro M U
  let T := hitOccColumns e he ho
  have hBand : relativeEntry_countBandNumber (univ : Set Space3) MeasurableSet.univ =
      ShellObservable.number := by
    unfold relativeEntry_countBandNumber ShellObservable.number
    congr
    funext k p
    simp
  have hSupport : ∀ i, ∀ᵐ p ∂volume, p ∉ (univ : Set Space3) → e i p = 0 :=
    fun _ => ae_of_all _ fun _ h => (h (mem_univ _)).elim
  apply onTotal (wickOccupation_total T)
  rintro ⟨a, w⟩
  let V := (T.V a).toContinuousLinearMap
  have hCol : (U * M).comp V = (wave t 1 • (M * U)).comp V := by
    apply onTotal (remainderCoherent_total e completedSectors)
    intro r
    let z : T.rem.E := remainderCoherent e completedSectors r
    let z' : T.rem.E := remainderCoherent e completedSectors
      (wickBand_phase_remainder e MeasurableSet.univ hSupport t r)
    have hU (b : Occupation d) :
        U (T.V b z) = wave t (level b) • T.V b z' := by
      have h := relativeEntry_wickOccupation_band_phase completedSectors e he ho
        MeasurableSet.univ hSupport t b r
      dsimp only at h
      rw [hBand] at h
      exact h
    change U (M (T.V a z)) = wave t 1 • M (U (T.V a z))
    have hM (v : T.rem.E) := relativeEntry_countMiddle_apply T cap j F a v
    rw [hU a, map_smul]
    change U (relativeEntry_countMiddle T cap j F (T.V a z)) =
      wave t 1 • (wave t (level a) • relativeEntry_countMiddle T cap j F (T.V a z'))
    rw [hM z, hM z']
    by_cases ha : level a ≤ cap
    · rw [ite_eq_left ha, ite_eq_left ha, map_smul, hU, level_add_step,
        smul_smul, smul_smul, smul_smul]
      congr 1
      have hChar : wave t ((level a + 1 : ℕ) : ℝ) = wave t 1 * wave t (level a) := by
        simp only [wave, Nat.cast_add, Nat.cast_one, mul_add, Complex.ofReal_add, Complex.exp_add]
        ring
      rw [hChar, mul_comm]
    · simp only [ite_eq_right ha, map_zero, smul_zero]
  exact DFunLike.congr_fun hCol w

private theorem hit_contact_phase_separates {x y : ℝ} (h : x ≠ y) :
    ∃ t : ℝ, wave t x ≠ wave t y := by
  let t := Real.pi / (x-y)
  refine ⟨t, ?_⟩
  have ht : t * (x-y) = Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hArg : t*x = Real.pi + t*y := by rw [mul_sub] at ht; linarith
  have hWave : wave t x = -wave t y := by
    unfold wave
    rw [hArg, Complex.ofReal_add, mul_add, Complex.exp_add,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, neg_one_mul]
  rw [hWave]
  exact fun hz => Complex.exp_ne_zero _ (CharZero.neg_eq_self_iff.mp hz)

set_option maxHeartbeats 1000000 in
/-- The middle occupation multiplier followed by creation only connects
total input count `m` to total output count `m + 1`. -/
theorem newton_hit_contact_middle_off_number (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (n m : ℕ) (hn : n ≠ m + 1) (v : completedHilbert.E) :
    countNumberSector completedSectors n
      (relativeEntry_countMiddle (hitOccColumns e he ho) cap j F
        (countNumberSector completedSectors m v)) = 0 := by
  let M := relativeEntry_countMiddle (hitOccColumns e he ho) cap j F
  let x := countNumberSector completedSectors m v
  let y := countNumberSector completedSectors n (M x)
  have hn' : (n : ℝ) ≠ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨t, ht⟩ := hit_contact_phase_separates hn'
  have hIn : hitNumber.bounded (wave t) x = wave t (m : ℝ) • x :=
    bounded_on_number_atom hitNumber (waveBB t) m v
  have hOut : countNumberSector completedSectors n (hitNumber.bounded (wave t) (M x)) =
      wave t (n : ℝ) • y := number_atom_bounded hitNumber (waveBB t) n (M x)
  have h := DFunLike.congr_fun (hit_contact_middle_phase e he ho cap j F t) x
  change hitNumber.bounded (wave t) (M x) = wave t 1 • M (hitNumber.bounded (wave t) x) at h
  rw [hIn, map_smul, smul_smul] at h
  have hp := congrArg (countNumberSector completedSectors n) h
  rw [hOut, map_smul] at hp
  change wave t (n : ℝ) • y = (wave t 1 * wave t (m : ℝ)) • y at hp
  have hChar : wave t 1 * wave t (m : ℝ) = wave t ((m + 1 : ℕ) : ℝ) := by
    simp only [wave, Nat.cast_add, Nat.cast_one, mul_add, Complex.ofReal_add, Complex.exp_add]
    ring
  rw [hChar, ← sub_eq_zero, ← sub_smul] at hp
  exact (smul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr ht)

/-- The scalar contact of two translated outer rows vanishes unless the
left row has one more particle than the right row. -/
theorem newton_hit_contact_cross_zero {ħ : ℝ} (hħ : ħ ≠ 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (n m : ℕ) (hn : n ≠ m + 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (u v : completedHilbert.E) (b : Space3) :
    ⟪countOuterRow completedSectors n hf u b,
      countMiddleTranslate completedSectors ħ
        (relativeEntry_countMiddle (hitOccColumns e he ho) cap j F) b
        (countOuterRow completedSectors m hg v b)⟫_ℂ = 0 := by
  let S := completedSectors
  let U := countSpatial S ħ b
  let U' := countSpatial S ħ (-b)
  let M := relativeEntry_countMiddle (hitOccColumns e he ho) cap j F
  let l := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0) (U' u)
  let r := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg 0) (U' v)
  have hL : countOuterRow S n hf u b = U l :=
    relativeEntry_countAnnihilation_spatial S hħ n hf u b
  have hR : countOuterRow S m hg v b = U r :=
    relativeEntry_countAnnihilation_spatial S hħ m hg v b
  rw [hL, hR]
  change ⟪U l, U (M (U' (U r)))⟫_ℂ = 0
  rw [show U' (U r) = r from by simpa only [neg_neg] using wickSpatial_cancel S ħ (-b) r,
    U.inner_map_map]
  have hNl : countNumberSector S n l = l := wickPhysicalRemoval_sector S n _ _
  have hNr : countNumberSector S m r = r := wickPhysicalRemoval_sector S m _ _
  rw [← hNl, ← ContinuousLinearMap.adjoint_inner_right (countNumberSector S n),
    countNumberSector_adjoint, ← hNr]
  rw [newton_hit_contact_middle_off_number e he ho cap j F n m hn r, inner_zero_right]

end QG.Scalar.Laboratory

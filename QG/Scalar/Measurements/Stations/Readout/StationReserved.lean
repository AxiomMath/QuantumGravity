import QG.Scalar.Measurements.Stations.Readout.StationRowDates
import Mathlib.Topology.Order.IntermediateValue

/-! The actual station reservation, including the dates of unused records. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares
open QG.ScalarModel.Stations (Record)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.Null QG.Canonical.Stations QG.Canonical.StationRows
open QG.Canonical.StationPlacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {w : Field x} {N m : ℕ} {k : Scale N} {b L C : ℝ} {z : Label}
  {χ : Test} {H : Harmonics} {P : Prior e χ b H}

/-- A central hit is an actual radial point of the marked affine cell. -/
def StationReservedCentre (D : Diamond e b z) (I : Cell) (v : ℝ) : Prop :=
  v ∈ hits D I ∧ D.affine v = I.center

theorem stationReserved_centre_exists (D : Diamond e b z) (I : Cell)
    (hInside : I.range ⊆ Ioo 0 D.B) : ∃ v, StationReservedCentre D I v := by
  have hIn : I.center ∈ I.range := ⟨I.ordered.1.le,I.ordered.2.le⟩
  have hc := hInside hIn
  have hR := D.regular.2.2.2.2.2.1
  have hCentre : I.center ∈ Icc (D.affine 0) (D.affine D.rim) := by
    rw [D.ends.1,D.ends.2.1]
    exact ⟨hc.1.le,hc.2.le⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hR.le D.affineClock.1 hCentre
  have hv₀ : 0 < v := by
    rcases hv.1.eq_or_lt with hs | hs
    · rw [← hs,D.ends.1] at he
      exact (hc.1.ne' he.symm).elim
    · exact hs
  have hvR : v < D.rim := by
    rcases hv.2.eq_or_lt with hs | hs
    · rw [hs,D.ends.2.1] at he
      exact (hc.2.ne he.symm).elim
    · exact hs
  exact ⟨v,⟨⟨hv₀,hvR⟩,he.symm ▸ hIn⟩,he⟩

theorem stationReserved_zero_record (T : PilotPlan w P N L C) : (0 : Record) ∈ T.records := by
  apply (T.all _).2
  intro i
  split
  · exact (T.arms i 0).levels_positive
  · rfl

/-- Unused records use the full reservation of the zero record. -/
def stationReserved_record (T : PilotPlan w P N L C) (r : Record) : Record :=
  if r ∈ T.records then r else 0

theorem stationReserved_record_mem (T : PilotPlan w P N L C) (r : Record) :
    stationReserved_record T r ∈ T.records := by
  unfold stationReserved_record
  split
  · assumption
  · exact stationReserved_zero_record T

private theorem stationReserved_record_eq (T : PilotPlan w P N L C) {r : Record}
    (hr : r ∈ T.records) : stationReserved_record T r = r := by
  unfold stationReserved_record
  split
  · rfl
  · contradiction

private theorem stationReserved_record_zero (T : PilotPlan w P N L C) {r : Record}
    (hr : r ∉ T.records) : stationReserved_record T r = 0 := by
  unfold stationReserved_record
  split
  · contradiction
  · rfl

/-- The uniform geometric data measured on the predicted ADM face. -/
structure StationReservedGeometry (T : PilotPlan w P N L C) (cell : Fin m → Cell)
    (a d η : ℝ) : Prop where
  nonnegative : 0 ≤ a
  inLayer : ∀ i, (cell i).range ⊆ P.layer.range
  order : ∀ i j, i < j → (cell j).upper ≤ (cell i).lower
  length : ∀ i, (cell i).upper-(cell i).lower ≤ a*(b/N)
  distortion : ∀ r ∈ T.records, ∀ i u,
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i) u →
    ∀ v ∈ hits D (cell i), |date D v-date D u| ≤ a*(b/N)
  gap : ∀ r ∈ T.records, ∀ i j, i < j → ∀ u v,
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i) u → StationReservedCentre D (cell j) v →
      d*(b/N) ≤ date D v-date D u
  margins : ∀ r ∈ T.records, ∀ i u,
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i) u →
      T.finish+η ≤ date D u ∧ date D u < P.time

/-- Schedule every group on each affine cell from its predicted ADM hit.
The finite-window statements used by collecting hold also on the fallback. -/
theorem stationReserved_of_geometry (T : PilotPlan w P N L C) (cell : Fin m → Cell)
    {a d η : ℝ} (G : StationReservedGeometry T cell a d η)
    (hN : 0 < N) (hC : 5 ≤ C) (hRoom : a+1 < C/2)
    (hAdvance : (C/2+1)*(b/N) < η)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d) :
    ∃ hit : Record → Fin m → ℝ, ∃ t : Record → Group k m → ℝ, ∃ σ : ℝ,
      0 < σ ∧ 2*σ = stationReaderWidth k b ∧ reserved cell t σ T ∧
      (∀ r i, t r i ∈ Ioo 0 P.time) ∧
      (∀ r i, StationReservedCentre (P.D (T.estimate (stationReserved_record T r)).val)
        (cell i) (hit r i)) ∧
      (∀ r i, t r i = date (P.D (T.estimate (stationReserved_record T r)).val) (hit r i.2.2)
        - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i) ∧
      (∀ r, r ∉ T.records → t r = t 0) := by
  classical
  let h := stationReaderWidth k b
  let σ := h/2
  let Δ := b/(N:ℝ)
  have hB : 0 < b := (P.D P.center).regular.2.2.2.2.1
  have hNc : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΔ : 0 < Δ := div_pos hB hNc
  have h₀ : 0 < h := stationReaderWidth_pos k hB hN
  have hσ : 0 < σ := half_pos h₀
  have hWidth : 2*σ = h := by dsimp only [σ]; ring
  have hBudget : 5*(k.s:ℝ)*h ≤ Δ := (stationRowWidth_budget k hB hN hSmall).1
  have hFinish : 0 < T.finish :=
    ((T.limits.1.trans (T.limits.2.2 0 0).1).trans_lt (T.arms 0 0).forward).trans_le
      (T.limits.2.2 0 0).2.1
  have hInside (r : Record) (i : Fin m) :
      (cell i).range ⊆ Ioo 0 (P.D (T.estimate r).val).B :=
    (G.inLayer i).trans (subset_closure.trans (P.interior _ (T.estimate r).property))
  choose u hu using fun r i => stationReserved_centre_exists (P.D (T.estimate r).val)
    (cell i) (hInside r i)
  let hit (r : Record) := u (stationReserved_record T r)
  let D (r : Record) := P.D (T.estimate (stationReserved_record T r)).val
  let centre (r : Record) (i : Fin m) := date (D r) (hit r i)
  let t (r : Record) := stationRowCommand (k := k) b C (centre r)
  have hCentre (r : Record) (i : Fin m) : StationReservedCentre (D r) (cell i) (hit r i) :=
    hu (stationReserved_record T r) i
  have hSlot (r : Record) (i : Group k m) :
      T.finish < t r i - σ ∧ t r i + σ < P.time ∧
      QG.Canonical.StationPlacement.Window (D r) (cell i.2.2) (C*b/N) (t r i) σ ∧
      |t r i - (centre r i.2.2 - C*b/(2*(N:ℝ)))| ≤ C*b*(k.s:ℝ)^2/(N:ℝ)^3 := by
    let off := stationRowOffset h i
    have hOff := stationRowOffset_le h h₀.le i
    have hOffWindow : off+σ ≤ Δ := by dsimp only [off,σ]; linarith only [hOff.2,hBudget,h₀]
    have hSig : σ ≤ Δ := by dsimp only [off] at hOffWindow; linarith only [hOff.1,hOffWindow]
    have hFit : a*Δ+Δ < (C/2)*Δ := by
      linarith only [mul_lt_mul_of_pos_right hRoom hΔ]
    have hT : t r i = centre r i.2.2 - (C/2)*Δ + off := by
      dsimp only [t,stationRowCommand,Δ,off,h]
      ring
    obtain ⟨hStart,hEnd⟩ := G.margins (stationReserved_record T r)
      (stationReserved_record_mem T r) i.2.2 (hit r i.2.2) (hCentre r i.2.2)
    change T.finish+η ≤ centre r i.2.2 at hStart
    change centre r i.2.2 < P.time at hEnd
    have hAfter : T.finish < t r i - σ := by
      rw [hT]
      change (C/2+1)*Δ < η at hAdvance
      linarith only [hStart,hAdvance,hSig,hOff.1]
    have hBefore : t r i + σ < P.time := by
      rw [hT]
      have ha := mul_nonneg G.nonnegative hΔ.le
      linarith only [hEnd,hFit,hOffWindow,ha]
    refine ⟨hAfter,hBefore,⟨hInside (stationReserved_record T r) _,?_,⟨_,hCentre r _⟩,?_⟩,?_⟩
    · have hLen := G.length i.2.2
      have hMono := mul_le_mul_of_nonneg_right (show a ≤ C by linarith) hΔ.le
      change (cell i.2.2).upper-(cell i.2.2).lower ≤ a*Δ at hLen
      rw [mul_div_assoc]
      exact hLen.trans hMono
    · let ε := (C/2-a-1)*Δ
      refine ⟨ε,mul_pos (by linarith only [hRoom]) hΔ,?_⟩
      intro v hv
      have hLocal := G.distortion (stationReserved_record T r) (stationReserved_record_mem T r)
        i.2.2 (hit r i.2.2) (hCentre r i.2.2) v hv
      change |date (D r) v-centre r i.2.2| ≤ a*Δ at hLocal
      rw [hT]
      change _ ∧ date (D r) v - (centre r i.2.2 - (C/2)*Δ + off - σ) ≤ C*b/N
      rw [mul_div_assoc]
      dsimp only [ε]
      obtain ⟨hlo,hhi⟩ := abs_le.mp hLocal
      constructor
      · linarith only [hlo,hOffWindow]
      · linarith only [hhi,hOff.1,hFit,hSig]
    · have hShift : t r i - (centre r i.2.2 - C*b/(2*(N:ℝ))) = off := by
        dsimp only [t,stationRowCommand,off,h]
        ring
      rw [hShift,abs_of_nonneg hOff.1]
      have hUpper : off ≤ 5*(k.s:ℝ)*h := by linarith only [hOff.2,h₀]
      refine hUpper.trans ?_
      calc
        _ = 5*b*(k.s:ℝ)^2/(N:ℝ)^3 := by dsimp only [h,stationReaderWidth]; ring
        _ ≤ C*b*(k.s:ℝ)^2/(N:ℝ)^3 :=
          div_le_div_of_nonneg_right (by gcongr) (by positivity)
  have hOrders (r : Record) :=
    stationRowCommand_separation (k := k) (C := C) hB hN hSmall (centre r)
      (fun i j hij => G.gap (stationReserved_record T r) (stationReserved_record_mem T r)
        i j hij (hit r i) (hit r j) (hCentre r i) (hCentre r j))
  have hC₁ : 1 ≤ C := by linarith
  refine ⟨hit,t,σ,hσ,hWidth,?_,?_,hCentre,fun _ _ => rfl,?_⟩
  · refine ⟨?_,?_,G.inLayer,G.order,?_⟩
    · rw [hWidth]
      have hEq : b*k.s/(C*(N:ℝ)^3) = h/C := by
        simp only [h,stationReaderWidth,div_div, mul_comm C]
      rw [hEq]
      exact div_le_self h₀.le hC₁
    · rw [hWidth]
      rw [mul_assoc, mul_div_assoc]
      exact le_mul_of_one_le_left h₀.le hC₁
    · intro r hr
      refine ⟨?_,(hOrders r).1,?_⟩
      · intro i
        obtain ⟨h₁,h₂,h₃,h₄⟩ := hSlot r i
        let Q (r' : Record) : Prop :=
          let D' := P.D (T.estimate r').val
          QG.Canonical.StationPlacement.Window D' (cell i.2.2) (C*b/N) (t r i) σ ∧
          StationReservedCentre D' (cell i.2.2) (hit r i.2.2) ∧
          |t r i - (date D' (hit r i.2.2) - C*b/(2*(N:ℝ)))| ≤ C*b*(k.s:ℝ)^2/(N:ℝ)^3
        have hQ : Q (stationReserved_record T r) := ⟨h₃,hCentre r i.2.2,h₄⟩
        have hrQ : Q r := stationReserved_record_eq T hr ▸ hQ
        exact ⟨h₁,h₂,hrQ.1,hit r i.2.2,hrQ.2.1.1,hrQ.2.1.2,hrQ.2.2⟩
      · rw [hWidth]
        exact (hOrders r).2
  · intro r i
    obtain ⟨h₁,h₂,_,_⟩ := hSlot r i
    exact ⟨by linarith only [hFinish,hσ,h₁],by linarith only [h₂,hσ]⟩
  · intro r hr
    let schedule (r' : Record) := stationRowCommand (k := k) b C
      (fun i => date (P.D (T.estimate r').val) (u r' i))
    change schedule (stationReserved_record T r) = schedule (stationReserved_record T 0)
    exact congrArg schedule ((stationReserved_record_zero T hr).trans
      (stationReserved_record_eq T (stationReserved_zero_record T)).symm)

end QG.Scalar.Measurements.Stations

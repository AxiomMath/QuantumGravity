import QG.Scalar.Measurements.Stations.Writing.StationDataUniform
import QG.Scalar.Measurements.Stations.Recovery.StationDataProduct
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentSplits
import QG.Scalar.Measurements.Stations.Writing.StationTrialRapid
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

/-! Joint comparison on the actual ordinary commands with one rapid tolerance. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open QG.Recognition QG.Witness
open ScalarModel.Stations (groupAt)
open Barriers (modes)
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    {C M ρ B H : ℝ} {η ξ : ℕ → ℝ}

/-- Test the writer and reader on one record and the same arbitrary idle input. -/
def StationDataTest {w : Field x} {Q : Prior e χ b modes} {N : ℕ} {L : ℝ}
    {K Y : Hilbert} {α : Type} [Fintype α] (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    (G : α → ℝ → Op Y) (F : ↥T.records → α → ℝ → Op Y) (b₀ ε : ℝ) : Prop :=
  ∀ (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
    (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y),
    StationSolution (fun s => ∑ i, G i s) 0 W →
    (∀ r, StationSolution (fun s => ∑ i, F r i s) T.finish (D r)) →
    (∀ i, StationSolution (G i) 0 (W₁ i)) →
    (∀ r i, StationSolution (F r i) T.finish (D₁ r i)) →
    ∀ (r : ↥T.records) (t : ℝ), t ∈ Icc T.finish Q.time →
    ∀ E : Op K, ‖E‖ ≤ 1 →
      ‖stationVacuum x R (sandwich (unitaryOp (D r t) * unitaryOp (W b₀)) (R.right.pull E)) -
        (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
          (sandwich (unitaryOp (D₁ r i t) * unitaryOp (W₁ i b₀)) (R.right.pull B))) E‖ ≤ ε

/-- Choose one rapid tolerance for both the full instrument and the data word
at each fixed record, with the same installed writer and reader commands. -/
theorem stationJointComparison_kept (Q : Prior e χ b modes) (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (hb : 0 < b) (hC : 1 ≤ C) (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 < B)
    (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hH : 0 < H) (d : ℕ) (hξ : ∀ N, 0 < ξ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ξ) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots Q k),
      (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
      ∀ {L : ℝ} (hL : 0 < L) (T : PilotPlan w Q N L C)
        (Z : StationAzimuthBasis modes) (q : Finset ℕ),
      (∀ i, Disjoint q (T.bands i).band) → ∀ u : ℝ, 0 < u →
      ∃ P : StationCopies x (stationCopySpaces Z T q u k.s),
      ∀ (β : Q.box) {C₅ : Encoder} {E : Code k C₅} {θ : Q.box}
        (W : Writer w S Q A E θ L C) (D : Reader w S A T),
      StationWriterApart W → StationReaderApart D →
      StationPulseBounds W.h W.σ B → StationPulseBounds D.h D.σ B →
      (∀ i, ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
        N M (η N) (returnedGroup w S (Q.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) →
      (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
        StationBandFrame (Z.space q (stationAzimuthWindow N u i.1)) N M (η N)
          (returnedGroup w S (Q.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
      ∀ {K I V Y : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
        (U : Split K I V) (R : Split x.H V Y) (z : I.E), ‖z‖ = 1 →
      ∃ (I₁ I₂ : Hilbert) (J₁ : Split W.lab.H I₁ Y) (J₂ : Split D.lab.H I₂ Y),
        (∀ B, R.left.pull B = J₁.left.pull (W.lab.split.left.pull B)) ∧
        (∀ B, R.left.pull B = J₂.left.pull (D.lab.split.left.pull B)) ∧
        (∀ B, J₁.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B))) ∧
        (∀ B, J₂.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B))) ∧
        ∀ mask : Mask, StationJointProduct P R T
          (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
          (fun r i s => J₂.left.pull
            (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
          (3*W.σ) (H*(N:ℝ)^d) (ξ N) (ε N) ∧
          StationDataTest R T
            (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
            (fun r i s => J₂.left.pull
              (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
            (3*W.σ) (ε N) := by
  obtain ⟨D₀,hD₀,δ,hδ,hd,hData⟩ := stationDataProduct Q w hΦ a F basis hx hb
    (zero_lt_one.trans_le hC) hρ hM hB hη hr
  have hSum (N : ℕ) : 0 < δ N + ξ N := add_pos (hδ N) (hξ N)
  obtain ⟨ε,hε,he,hBudget⟩ := stationTrialRapid hC (add_pos hD₀ hH) (16+d) hSum
    (station_rapid_add (N := id) hd ht)
  refine ⟨ε,hε,he,?_⟩
  filter_upwards [hData,hBudget,eventually_ge_atTop 1] with N hN hBudgetN hn
  intro k A hRows hCols L hL T Z q hq u hu
  obtain ⟨P⟩ := Z.copies T hq hu k.s basis
  refine ⟨P,?_⟩
  intro β C₅ E θ W D hw hd₀ hpw hpd hfw hfd K I V Y X U R z hz
  obtain ⟨zW,hzW,_⟩ := W.fresh.2
  obtain ⟨zD,hzD,_⟩ := D.initial
  obtain ⟨I₁,I₂,J₁,J₂,⟨z₁,hz₁⟩,⟨z₂,hz₂⟩,h₁,h₂,e₁,e₂⟩ :=
    stationEquipmentSplits W.lab.split D.lab.split X U R
      (W.R.V 0 zW) (((W.R.V 0).norm_map _).trans hzW)
      (D.ports.V 0 zD) (((D.ports.V 0).norm_map _).trans hzD) z hz
  refine ⟨I₁,I₂,J₁,J₂,h₁,h₂,e₁,e₂,?_⟩
  have hSep (A B) : Commute (J₁.left.pull (W.lab.split.right.pull A))
      (J₂.left.pull (D.lab.split.right.pull B)) := by
    rw [e₁,e₂]
    exact stationPrefixIdle_commute (Records.swapLegs R)
      (stationPrefixIdle_commute U (Records.split_commute X A B))
  obtain ⟨hWriter,hReader⟩ := hN A hRows hCols hL P Sum.inl Sum.inl_injective β
  have hw₀ := hWriter W hw hpw hfw J₁ R h₁
  have hOne : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have hMC : D₀*(N:ℝ)^16 ≤ (D₀+H)*(N:ℝ)^(16+d) :=
    mul_le_mul (le_add_of_nonneg_right hH.le) (pow_le_pow_right₀ hOne (by omega))
      (by positivity) (by positivity)
  have hMH : H*(N:ℝ)^d ≤ (D₀+H)*(N:ℝ)^(16+d) :=
    mul_le_mul (le_add_of_nonneg_left hD₀.le) (pow_le_pow_right₀ hOne (by omega))
      (by positivity) (by positivity)
  intro mask
  let writeCommand := stationWriterCommand a F basis hx W β hL
  let readCommand := fun (r : ↥T.records) i s =>
    ∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s
  have hWriteDate : 0 ≤ 3*W.σ := mul_nonneg (by norm_num) W.length.2.2.1.1.le
  have hRead (r : ↥T.records) : StationBandProduct R P Sum.inl
      (fun s => ∑ i, J₂.left.pull (readCommand r i s)) (fun i s => J₂.left.pull (readCommand r i s))
      T.finish Q.time (D₀*(N:ℝ)^16) (δ N) := by
    simpa only [readCommand, Fintype.sum_prod_type, map_sum] using
      hReader D hd₀ hpd r.val r.property (hfd r.val r.property) J₂ R h₂ mask
  refine ⟨P.joint R T W.lab.split D.lab.split J₁ J₂ z₁ hz₁ z₂ hz₂ h₁ h₂ hSep
    writeCommand readCommand hWriteDate hMC
    (show δ N / 2 ≤ δ N + ξ N by linarith only [hδ N,hξ N]) hMH
    (le_add_of_nonneg_left (hδ N).le) (hBudgetN T) hw₀ hRead, ?_⟩
  intro write read writeBand readBand hWrite hReadAll hWriteBand hReadBand r t ht E hE
  refine (P.dataOnlyFor R T W.lab.split D.lab.split J₁ J₂ z₁ hz₁ z₂ hz₂ h₁ h₂ hSep
    writeCommand readCommand hWriteDate hw₀ hRead write read writeBand readBand
    hWrite hReadAll hWriteBand hReadBand r t ht E hE).trans ?_
  have hCard : (1:ℝ) ≤ T.records.card :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨r.val,r.property⟩)
  have hSqrt : 1 ≤ Real.sqrt T.records.card := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hCard
  have hRate : δ N ≤ 8*(δ N + ξ N) := by linarith only [hδ N,hξ N]
  have hCost : 1+2*(D₀*(N:ℝ)^16) ≤ 1+8*((D₀+H)*(N:ℝ)^(16+d)) := by
    have hNonneg : 0 ≤ (D₀+H)*(N:ℝ)^(16+d) := by positivity
    linarith only [hMC,hNonneg]
  have hUpperNonneg : 0 ≤ 8*(δ N + ξ N)*(1+8*((D₀+H)*(N:ℝ)^(16+d))) :=
    mul_nonneg (mul_nonneg (by norm_num) (hSum N).le) (by positivity)
  calc
    2*δ N*(1+2*(D₀*(N:ℝ)^16)) ≤
        2*(8*(δ N + ξ N)*(1+8*((D₀+H)*(N:ℝ)^(16+d)))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hRate hCost (by positivity) (mul_nonneg (by norm_num) (hSum N).le)) (by norm_num)
    _ ≤ 2*(Real.sqrt T.records.card * (8*(δ N + ξ N)*(1+8*((D₀+H)*(N:ℝ)^(16+d))))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hSqrt hUpperNonneg
    _ ≤ ε N := hBudgetN T

/-- With the angular tails and polynomial bounds specified, choose the
tolerance before the scale, apparatus, commands and all choices of idle.
The last pilot input tests individual unitary levels, before readout. -/
theorem stationJointComparison (Q : Prior e χ b modes) (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (hb : 0 < b) (hC : 1 ≤ C) (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 < B)
    (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hH : 0 < H) (d : ℕ) (hξ : ∀ N, 0 < ξ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ξ) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots Q k),
      (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
      ∀ {L : ℝ} (hL : 0 < L) (T : PilotPlan w Q N L C)
        (Z : StationAzimuthBasis modes) (q : Finset ℕ),
      (∀ i, Disjoint q (T.bands i).band) → ∀ u : ℝ, 0 < u →
      ∃ P : StationCopies x (stationCopySpaces Z T q u k.s),
      ∀ (β : Q.box) {C₅ : Encoder} {E : Code k C₅} {θ : Q.box}
        (W : Writer w S Q A E θ L C) (D : Reader w S A T),
      StationWriterApart W → StationReaderApart D →
      StationPulseBounds W.h W.σ B → StationPulseBounds D.h D.σ B →
      (∀ i, ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
        N M (η N) (returnedGroup w S (Q.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) →
      (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
        StationBandFrame (Z.space q (stationAzimuthWindow N u i.1)) N M (η N)
          (returnedGroup w S (Q.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
      ∀ {K I V Y : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
        (U : Split K I V) (R : Split x.H V Y) (z : I.E), ‖z‖ = 1 →
      ∃ (I₁ I₂ : Hilbert) (J₁ : Split W.lab.H I₁ Y) (J₂ : Split D.lab.H I₂ Y),
        (∀ B, R.left.pull B = J₁.left.pull (W.lab.split.left.pull B)) ∧
        (∀ B, R.left.pull B = J₂.left.pull (D.lab.split.left.pull B)) ∧
        (∀ B, J₁.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B))) ∧
        (∀ B, J₂.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B))) ∧
        ∀ mask : Mask, StationJointProduct P R T
          (fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s))
          (fun r i s => J₂.left.pull
            (∑ j, stationReaderCommand a F basis hx D β hL r.val mask (i,j) s))
          (3*W.σ) (H*(N:ℝ)^d) (ξ N) (ε N) := by
  obtain ⟨ε,hε,he,comparison⟩ := stationJointComparison_kept Q w hΦ a F basis hx hb hC hρ hM hB
    hη hr hH d hξ ht
  refine ⟨ε,hε,he,?_⟩
  filter_upwards [comparison] with N hN
  intro k A hRows hCols L hL T Z q hq u hu
  obtain ⟨P,hP⟩ := hN A hRows hCols hL T Z q hq u hu
  refine ⟨P,?_⟩
  intro β C₅ E θ W D hw hd hpw hpd hfw hfd K I V Y X U R z hz
  obtain ⟨I₁,I₂,J₁,J₂,h₁,h₂,e₁,e₂,test⟩ := hP β W D hw hd hpw hpd hfw hfd X U R z hz
  exact ⟨I₁,I₂,J₁,J₂,h₁,h₂,e₁,e₂,fun mask => (test mask).1⟩

end QG.Scalar.Measurements.Stations

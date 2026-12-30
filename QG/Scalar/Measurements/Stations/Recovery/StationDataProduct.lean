import QG.Scalar.Measurements.Stations.Recovery.StationBandProduct
import QG.Scalar.Measurements.Stations.Recovery.StationSwitchBudget
import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand
import QG.Scalar.Measurements.Stations.Writing.StationWriterApart
import QG.Scalar.Measurements.Stations.Readout.StationReaderApart
import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! One rapid comparison on the data bands for the actual stock, dates, records and masks. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    {C M ρ B : ℝ} {η : ℕ → ℝ}

/-- The prefix estimates hold up to every stop on either installation.
All receiving rows with the same band index share one field throughout. -/
theorem stationDataProduct (P : Prior e χ b H) (w : Field x) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    (hb : 0 < b) (hC : 0 < C) (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 < B)
    (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ D > (0:ℝ), ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
      (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
      ∀ {L : ℝ} (hL : 0 < L) {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient}
        [∀ i, CompleteSpace (Z i)] (Q : StationCopies x Z)
        (row : Fin k.s → ι), Function.Injective row → ∀ β : P.box,
      (∀ {C₅ : Encoder} {E : Code k C₅} {θ : P.box} (W : Writer w S P A E θ L C),
        StationWriterApart W → StationPulseBounds W.h W.σ B →
        (∀ i, ∀ s ∈ Icc (-W.σ) W.σ, StationBandFrame (Z (row i)) N M (η N)
          (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) →
        ∀ {I K Y : Hilbert} (J₁ : Split W.lab.H I Y) (R : Split x.H K Y),
        (∀ X, R.left.pull X = J₁.left.pull (W.lab.split.left.pull X)) →
        let G := fun i s => J₁.left.pull (stationWriterCommand a F basis hx W β hL i s)
        StationBandProduct R Q row (fun s => ∑ i, G i s) G 0 (3*W.σ) (D*(N:ℝ)^16) (δ N)) ∧
      ∀ {T : PilotPlan w P N L C} (D₀ : Reader w S A T),
        StationReaderApart D₀ → StationPulseBounds D₀.h D₀.σ B →
        ∀ r ∈ T.records,
        (∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D₀.σ) D₀.σ,
          StationBandFrame (Z (row i.1)) N M (η N)
            (returnedGroup w S (P.z β.val) L (D₀.date r i) (D₀.frame r i) (A.layout.group i) s)) →
        ∀ {I K Y : Hilbert} (J₁ : Split D₀.lab.H I Y) (R : Split x.H K Y),
        (∀ X, R.left.pull X = J₁.left.pull (D₀.lab.split.left.pull X)) → ∀ mask : Mask,
        let G := fun i s => J₁.left.pull (stationReaderCommand a F basis hx D₀ β hL r mask i s)
        StationBandProduct R Q row (fun s => ∑ i, G i s) (fun i s => ∑ j, G (i,j) s)
          T.finish P.time (D*(N:ℝ)^16) (δ N) := by
  have hF : x.F = F.fock c.hbar := by
    unfold Realized.F
    rw [hx]
    rfl
  obtain ⟨K,hK,hCosts⟩ := stationSwitchBudget hb hC hρ hM hB
  let H₀ := max K P.time
  have h₀ : K ≤ H₀ := le_max_left _ _
  have h₁ : P.time ≤ H₀ := le_max_right _ _
  have hH := hK.trans_le h₀
  obtain ⟨δ,hδ,hd,hBand⟩ := stationBandProduct hM hH 16 hη hr
  refine ⟨H₀^2,by positivity,δ,hδ,hd,?_⟩
  filter_upwards [hBand,eventually_gt_atTop 0] with N hN hn
  intro k A hRows hCols L hL ι Z _ Q row hinj β
  obtain ⟨hcw,hcr⟩ := hCosts hn k A.layout hRows hCols
  have budget := mul_le_mul_of_nonneg_right h₀ (pow_nonneg (Nat.cast_nonneg N) 16)
  constructor
  · intro C₅ E θ W hw hp hf I K₁ Y J₁ R hR G
    let H : Fin k.s × Unit → ℝ → Op Y := fun i => G i.1
    let D := fun i : Fin k.s × Unit =>
      B/W.σ*stationSwitchCost (groupAt k i.1 none) M ⌊C*k.m/k.s⌋₊
    have hCost : (∑ i, (B/W.σ*2 + D i)) ≤ H₀*(N:ℝ)^16 := by
      simpa only [Fintype.sum_prod_type,Fintype.sum_unique,D] using
        (hcw W.σ W.length.2.2.1.1 W.length.1).trans budget
    have hApart (i j : Fin k.s) (hij : i ≠ j) (s t : ℝ) :
        StationEquipmentApart R (G i s) (G j t) := by
      apply StationEquipmentApart.idle _ x.o (Cutoffs.vacuumNorm x.D) J₁ R hR
      let U := fun i => stationDateReturn a F basis hx W.lab S (P.z β.val) hL (2*W.σ)
        W.T (groupAt k i none)
      apply StationEquipmentApart.command
      · exact (U i s).equipment
      · exact (U j t).equipment
      · exact hw i j hij s t
    have h := hN R Q row hinj H (fun _ => B/W.σ*2) D
      (fun i => stationWriterCommand_band a F basis hx hF hΦ W β hL i.1 hM.le hp.1
        (hf i.1) J₁ R hR) hCost (fun i j hij _ _ => hApart i j hij) 0 (3*W.σ)
      (by rw [sub_zero]; exact W.length.2.2.2.le.trans h₁)
    simpa only [H,Fintype.sum_prod_type,Fintype.sum_unique] using h
  · intro T D₀ hd₀ hp r hrec hf I K₁ Y J₁ R hR mask G
    let D := fun i : StationRows.Group k A.layout.rows =>
      B/D₀.σ*stationSwitchCost (A.layout.group i) M ⌊C*k.cols⌋₊
    have ht := (T.limits.1.trans (T.limits.2.2 0 r).1).trans_lt
      ((T.arms 0 r).forward.trans_le (T.limits.2.2 0 r).2.1)
    refine hN R Q row hinj G (fun _ => B/D₀.σ*2) D
      (fun i => stationReaderCommand_band a F basis hx hF hΦ D₀ β hL r hrec i hM.le hp.1
        (hf i) J₁ R hR mask) ((hcr D₀.σ D₀.pulseLaw.1 D₀.place.1).trans budget) ?_
      T.finish P.time ((sub_le_self _ ht.le).trans h₁)
    intro i j hij k l s t
    apply StationEquipmentApart.idle _ x.o (Cutoffs.vacuumNorm x.D) J₁ R hR
    let U := fun i => stationDateReturn a F basis hx D₀.lab S (P.z β.val) hL
      (D₀.date r i) (D₀.frame r i) (A.layout.group i)
    apply StationEquipmentApart.command
    · exact (U (i,k) s).equipment
    · exact (U (j,l) t).equipment
    · exact hd₀ mask mask r r (i,k) (j,l) (fun h => hij (congrArg Prod.fst h)) s t

end QG.Scalar.Measurements.Stations

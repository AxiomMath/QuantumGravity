import QG.Scalar.Measurements.Stations.Writing.PilotOrdinaryTotal
import QG.Scalar.Measurements.Stations.Recovery.StationBandProduct
import QG.Scalar.Measurements.Stations.Writing.StationTrialChange
import QG.Scalar.Measurements.Stations.Writing.StationEvolutionApart

/-! The ordinary experiment with a writer, six observations and a programmed reader. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {Q : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {K Y : Hilbert} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]

open Set

/-- The initial time is in scaled lab units. -/
def StationSolution (G : ℝ → Op Y) (a : ℝ) (U : ℝ → Unitary Y Y) : Prop :=
  (∀ v, U a v = v) ∧ ∀ s v, HasDerivAt (fun t => U t v) (G s (U s v)) s

variable [Fintype α]

/-- All paths are chosen before the pilot outcomes. The test and even
the stopping time of the reader may depend on the entire record. -/
def StationJointProduct (P : StationCopies x Z) (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    (G : α → ℝ → Op Y) (F : ↥T.records → α → ℝ → Op Y) (b₀ M δ ε : ℝ) : Prop :=
  ∃ (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
    (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y),
    StationSolution (fun s => ∑ i, G i s) 0 W ∧
    (∀ r, StationSolution (fun s => ∑ i, F r i s) T.finish (D r)) ∧
    (∀ i, StationSolution (G i) 0 (W₁ i)) ∧
    (∀ r i, StationSolution (F r i) T.finish (D₁ r i)) ∧
    ∀ (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H) (he : ∀ i r, T.authorized i r),
      P.pilotLevels R T U M δ →
      ∀ (t : ↥T.records → ℝ), (∀ r, t r ∈ Icc T.finish Q.time) →
      ∀ E : ↥T.records → Op K, (∀ r, ‖E r‖ ≤ 1) →
      ‖(∑ r : ↥T.records, stationVacuum x R
          (sandwich (stationOrdinaryTrial R T U r.val (D r (t r)) (W b₀)) (R.right.pull (E r)))) -
        (∑ r : ↥T.records, pilotCyclicWeight (pilotOrdinaryKernel T U he) r.val •
          (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
            (sandwich (unitaryOp (D₁ r i (t r)) * unitaryOp (W₁ i b₀)) (R.right.pull B))) (E r))‖
        ≤ ε

/-- The original one-field pilot readout is complete after writing any
equipment vector. This calculation does not use the separate-word law. -/
theorem stationOrdinaryTrialMass (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    (U : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H) (he : ∀ i r, T.authorized i r)
    (D : ↥T.records → Unitary Y Y) (W : Unitary Y Y) (z : K.E) :
    ∑ r : ↥T.records, ‖stationOrdinaryTrial R T U r.val (D r) W (R.pair x.o z)‖^2 = ‖z‖^2 := by
  let A := fun r : ↥T.records =>
    ((List.finRange 6).reverse.map (fun i => R.left.pull (stationPilotAtoms T U r.val i))).prod
  change ∑ r, ‖D r (A r (W (R.pair x.o z)))‖^2 = ‖z‖^2
  simp only [LinearIsometryEquiv.norm_map]
  refine (pilotOrdinaryTotal T U he R (W (R.pair x.o z))).trans ?_
  rw [W.norm_map, pairNorm, Cutoffs.vacuumNorm x.D, one_mul]

/-- The two labs may be entangled with each other and with arbitrary
additional idle equipment. Their evolutions are tested on the shared split. -/
theorem StationCopies.joint (P : StationCopies x Z) (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    {Y₁ Y₂ K₁ K₂ I₁ I₂ : Hilbert} (R₁ : Split x.H K₁ Y₁) (R₂ : Split x.H K₂ Y₂)
    (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y)
    (z₁ : I₁.E) (hz₁ : ‖z₁‖ = 1) (z₂ : I₂.E) (hz₂ : ‖z₂‖ = 1)
    (h₁ : ∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X))
    (h₂ : ∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X))
    (hs : ∀ A B, Commute (J₁.left.pull (R₁.right.pull A)) (J₂.left.pull (R₂.right.pull B)))
    (G : α → ℝ → Op Y₁) (F : ↥T.records → α → ℝ → Op Y₂)
    {b₀ M₀ δ₀ M₁ δ₁ M δ ε : ℝ} (hb : 0 ≤ b₀) (hM : M₀ ≤ M) (hδ : δ₀/2 ≤ δ)
    (hM₁ : M₁ ≤ M) (hδ₁ : δ₁ ≤ δ)
    (hε : 2*(Real.sqrt T.records.card * (8*δ*(1+8*M))) ≤ ε)
    (hw : StationBandProduct R P Sum.inl (fun s => ∑ i, J₁.left.pull (G i s))
      (fun i s => J₁.left.pull (G i s)) 0 b₀ M₀ δ₀)
    (hd : ∀ r, StationBandProduct R P Sum.inl (fun s => ∑ i, J₂.left.pull (F r i s))
      (fun i s => J₂.left.pull (F r i s)) T.finish Q.time M₀ δ₀) :
    StationJointProduct P R T (fun i s => J₁.left.pull (G i s))
      (fun r i s => J₂.left.pull (F r i s)) b₀ M₁ δ₁ ε := by
  obtain ⟨W,W₁,wa,wa₁,wd,wd₁,hW⟩ := hw
  unfold StationBandProduct at hd
  choose D D₁ da da₁ dd dd₁ hD using hd
  refine ⟨W,D,W₁,D₁,⟨wa,wd⟩,fun r => ⟨da r,dd r⟩,fun i => ⟨wa₁ i,wd₁ i⟩,
    fun r i => ⟨da₁ r i,dd₁ r i⟩,?_⟩
  intro U he hp t ht E hE
  let l := (Finset.univ : Finset α).toList
  have hSep (r : ↥T.records) (i j : α) (_ : i ≠ j) :
      StationEquipmentApart R (unitaryOp (D₁ r i (t r))) (unitaryOp (W₁ j b₀)) :=
    stationEvolutionApart x.o (Cutoffs.vacuumNorm x.D) R R₂ R₁ J₂ J₁ z₂ hz₂ z₁ hz₁ h₂ h₁
      (fun A B => (hs B A).symm) (F r i) (G j) (D₁ r i) (W₁ j) T.finish 0 (da₁ r i)
      (wa₁ j) (dd₁ r i) (wd₁ j) (t r) b₀
  obtain ⟨hcW,hΔW,_⟩ := hW b₀ ⟨hb,le_rfl⟩
  have hMn := hcW.1.trans hM
  have hδn := hΔW.1.trans hδ
  refine le_trans (P.instrument R T U he l (Finset.nodup_toList _)
    (fun r i => D₁ r i (t r)) (fun i => W₁ i b₀) hSep
    (fun r => stationOrdinaryTrial R T U r.val (D r (t r)) (W b₀))
    (fun z => (stationOrdinaryTrialMass R T U he (fun r => D r (t r)) (W b₀) z).le)
    (δ := 8*δ*(1+8*M)) (by positivity) ?_ E hE) hε
  intro r
  obtain ⟨hcD,hΔD,_⟩ := hD r (t r) (ht r)
  have hPilot : P.pilotLevels R T U M δ := by
    intro i p hr j
    exact ⟨(hp i p hr j).1.mono hM₁, (hp i p hr j).2.mono hδ₁⟩
  exact P.trialChange R T U he r l (D r (t r)) (W b₀) (fun i => D₁ r i (t r))
    (fun i => W₁ i b₀) hPilot (hcD.mono hM) (hcW.mono hM) (hΔD.mono hδ) (hΔW.mono hδ)

end QG.Scalar.Measurements.Stations

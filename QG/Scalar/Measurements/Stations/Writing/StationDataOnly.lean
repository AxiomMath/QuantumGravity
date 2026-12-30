import QG.Scalar.Measurements.Stations.Writing.StationJointProduct

/-! Fixed-record data comparison using a fresh vacuum on each band. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1200000

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationCopyDataNorm from QG.Scalar.Measurements.Stations.Writing.StationTrialChange

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {Q : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {K Y : Hilbert} {α : Type}
    {Z : α ⊕ Fin 6 → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]

open Set

variable [Fintype α]

/-- Compose the writer and a reader at a fixed record, then compare their
vacuum compression with the fold of independent per-band compressions. -/
theorem StationCopies.dataOnly (P : StationCopies x Z) (R : Split x.H K Y) (T : PilotPlan w Q N L C)
    {Y₁ Y₂ K₁ K₂ I₁ I₂ : Hilbert} (R₁ : Split x.H K₁ Y₁) (R₂ : Split x.H K₂ Y₂)
    (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y)
    (z₁ : I₁.E) (hz₁ : ‖z₁‖ = 1) (z₂ : I₂.E) (hz₂ : ‖z₂‖ = 1)
    (h₁ : ∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X))
    (h₂ : ∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X))
    (hs : ∀ A B, Commute (J₁.left.pull (R₁.right.pull A)) (J₂.left.pull (R₂.right.pull B)))
    (G : α → ℝ → Op Y₁) (F : ↥T.records → α → ℝ → Op Y₂)
    {b₀ M₀ δ₀ : ℝ} (hb : 0 ≤ b₀)
    (hw : StationBandProduct R P Sum.inl (fun s => ∑ i, J₁.left.pull (G i s))
      (fun i s => J₁.left.pull (G i s)) 0 b₀ M₀ δ₀)
    (hd : ∀ r, StationBandProduct R P Sum.inl (fun s => ∑ i, J₂.left.pull (F r i s))
      (fun i s => J₂.left.pull (F r i s)) T.finish Q.time M₀ δ₀) :

    ∃ (W : ℝ → Unitary Y Y) (D : ↥T.records → ℝ → Unitary Y Y)
      (W₁ : α → ℝ → Unitary Y Y) (D₁ : ↥T.records → α → ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ i, J₁.left.pull (G i s)) 0 W ∧
      (∀ r, StationSolution (fun s => ∑ i, J₂.left.pull (F r i s)) T.finish (D r)) ∧
      (∀ i, StationSolution (fun s => J₁.left.pull (G i s)) 0 (W₁ i)) ∧
      (∀ r i, StationSolution (fun s => J₂.left.pull (F r i s)) T.finish (D₁ r i)) ∧
      ∀ (r : ↥T.records) (t : ℝ), t ∈ Icc T.finish Q.time →
      ∀ E : Op K, ‖E‖ ≤ 1 →
        ‖stationVacuum x R (sandwich (unitaryOp (D r t) * unitaryOp (W b₀)) (R.right.pull E)) -
          (Finset.univ : Finset α).toList.foldl (fun B i => stationVacuum x R
            (sandwich (unitaryOp (D₁ r i t) * unitaryOp (W₁ i b₀)) (R.right.pull B))) E‖ ≤
          2*δ₀*(1+2*M₀) := by
  obtain ⟨W,W₁,wa,wa₁,wd,wd₁,hW⟩ := hw
  unfold StationBandProduct at hd
  choose D D₁ da da₁ dd dd₁ hD using hd
  refine ⟨W,D,W₁,D₁,⟨wa,wd⟩,fun r => ⟨da r,dd r⟩,fun i => ⟨wa₁ i,wd₁ i⟩,
    fun r i => ⟨da₁ r i,dd₁ r i⟩,?_⟩
  intro r t ht E hE
  let l := (Finset.univ : Finset α).toList
  let J := P.common.install R
  let reads := fun i => D₁ r i t
  let writes := fun i => W₁ i b₀
  let A := unitaryOp (D r t) * unitaryOp (W b₀)
  let install (U : α → Unitary Y Y) :=
    (l.map (fun i => ((P.own (.inl i)).install R).left.pull (unitaryOp (U i)))).prod
  let V := install reads * install writes
  obtain ⟨hcW,hΔW,_⟩ := hW b₀ ⟨hb,le_rfl⟩
  obtain ⟨hcD,hΔD,_⟩ := hD r t ht
  let steps : List (Unitary Y Y × (α → Unitary Y Y)) := [(D r t,reads),(W b₀,writes)]
  let original (p : Unitary Y Y × (α → Unitary Y Y)) := J.left.pull (unitaryOp p.1)
  let copied (p : Unitary Y Y × (α → Unitary Y Y)) := install p.2
  have valid (U : Unitary Y Y) (U₁ : α → Unitary Y Y)
      (hcost : StationWeylCost (originalSectors x) R (unitaryOp U) M₀)
      (hchange : StationColumnChange x R (J.left.pull (unitaryOp U)) (install U₁) (δ₀/2)) :
      ‖original (U,U₁)‖ ≤ 1 ∧ ‖copied (U,U₁)‖ ≤ 1 ∧
        StationWeylCost (originalSectors x) R (original (U,U₁)) M₀ ∧
        StationColumnChange x R (original (U,U₁)) (copied (U,U₁)) (δ₀/2) :=
    ⟨(pullNorm J.left.toOperation _).trans (stationUnitaryNorm _),
      stationCopyDataNorm P R l U₁, P.common.cost R hcost, hchange⟩
  have hSteps (p) (hp : p ∈ steps) :
      ‖original p‖ ≤ 1 ∧ ‖copied p‖ ≤ 1 ∧
        StationWeylCost (originalSectors x) R (original p) M₀ ∧
        StationColumnChange x R (original p) (copied p) (δ₀/2) := by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact valid _ _ hcD hΔD
    · exact valid _ _ hcW hΔW
  have joined := stationCopyList R steps original copied hcW.1 hΔW.1 hSteps
  have hV : ‖V‖ ≤ 1 := by
    simpa only [steps, copied, V, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] using joined.2.1
  have hΔ : StationColumnChange x R (J.left.pull A) V (δ₀*(1+2*M₀)) := by
    have hLength : (steps.length : ℝ) = 2 := by norm_num [steps]
    have hRate : (2:ℝ)*(δ₀/2)*(1+2*M₀) = δ₀*(1+2*M₀) := by ring
    have h := joined.2.2.2
    rw [hLength, hRate] at h
    simpa only [steps, original, copied, A, V, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, stationLeft_mul] using h
  have hApart (i j : α) (_ : i ≠ j) :
      StationEquipmentApart R (unitaryOp (reads i)) (unitaryOp (writes j)) :=
    stationEvolutionApart x.o (Cutoffs.vacuumNorm x.D) R R₂ R₁ J₂ J₁ z₂ hz₂ z₁ hz₁ h₂ h₁
      (fun A B => (hs B A).symm) (F r i) (G j) (D₁ r i) (W₁ j) T.finish 0 (da₁ r i)
      (wa₁ j) (dd₁ r i) (wd₁ j) t b₀
  have hFold : stationVacuum x R (sandwich V (R.right.pull E)) =
      l.foldl (fun B i => stationVacuum x R
        (sandwich (unitaryOp (reads i) * unitaryOp (writes i)) (R.right.pull B))) E := by
    dsimp only [V, install]
    rw [P.pairWords R Sum.inl Sum.inl_injective l (Finset.nodup_toList _)
      (fun i => unitaryOp (reads i)) (fun i => unitaryOp (writes i)) hApart]
    exact P.product R Sum.inl Sum.inl_injective l (Finset.nodup_toList _) _ E
  have hMassA (z : K.E) : (∑ _ : Unit, ‖A (R.pair x.o z)‖^2) ≤ ‖z‖^2 := by
    rw [Fintype.sum_unique]
    change ‖D r t (W b₀ (R.pair x.o z))‖^2 ≤ ‖z‖^2
    rw [(D r t).norm_map, (W b₀).norm_map, pairNorm, Cutoffs.vacuumNorm x.D, one_mul]
  have hMassV (z : K.E) : (∑ _ : Unit, ‖V (R.pair x.o z)‖^2) ≤ ‖z‖^2 := by
    rw [Fintype.sum_unique]
    have hz := V.le_opNorm (R.pair x.o z)
    rw [pairNorm, Cutoffs.vacuumNorm x.D, one_mul] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hz.trans (mul_le_of_le_one_left (norm_nonneg _) hV)) 2
  have hError (z : K.E) :
      (∑ _ : Unit, ‖V (R.pair x.o z) - J.pair (A (R.pair x.o z)) P.common.z‖^2) ≤
        (δ₀*(1+2*M₀)*‖z‖)^2 := by
    rw [Fintype.sum_unique]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.common.reached hΔ z) 2
  have bound := P.common.records R (fun _ : Unit => A) (fun _ => V) hΔ.1
    hMassA hMassV hError (fun _ => E) (fun _ => hE)
  simpa only [Fintype.sum_unique, hFold, ← mul_assoc] using bound

end QG.Scalar.Measurements.Stations

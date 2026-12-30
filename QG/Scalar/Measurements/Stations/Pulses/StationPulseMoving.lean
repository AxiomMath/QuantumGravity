import QG.Scalar.Measurements.Stations.Pulses.StationWaitedAxes
import QG.Scalar.Measurements.Stations.Pulses.StationPulseLift

/-! Motion of the physical exchange at one offset, retaining both number cuts. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open QG.Boson QG.Spectral
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private group_zero from QG.Boson.Propagation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The same lifted Stone group works on both sharp columns. For each
column the outgoing equipment test uses the field at the moving date. -/
theorem stationPulseMoving {M : ℝ} (hM : 1 ≤ M) :
    ∃ L ≥ M, ∀ {c : Constants} {x : Realized c} {w : Field x}
      {ι Key κ : Type} [Fintype κ] {lab : Apparatus x} {T : OscFrame w ι}
      {R : Columns lab.equipment (StationNumberLabel ι Key)}
      {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H} {O : Op lab.H} {cap : ℕ}
      {g : ℝ → AxisIndex ↥I → Amp} {l : ℝ} {K H D Y : Hilbert}
      (sectors : Sectors x.H), x.F = sectors.fock c.hbar →
    StationPulseRow (lab := lab) T R I key F O cap → StationPulseWait lab R l →
    ∀ (J : Split lab.H K Y) (Q : Split x.H H Y) (B : Split lab.equipment D Y),
      (∀ A, Q.left.pull A = J.left.pull (lab.split.left.pull A)) →
      (∀ A, B.left.pull A = J.left.pull (lab.split.right.pull A)) →
    ∀ (a t s δ : ℝ) (U : Return lab T I g) (U' : Return lab T I (fun _ => g s))
      (f : AxisIndex κ → Amp) (A : Matrix (AxisIndex κ) (AxisIndex ↥I) ℝ),
      (∀ i, Amplitude (f i)) → (∀ j, Amplitude (g s j)) →
      (∀ j, g s j =ᵐ[volume] ∑ i, A i j • f i) → ‖A‖ ≤ M →
    ∀ (D₀ : Submodule ℂ x.H.E) (S : AxisIndex κ → Module.End ℂ x.H.E),
      (∀ i z, z ∈ D₀ → S i z ∈ D₀ ∧ Graph (w.freeΦ (Real.sqrt 2 • f i)).operator z (S i z)) →
    ∀ (X : Matrix (AxisIndex κ) (AxisIndex κ) ℝ), Xᵀ = X →
    ∀ {G : Spectrum x.H} {W : ℝ → Unitary x.H x.H}, Stone G W →
      IsGraphCore G.operator (D₀ : Set x.H.E) →
      (∀ z ∈ D₀, Graph G.operator z (stationMomentRaw S X z)) →
      pullOp U'.identify (unitaryOp F) =
        pullOp (stationPrefixIdleLift lab.split (W (-s))).symm (pullOp U.identify (unitaryOp F)) →
    ∀ {d ε : ℝ}, 1 ≤ d → 0 ≤ ε → 1 ≤ d*ε^2 → (I.card:ℝ) ≤ M*d → L*d ≤ (cap:ℝ) →
      let F₀ := stationWaitedExchange J U F l a t
      let O' := stationWaitedCut J U' O l a (t+s)
      ∃ (G' : Spectrum Y) (W' : ℝ → Unitary Y Y), Stone G' W' ∧
      ∀ {α : Type} [Fintype α] {Z : Hilbert}
        (E : Submodule ℂ Z.E) (r : AxisIndex α → Module.End ℂ Z.E),
        (∀ i v, v ∈ E → r i v ∈ E) →
      ∀ (V : Unitary Z Y) (P : Matrix (AxisIndex α) (AxisIndex κ) ℝ)
        (N : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ) (e : ℝ),
        ‖P‖ ≤ M → ‖N‖ ≤ M →
        StationFieldAxes (x := x) Q f E r V P → StationCountAxes R B I E r V N →
        (∀ v ∈ E, ∀ u, J.left.pull (unitaryOp (stationCopyBattery lab l 0 u))
          (V v) = cis (-u*e) • V v) →
        (∀ v ∈ E, Graph G'.operator (V v) (V (stationMomentShift r (P*X*Pᵀ) (e+δ) v))) ∧
        ∀ (C : Matrix (AxisIndex α) (AxisIndex α) ℝ), ‖C‖ ≤ M →
        ∀ {n v b}, StationMomentControl E r C n v b →
          ‖O' (V v) - W' (-s) (F₀ (W' s (V v)))‖ ≤ 2*b*(L*ε)^n := by
  have hM₀ := zero_le_one.trans hM
  have hM₂ : M ≤ M^2 := by nlinarith
  obtain ⟨L,hL,hCounts⟩ := stationPulseCounts (hM.trans hM₂)
  refine ⟨L,hM₂.trans hL,?_⟩
  intro c x w ι Key κ _ lab T R I key F O cap g l K H D Y sectors hs row wait J Q B hQ hB
    a t s δ U U' f A hf hg hA hb D₀ S hS X hX G W hW hD hG hOp d ε hd hε hsize hI hcap F₀ O'
  obtain ⟨G', W', hW', hLift, hGraph⟩ := stationPulseLift lab J Q hQ D₀ S
    (fun i z hz => (hS i z hz).1) X hX hW hD hG l δ
  let F' := stationWaitedExchange J U' F l a (t+s)
  have hMotion (v : Y.E) : F' v = W' (-s) (F₀ (W' s v)) := by
    have h : unitaryOp F' = pullOp (W' s) (unitaryOp F₀) := by
      dsimp only [F', F₀]
      rw [stationWaitedExchange_op, stationWaitedExchange_op, stationWaitedCut, stationWaitedCut,
        hOp, hLift]
    have hv : F' v = (W' s).symm (F₀ (W' s v)) := DFunLike.congr_fun h v
    rw [hv]
    apply (W' s).injective
    rw [LinearIsometryEquiv.apply_symm_apply, response_stone_group hW', add_neg_cancel,
      group_zero (response_stone_group hW')]
  refine ⟨G',W',hW',?_⟩
  intro α _ Z E r hr V P N e hP hN hField hIn hEnergy
  refine ⟨hGraph E r hr V P (hField.weak w hf D₀ S (fun i z hz => (hS i z hz).2))
    e hEnergy,?_⟩
  intro C hC n v b hv
  have hOut := hField.returnedCount sectors hs hf row wait J hQ B hB U' hg A hA a (t+s)
  have hPA : ‖P*A‖ ≤ M^2 := by
    rw [pow_two]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hP hb (norm_nonneg _) hM₀)
  have hCut := (row.cut U' J wait a (t+s)).2
  rw [← hMotion]
  apply hCounts R B I E r C V F' O' N (P*A) cap hd hε hsize
    (hI.trans (mul_le_mul_of_nonneg_right hM₂ (zero_le_one.trans hd))) hcap
    (hC.trans hM₂) (hN.trans hM₂) hPA hr hIn hOut _ hv
  simpa only [hB] using hCut

end QG.Scalar.Measurements.Stations

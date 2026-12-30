import QG.Scalar.BlackHoles.Records.Memory.CompressIso
import QG.Scalar.BlackHoles.Records.Memory.FinalEntropy
import QG.Scalar.BlackHoles.Records.Memory.FullSupport
import QG.Scalar.BlackHoles.Records.Memory.PeakRead
import QG.Scalar.BlackHoles.Records.Memory.RunSizes

/-! Entropy transfer on the occupied output support with an unrestricted environment. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

theorem supported_iso {H K : Hilbert} (V : Iso H K) {P : Op K}
    (hp : IsStarProjection P) (hs : isometry V P = 1) (x : H.E) : P (V x) = V x := by
  have h : ev (V x) P = ⟪x,x⟫_ℂ := by
    change ⟪V.toContinuousLinearMap x, P (V.toContinuousLinearMap x)⟫_ℂ = _
    rw [← sandwichEntry]
    change ⟪x, isometry V P x⟫_ℂ = _
    rw [hs,one_apply_eq_self]
  have hz : ev (V x) (1 - P) = 0 := by
    change ⟪V x,V x - P (V x)⟫_ℂ = _
    rw [inner_sub_right,V.inner_map_map]
    exact sub_eq_zero.mpr h.symm
  rw [projectionEv hp.one_sub,Complex.ofReal_eq_zero] at hz
  have hz' : V x - P (V x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact (sub_eq_zero.mp hz').symm

theorem entropy_occupied_output {H K L N W₀ : Hilbert}
    [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ N.E]
    (J : Split K L W₀) (V : Iso H W₀) (U : Iso N K)
    (hU : isometry V (J.left.pull (projector U)) = 1)
    (ρ : State H) (τ : State K) (ht : Reduced (isometry V ∘ J.left.pull) ρ τ)
    (z : L.E) (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 < η) (hh : η ≤ 1/2)
    (hleak : 1-η ≤ (ρ.read (isometry V (J.right.pull (outer z z)))).re) :
    ∃ s, EntropyRead τ s ∧ |entropy ρ - s| ≤ binaryEntropy η +
      η * Real.log (Module.finrank ℂ H.E * Module.finrank ℂ N.E : ℕ) := by
  obtain ⟨M',D,W,hleft,hright⟩ := compress_supported_isometry J V U
    (supported_iso V (split_left_projection J (projector_star U)) hU)
  obtain ⟨σ,hσ⟩ := channelState (inclusionChannel W) ρ
  have hw : Reduced (isometry W) ρ σ := fun T => by rw [← hσ,inclusion_pull]
  obtain ⟨a,ha⟩ := channelState D.left σ
  obtain ⟨b,hb⟩ := channelState D.right σ
  have hau : Reduced (isometry U) a τ := by
    intro T
    rw [ht,Function.comp_apply,hleft,← ha,hw]
  have henv : 1-η ≤ (b.read (outer z z)).re := by
    rw [← hb,hw,← hright]
    exact hleak
  exact ⟨_,(EntropyRead_isometry U hau _).mpr (finiteEntropy a),
    entropy_isometry_small_leak D W hw (fun T => (ha T).symm) (fun T => (hb T).symm)
      z hz hη hh henv⟩

/-- Apply the actual run's support projection before using its size budget.
The environment may contain the clock and unobserved guides. -/
theorem run_finalEntropy (V : Run Q r) {L N : Hilbert}
    (D : Split Q.tape.H L N) (W : Iso Letters N)
    (hw : ∀ T, V.read.record.pull T = isometry W (D.left.pull T))
    (z : L.E) (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 < η) (hh : η ≤ 1/2)
    (hleak : ∀ ρ : State Letters, 1-η ≤ (ρ.read (isometry W (D.right.pull (outer z z)))).re) :
    Page.finalEntropy V.read
      (binaryEntropy η + η * Real.log (3 * (V.occupiedLabels Finset.univ).card : ℕ)) := by
  intro ρ
  let s := V.occupiedLabels Finset.univ
  let U := fullOccupiedIso s
  have hs : isometry W (D.left.pull (projector U)) = 1 := by
    rw [← hw,fullOccupiedIso_projector V.occupiedRead.coords s]
    exact V.recordOccupied Finset.univ
  obtain ⟨τ,ht⟩ := channelState V.read.record ρ
  have ht' : Reduced (isometry W ∘ D.left.pull) ρ τ := fun T => by
    rw [← ht,hw,Function.comp_apply]
  obtain ⟨t,het,hbound⟩ := entropy_occupied_output D W U hs ρ τ ht' z hz hη hh (hleak ρ)
  refine ⟨τ,_,t,fun T => (ht T).symm,finiteEntropy ρ,het,?_⟩
  change _ ≤ _ + η * Real.log (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) *
    Module.finrank ℂ (EuclideanSpace ℂ ↥s) : ℕ) at hbound
  rwa [finrank_euclideanSpace,finrank_euclideanSpace,Fintype.card_fin,Fintype.card_coe] at hbound

end QG.Scalar.Records

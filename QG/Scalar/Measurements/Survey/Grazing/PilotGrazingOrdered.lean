import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickCoefficients
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiFamily
import QG.Scalar.Fields.Flight.Columns.FlightFrameLocalRows

/-! Quantized optical corrections for the installed pilot, before the choice of scale or ray. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Binding.PressureFillingGateCovariance
open scoped Matrix InnerProductSpace SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Phase" => Space3 × Space3
local notation "Time" => Param × ℝ
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

theorem PilotGrazingLocalRows.mono {n k : ℕ} {S : ℕ × ℕ → ℝ} {l d M E : ℝ}
    {order : ℕ → ℕ} {T : ℕ → ℝ} {y p : Space3} {a : List (Factor)}
    (h : PilotGrazingLocalRows n S l d M k order T y p a) (hME : M ≤ E) :
    PilotGrazingLocalRows n S l d E k order T y p a := by
  intro Z q g f hq hg hf hF m hm he
  obtain ⟨R,D,v,hR,hD,hFit,hRead⟩ := h Z q g f hq hg hf hF m hm he
  exact ⟨R,D,v,hR,hD,hFit.trans (mul_le_mul_of_nonneg_right hME
    ((show Even ((8 : ℕ) + 2) by decide).pow_nonneg _)),hRead⟩

/-- The order of application to the inverse is the reverse of the elimination order. -/
def pilotGrazingCorrections {n : ℕ} (g : Fin n → Param → ℝ → Factor)
    (θ : Param) : List (ℝ → Factor) :=
  (List.finRange n).reverse.map (fun i => g i θ)

/-- Quantize a fixed decaying family on the whole prescribed neighbourhood.
Both ordinary rows use exactly the factors installed on the physical inverse. -/
theorem pilotGrazingOrdered {b τ ρ : ℝ} {center : Param} {u : ℝ}
    (hb : 0 ≤ b) (hτ : 0 < τ) {I : Set (Time)} (hI : IsOpen I)
    (hKI : cthickening ρ (closedBall center u) ×ˢ Icc (-(τ/2)) (τ/2) ⊆ I)
    {s : Time → Function3} (hs : FlightFrameAtInfinity I s 1)
    (hRad : ∀ θ ∈ closedBall center u, ∀ (O : Rot) x, s (θ,0) (O x) = s (θ,0) x)
    {n : ℕ} {C : Fin n → Time → Space3 → Space3 → Mat}
    (hC : ∀ i j k, FlightFrameSeparable I (fun q x p => C i q x p j k) 0)
    (hRot : ∀ θ ∈ closedBall center u, ∀ i (O : Rot) x, ∀ k ∈ sphere (0:Space3) 1,
      ∀ w : Fibre, (C i (θ,0) (O x) (O k)).mulVec ((componentRotation O).mulVec w) =
        (componentRotation O).mulVec ((C i (θ,0) x k).mulVec w)) :
    let K := cthickening ρ (closedBall center u) ×ˢ Icc (-(τ/2)) (τ/2)
    ∃ W ≥ (1:ℝ), ∃ g : Fin n → Param → ℝ → Factor,
      (∀ i, FlightFrameQuantizedMatrix I K (i.val+1)
        (fun q x k => flightFrameAntiSymbol (s q x) (C i q x k)) (g i)) ∧
      let a := pilotGrazingCorrections g
      (∀ β ∈ cthickening ρ (closedBall center u), (a β).length ≤ n ∧
        ∀ t, |t| < τ/2 → ∀ h ∈ a β, FlightFrameShift b W (h t) ∧
          DifferentiableAt ℝ (fun v => (h v).1) t ∧ DifferentiableAt ℝ (fun v => (h v).2) t ∧
          ‖deriv (fun v => (h v).1) t‖ ≤ W ∧ ‖deriv (fun v => (h v).2) t‖ ≤ W) ∧
      (∀ θ ∈ closedBall center u, ∀ q ∈ (a θ).map (fun f => f 0),
        ∀ (O : Rot) (v w : amplitudeSpace),
          frameRep w.val =ᵐ[volume] facePastRotateAmp O (frameRep v.val) →
          frameRep (q.1 w).val =ᵐ[volume] facePastRotateAmp O (frameRep (q.1 v).val)) ∧
      ∀ N : ℕ, ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) →
        ∃ T : ℕ → ℝ, (∀ i, 0 ≤ T i) ∧ ∃ M ≥ (1:ℝ), ∀ E ≥ M, ∀ {l : ℝ}, 2 ≤ l →
        ∀ θ ∈ closedBall center u, ∀ t, |t| < τ/2 →
        ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
          PilotGrazingLocalRows N S l 1 E 0 0 T y p ((a θ).map fun f => f t) := by
  intro K
  have hK : IsCompact K := (isCompact_closedBall center u).cthickening.prod isCompact_Icc
  obtain ⟨W,hW,g,hg,hList⟩ := flight_frame_anti_family hI hK hKI hb hs (C := C) hC
  refine ⟨W,hW,g,hg,?_⟩
  intro a
  have inside (θ : Param) (hθ : θ ∈ closedBall center u) (t : ℝ) (ht : |t| < τ/2) :
      (θ,t) ∈ K := ⟨self_subset_cthickening _ hθ,abs_le.mp ht.le⟩
  refine ⟨?_,?_,?_⟩
  · exact fun β hβ => ⟨(hList β).1.le,fun t ht => (hList β).2.1 t ⟨hβ,abs_le.mp ht.le⟩⟩
  · intro θ hθ
    exact (hList θ).2.2 (hKI (inside θ hθ 0 (by rw [abs_zero]; exact half_pos hτ)))
      (hRad θ hθ) (hRot θ hθ)
  intro N S hS
  obtain ⟨T,hT,M,hM,rows⟩ := flight_frame_local_rows hI hK hKI (List.finRange n).reverse
    (m := fun i => i.val+1)
    (F := fun i q x k => flightFrameAntiSymbol (s q x) (C i q x k))
    (g := g) (fun i _ => ⟨Nat.succ_pos _,hg i⟩) N S hS
  refine ⟨T,hT,M,hM,?_⟩
  intro E hE l hl θ hθ t ht y p hp hp'
  dsimp only [a,pilotGrazingCorrections]
  rw [List.map_map]
  exact (rows θ t (inside θ hθ t ht) hl y p hp hp').mono hE

end QG.Scalar.Measurements.Stations

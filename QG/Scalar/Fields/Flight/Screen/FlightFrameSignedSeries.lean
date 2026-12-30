import QG.Scalar.Fields.Flight.Screen.FlightFrameIdentify
import QG.Scalar.Fields.Flight.Screen.FlightFrameTrack
import QG.Scalar.Fields.Flight.Screen.FlightFramePropagate
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingStrip
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients

/-! Compare both quadratures on the actual prior before converting
the energy tolerance to an error in the station frequency index. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Tensor" => Axis → Axis → Env

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

open QG.Scalar.Laboratory.PilotGrazingAmbient
open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

/-- The full inverse is available for both phases with a single price.
The first phase also keeps its cutoff comparison for the Cartesian
inverse. No rate on the Hamiltonian defect is needed outside the
segment joining the launch and the chosen date. -/
theorem flight_frame_signed_series {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.radius ≤ F.base.radius → e.lift = F.base.lift →
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {R M : ℝ}, 1 ≤ R → 1 ≤ M → ∀ (r : ℕ) (S : ℕ × ℕ → ℝ), (∀ j, 0 ≤ S j) →
    ∃ J ≥ (1:ℝ), ∀ {l Δ t : ℝ}, 16 ≤ l → Δ < τ → |t| < Δ →
    ∀ θ ∈ closedBall center B.r, ∀ {y p : ℝ → Space3}, 1/2 ≤ ‖p t‖ → ‖p t‖ ≤ 2 →
    ∀ {K : ℝ} {n : ℕ} {D : ℝ → Phase → ℂ}
      {G : ℝ → Component → Component → Phase → ℂ} {X : ℝ → Mat} {Z : Amp}
      {u : ℕ → Component → Poly} {f₀ : Component → Env} {q : ℝ → ℕ → Component → Poly}
      {m w : ℝ → amplitudeSpace}, 1 ≤ K → K ≤ M → SmoothEnergy Z →
    PilotGrazingSeriesEvolution l Δ K n r S y p D G X Z u f₀ q m w →
    ∀ {d : ℝ} {order : ℕ → ℕ} {T T' : ℕ → ℝ}, (∀ j, 0 ≤ T j) → (∀ j, 0 ≤ T' j) →
    (∀ s ∈ Icc (-Δ) Δ, PilotGrazingSymbolBounds l d (2*r) 2 order T (D s)) →
    (∀ s ∈ Icc (-Δ) Δ, ∀ i j, PilotGrazingSymbolBounds l d (2*r) 0 order T' (G s i j)) →
    let z := energyData c (seedLabel c χ θ)
    ∀ (Y : ℝ → FrameOp) (B₀ : List (ℝ → Factor)) (U : ℝ → Tangent),
    let a := fun s => B₀.map (fun g => g s)
    let P := fun s => flightFrameInverse (Y s) (a s)
    let j := fun s => frameRep (m s).val
    ∀ {D₀ : ℝ},
    (∀ s, |s| < Δ → FlightFrameLogAt B θ s D₀ (Y s) ∧ FlightFrameAt b R (Y s) (a s) (U s) ∧
      ∀ g ∈ B₀, DifferentiableAt ℝ (fun v => (g v).1) s ∧ DifferentiableAt ℝ (fun v => (g v).2) s) →
    (∀ s ∈ uIcc 0 t, ∀ A : amplitudeSpace,
      FlightFrameSymbol (2*r) S l (y s) (p s) (D s) (G s) (m s) A →
      ∀ e ∈ ({1,Complex.I} : Set ℂ),
        normAmp (flightFrameVelocity c l (P s) (deriv P s) e (m s) A -
          vectorField (F.gradient.linearization (F.flow z s)
            (flightFrameSeed c (U s) l (e • j s)))) ≤ M*(l⁻¹)^8) →
    let v := fun e : ℂ => F.tangent z (flightFrameSeed c (U 0) l (e • Z)) t
    FlightFrameSeries (2*r) S l (y t) (p t) (j t) ∧
    Amplitude (v 1) ∧ normAmp (v 1 - flightFrameRestore c l (P t (m t))) ≤ J*(l⁻¹)^8 ∧
    ∀ e ∈ ({1,Complex.I} : Set ℂ), let w := toEnergy c ((U t).inverse (e • j t))
    Amplitude (v e) ∧ Amplitude w ∧ normAmp (v e - w) ≤ J*(l⁻¹)^8 := by
  obtain ⟨_,_,δ,cap,W,hδ,_,hStrip,hcap,small⟩ := flight_grazing_strip F hτ zero_lt_one
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hRadius hLift hSmall R M hR hM r S hS
  obtain ⟨_,_,_,_,_,kernel,_⟩ := small B hSmall
  obtain ⟨J,hJ,track⟩ := flight_frame_track F B hLift hRadius W hδ hτ hStrip hR hM 8
  obtain ⟨C,_,move⟩ := flight_frame_propagate F B hLift hRadius W hδ hτ hStrip hR hM (2*r) S hS
  refine ⟨max J C,hJ.trans (le_max_left ..),?_⟩
  intro l Δ t hl hΔ ht θ hθ y p hp hp' K n D G X Z u f₀ q m w hK hPrice hZ evolution
    d order T T' hT hT' hD hG z Y B₀ U a P j D₀ motion generator v
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hInv := inv_nonneg.mpr (zero_le_one.trans hl₁)
  have hPow (k : ℕ) : K*(l⁻¹)^k ≤ M*(l⁻¹)^k :=
    mul_le_mul_of_nonneg_right hPrice (pow_nonneg hInv _)
  have hZero : |(0:ℝ)| < Δ := abs_zero.le.trans_lt ((abs_nonneg _).trans_lt ht)
  obtain ⟨_,_,_,g₀,_,_,_,_,_,_,_,_,_,initial,_,graph,_⟩ := evolution.2.2 0 (abs_lt.mp hZero)
  have err (i) := ((graph rfl).2 i).2.trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hK) (pow_nonneg hInv _)) (hPow _) 2)
  have jet (s) (hs : |s| < Δ) := flight_frame_identify hl₁ evolution hs
    (grazingIntegrated_temperate hl₁ hT _ (hD s (Ioo_subset_Icc_self (abs_lt.mp hs))))
    (fun i j => grazingIntegrated_temperate hl₁ hT' _ (hG s (Ioo_subset_Icc_self (abs_lt.mp hs)) i j))
  have curve (s) (hs : |s| < Δ) := And.intro (motion s hs).1
    (And.intro (motion s hs).2.1 (And.intro (motion s hs).2.2 (jet s hs).1))
  have inTime {s : ℝ} (hs : s ∈ uIcc 0 t) : |s| < Δ :=
    abs_lt.mpr (ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht) hs)
  have rate (e : ℂ) (he : e ∈ ({1,Complex.I} : Set ℂ)) (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ A : amplitudeSpace, ‖Complex.I • w s - A‖ ≤ M*(l⁻¹)^10 ∧
        normAmp (flightFrameVelocity c l (P s) (deriv P s) e (m s) A -
          vectorField (F.gradient.linearization (F.flow z s)
            (flightFrameSeed c (U s) l (e • j s)))) ≤ M*(l⁻¹)^8 := by
    obtain ⟨A,hA,_,hErr⟩ := (jet s (inTime hs)).2.2
    exact ⟨A,hErr.trans (hPow _),generator s hs A hA e he⟩
  obtain ⟨hz,hb,hPath⟩ := kernel θ (self_subset_cthickening _ hθ)
  have hθ' : θ ∈ B.V ∩ {θ : Param | 0 < θ.1} := ⟨B.covers hθ, SeedBox.pilot_positive hθ⟩
  have step := track hθ'
  have full := move hθ'
  rw [B.label θ hθ'.1] at step full
  have near := step hz hb hPath hΔ ht hl₁ Y B₀ U m w curve hZ g₀ initial err (by
    simpa only [one_smul] using rate 1 (by simp))
  have series := (jet t ht).2.1
  refine ⟨series,?_,?_,?_⟩
  · simpa only [v,one_smul] using near.1
  · simpa only [v,one_smul] using near.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left J C) (pow_nonneg hInv _))
  intro e he w'
  have hn : ‖e‖ = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with rfl | rfl <;> simp
  obtain ⟨hw,hErr⟩ := full hz hb hPath hΔ ht hl Y B₀ U m w curve hZ g₀ initial err hp hp' series hn (rate e he)
  have hf := (flight_frame_plane c hl₁).1
    (Geometry.DifferenceProof.mapValid (U 0).continuous.2 (amplitude_smul e (X_zero_iff.mp (hZ 0))))
  have hTime : |t| ≤ F.time/δ := by linarith only [ht,hΔ,hτ,hStrip]
  have hv := ((W.interval hδ hz hb).equation _ hf.1 t hTime).1
  exact ⟨X_zero_iff.mp (hv 0),hw,hErr.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hInv _))⟩

end QG.Scalar.Fields

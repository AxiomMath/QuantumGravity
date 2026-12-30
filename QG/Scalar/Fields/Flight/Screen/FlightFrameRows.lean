import QG.Scalar.Fields.Flight.Screen.FlightFrameTensorRaw
import QG.Scalar.Fields.Flight.Screen.FlightFrameSignedRows
import QG.Scalar.Fields.Flight.Screen.FlightFrameBoth
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjectedSeries

/-! Evaluate the correction to the identity before the leading
exponential on the moving series, in both frequency signs. -/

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

open private frame_both_add from QG.Scalar.Fields.Flight.Screen.FlightFrameBoth
open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

/-- Only the change due to inverse-frequency corrections is tested.
The two rows act on the same raw field as the generator. -/
def FlightFrameRows (r : ℕ) (l d M : ℝ) (k : ℕ) (order : ℕ → ℕ) (T : ℕ → ℝ)
    (y p : Space3) (b : List (Factor)) (m : amplitudeSpace) (f : Component → Env) : Prop :=
  ∃ (R : Bool → Component → Component → Phase → ℂ) (D : Bool → Component → Env)
      (a : amplitudeSpace),
    (∀ s i j, PilotGrazingSymbolBounds l d k 0 order T (R s i j)) ∧
    (∀ s i x, D s i x = pilotGrazingLeftRow l y p (R s i) f x) ∧
    ‖b.foldl (fun u r => NormedSpace.exp (-flightFramePart r) u) m - a‖ ≤ M*(l⁻¹)^(r+2) ∧
    let u := fun s z => radialMeshFibreProjection z (fun i => faceFlatComplexFourier (D s i) z)
    ∀ᵐ z ∂volume, ∀ i j, frameRep a.val z (tt i j) =
      frameRep m.val z (tt i j) + (u false + realMate (u true)) z (tt i j)

theorem flight_frame_rows_nil (r : ℕ) {l d M : ℝ} (hl : 1 ≤ l) (hM : 0 ≤ M)
    (k : ℕ) (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i)
    (y p : Space3) (m : amplitudeSpace) (f : Component → Env) :
    FlightFrameRows r l d M k order T y p [] m f := by
  have hl₀ := zero_le_one.trans hl
  refine ⟨0,0,m,?_,?_,?_,?_⟩
  · intro s i j
    refine ⟨contDiff_const,fun n w _ => ?_,fun n w _ => ?_⟩
    · simpa only [Pi.zero_apply,iteratedFDeriv_zero,norm_zero] using hT n
    · simp only [Pi.zero_apply,iteratedFDeriv_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hl₀ _) (hT n)) (by positivity)
  · intro s i x
    simp only [Pi.zero_apply,zero_apply,pilotGrazingLeftRow,SchwartzMap.smulLeftCLM_const,
      zero_smul,faceFlatComplexFourier_eq_grazing,map_zero,
      Finset.sum_const_zero]
  · rw [List.foldl_nil,sub_self,norm_zero]
    exact mul_nonneg hM (by positivity)
  · intro u
    refine .of_forall fun z i j => ?_
    simp only [u,Pi.add_apply,radialMeshFibreProjection,Pi.zero_apply,
      faceFlatComplexFourier_eq_grazing,map_zero,zero_apply,zero_mul,Finset.sum_const_zero,
      realMate,add_zero]

theorem flight_frame_rows (n k : ℕ) {d : ℝ} (hd : 0 < d)
    (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) :
    ∃ U : Set Env, IsCompact U ∧
    ∀ {N r : ℕ} {l M : ℝ}, 1 ≤ l → l ≤ (N:ℝ)^2 →
    ∀ (y p : Space3) (Z : Mat) (q : ℕ → Component → Poly)
      (g : ℕ → Component → Env) (f : Component → Env),
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    (∀ a x, f a x = pilotGrazingSeries l y p Z q n a x) →
    (∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) →
    ∀ {m : amplitudeSpace}, (∀ᵐ z ∂volume, frameRep m.val z =
      radialMeshFibreProjection z (fun a => faceFlatComplexFourier (f a) z)) →
    ∀ {b : List (Factor)}, FlightFrameRows r l d M k order T y p b m f →
    ∃ (a : amplitudeSpace) (H : Bool → Tensor),
      ‖b.foldl (fun u r => NormedSpace.exp (-flightFramePart r) u) m - a‖ ≤ M*(l⁻¹)^(r+2) ∧
      (∀ s i j, H s i j ∈ U) ∧
      let w := fun s z => radialMeshFibreProjection z (pilotGrazingSpectrum N 4 (l^2) y p (H s) z)
      ∀ᵐ z ∂volume, ∀ i j, frameRep a.val z (tt i j) =
        (w false + realMate (w true)) z (tt i j) := by
  obtain ⟨V,hV,raw⟩ := flight_frame_tensor_raw n S hS
  obtain ⟨W,hW,rows⟩ := flight_frame_signed_rows n k hd order T hT S hS
  let add : Env × Env → Env := fun a => a.1 + a.2
  refine ⟨(add '' (V ×ˢ W)) ∪ W,
    ((hV.prod hW).image (continuous_fst.add continuous_snd)).union hW,?_⟩
  intro N r l M hl hN y p Z q g f hg hf hFourier m hm b hRows
  obtain ⟨R,D,a,hR,hD,hFit,hRead⟩ := hRows
  obtain ⟨F,hF,hRaw⟩ := raw hl hN y p Z q g f hg hf
  obtain ⟨G,hG,hOut⟩ := rows N l hl hN y p g f (fun i hi a => (hg i hi a).2) hFourier R hR D hD
  let H : Bool → Tensor := fun s => if s then G true else F + G false
  refine ⟨a,H,hFit,?_,?_⟩
  · intro s i j
    cases s
    · exact Or.inl ⟨(F i j,G false i j),⟨hF i j,hG false i j⟩,rfl⟩
    · exact Or.inr (hG true i j)
  · intro w
    let project := fun H : Tensor => fun z =>
      radialMeshFibreProjection z (pilotGrazingSpectrum N 4 (l^2) y p H z)
    have hadd : w false = project F + project (G false) := by
      funext z j
      change radialMeshFibreProjection z (pilotGrazingSpectrum N 4 (l^2) y p (F+G false) z) j = _
      rw [frame_both_add]
      simp only [project,Pi.add_apply,radialMeshFibreProjection,add_mul,Finset.sum_add_distrib]
    filter_upwards [hRead,hm] with z hz hm' i j
    rw [hz,hOut z i j,hm',hRaw z i j,hadd,add_assoc]
    rfl

end QG.Scalar.Fields

import QG.Scalar.Measurements.Stations.QuantumFields.StationRealNuclear
import QG.Scalar.Measurements.Stations.QuantumFields.StationDyadicHead
import QG.Scalar.Measurements.Stations.QuantumFields.StationDyadicBasis
import QG.Scalar.Measurements.Stations.Recovery.StationBandTight
import QG.Scalar.Measurements.Stations.Recovery.StationUnusedSwap
import QG.Scalar.Measurements.Stations.Recovery.StationUnusedErrors
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull

/-! Uniform incident tightness from the real nuclear bound and the rectangular writer change. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness QG.Canonical.Null QG.Scalar.Laboratory
open private faceUnused_density_norm from QG.Scalar.Measurements.NullFaces.Operators.FaceUnusedSwap

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

def stationIncidentImage (V : Inverse H D positive C) : Set Amp :=
  V.f '' {F | completed D.B F}

theorem stationIncidentImage_valid (V : Inverse H D positive C) :
    ∀ f ∈ stationIncidentImage V, Amplitude f := by
  rintro _ ⟨F,hF,rfl⟩
  exact (V.norm F hF).1

/-- The same two matrices serve all finite families in the unretained band.
The comparison acts on the total energy cut of the original Fock space. -/
def StationWriterChange (w : Field x) (V : Inverse H D positive C) (A : Shear c)
    (white : WhiteBasis) : Prop :=
  ∀ R ≥ (1:ℝ), ∀ d > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
    ∀ T : Between x.H (joint x.H ℕ), ‖T‖ ≤ 1 → (∀ j, faceWriterEntry T j ∈ whole w V L) →
      ∃ A₁ A₀ : Between x.H (joint x.H ℕ), ‖A₁‖ ≤ 1 ∧ ‖A₀‖ ≤ 1 ∧
        ‖A₁ x.o - T x.o‖ ≤ δ ∧
        FaceWriterPrecut (H := x.H) (K := joint x.H ℕ)
          (x.F.energy.P (Iic d)) (amplify ℕ (x.F.energy.P (Iic d))) A₁ A₀ δ ∧
        ∀ j, faceWriterEntry A₀ j ∈ generated (unitaryOp ''
          ((fun f => (stationWickPull_high A hL R).weyl c.hbar
            (faceFockSectors x.F) white f) '' stationIncidentImage V))

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

/-- Fix the dyadic list and its retained energy floor before the scaling
limit. The discarded occupation estimate is simultaneous in the promised
state and the length of the finite discarded list. -/
theorem stationInputTightness (w : Field x) (V : Inverse H D positive C) (hb : 0 < b)
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (N : Submodule ℝ FaceOneBody)
    (hN : IsClosed (N : Set FaceOneBody)) (hTrace : StationRealNuclear c N K m)
    (hImage : ∀ F (hF : completed D.B F),
      Complex.I • faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ N)
    (A : Shear c) (white : WhiteBasis) (hChange : StationWriterChange w V A white) :
    ∀ W > 0, FaceInputTightness w V W := by
  let : CompleteSpace N := hN.completeSpace_coe
  obtain ⟨κ,basis,_⟩ := exists_hilbertBasis ℝ (↥N)
  obtain ⟨P,_,hSwap⟩ := stationUnusedSwap_of_green_tail c
  have hZ := stationIncidentImage_valid V
  have hWriter : ∀ f (hf : f ∈ stationIncidentImage V),
      Complex.I • faceOneBodyOfAmp f (hZ f hf) ∈ N := by
    rintro _ ⟨F,hF,rfl⟩
    exact hImage F hF
  intro W hW
  apply stationInputTightness_of_bandwise w V W
  intro R hR η hη
  have hRpos := zero_lt_one.trans_le hR
  obtain ⟨d,hd,δ,hδ,ε,hε,hCost⟩ := stationUnusedErrors_exists c (c.hbar*W/b) P R K
    (by positivity [c.quantum]) hR hK hη
  obtain ⟨modes,ω,hω⟩ := stationDyadicBasis_exists c.quantum hRpos le_rfl
  obtain ⟨G,hG,hRep,hTail⟩ := hTrace.dyadic_tail hK hRpos hRpos basis
    (stationDyadicHead modes) (stationDyadicHead_mono modes) (stationDyadicHead_dense modes) hε
  obtain ⟨q,hs,hq⟩ := hTail.exists
  obtain ⟨a,ha,M,hUnused⟩ := stationDyadicList_exists c.quantum hRpos le_rfl modes ω hω q
  obtain ⟨hPos,hSupport,hSmall,hOrth⟩ := stationDyadicList_data modes ω hω hUnused
  let occ (n : ℕ) := faceFamilyOccupation x.F M.unused (Finset.range n)
  let γ := Real.pi/2 * faceProjectedSwapError c P (2*d) R
    (fun _ => ((Real.sqrt 2)⁻¹ * ‖G‖) * ε)
  refine ⟨a,ha,M,?_⟩
  have hG₀ := @ContinuousLinearMap.opNorm_nonneg ℝ ℝ N FaceOneBody _ _ _ _
    (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ) G
  have hPrice := hCost ‖G‖ ⟨hG₀,hG⟩
  suffices h : ∀ᶠ L : ℝ in atTop, ∀ ρ ∈ Promise w V L W, ∀ n,
      (ρ.read (occ n)).re ≤ (faceUnusedDisplacementBound (Real.sqrt ((c.hbar*W/b)/d))
        (δ+δ) γ)^2 by
    filter_upwards [h] with L hL ρ hρ n
    exact (hL ρ hρ n).trans hPrice
  apply facePromise_unusedMode w V W occ (fun n => faceFamilyOccupation_projection _ _ _) hd hδ.le
  filter_upwards [hChange R hR d hd δ hδ, eventually_ge_atTop 1] with L hL hL' ρ T _ hT hEq hEntry
  obtain ⟨A₁,A₀,hA₁,hA₀,hClose,hCut,hAlg⟩ := hL (zero_lt_one.trans_le hL') T hT hEntry
  refine ⟨A₁,A₀,hA₁,hA₀,hClose,hCut,fun n => ?_⟩
  have hNorm : ‖T x.o‖ ≤ 1 := by rw [hEq,faceUnused_density_norm]
  have hv : x.o = x.F.o := x.Q.vacuum
  rw [hv]
  rw [hv] at hNorm
  exact hSwap (Finset.range n) x.F M.unusedValid
    (fun i j => by by_cases h : i = j <;> simp [hOrth,h])
    (fun i => ω (q+i.val))
    (fun i => hPos i.val) hR hL' (fun i => hSupport i.val) (fun i => hSmall i.val)
    A white (stationWickPull_high A (zero_lt_one.trans_le hL') R)
    (stationWickPull_high_eval A (zero_lt_one.trans_le hL') R) A₀ hA₀ hd.le
    (T x.F.o) hNorm _ hZ hAlg N hWriter (stationDyadicHead modes q)
    (fun i => stationDyadicHead_orthogonal modes q i.val _ (hUnused i.val))
    G hRep basis hε.le hs hq

end QG.Scalar.Measurements.Stations

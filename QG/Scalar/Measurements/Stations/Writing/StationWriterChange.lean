import QG.Scalar.Measurements.Stations.Writing.StationWriterNative
import QG.Scalar.Measurements.Stations.Writing.StationWriterPrecut
import QG.Scalar.Measurements.Stations.QuantumFields.StationVacuumNuclear

/-! The native writer comparison and uniform input tightness on the prescribed mark. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Geometry QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- The phase-one nuclear space suffices for the comparison of the
whole original writer with a writer in the three-high-leg algebra. -/
theorem stationWriterChange (w : Field x) (V : Inverse H D positive C)
    (S : Sectors x.H) (white b' : WhiteBasis) (A : Shear c)
    (hx : x.θ.boundary = A.boundary S b')
    {K : ℝ} {m : ℕ} {N : Submodule ℝ FaceOneBody}
    (hK : 0 ≤ K) (hTrace : StationRealNuclear c N K m)
    (hImage : ∀ F (hF : completed D.B F), faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ N) :
    StationWriterChange w V A white := by
  apply stationWriterChange_of_precut w V S white b' A hx
  intro R hR d hd δ hδ
  filter_upwards [stationWriterPrecut x.F A white hK hTrace hR hd.le hδ] with L hL
  intro hL' ι _ r f a hf
  have hMem : ∀ g ∈ stationIncidentImage V, ∀ hg : Amplitude g, faceOneBodyOfAmp g hg ∈ N := by
    rintro _ ⟨F,hF,rfl⟩ _
    exact hImage F hF
  exact hL hL' ι r f a (fun i => stationIncidentImage_valid V _ (hf i))
    (fun i => hMem _ (hf i) _)

/-- The prescribed vacuum satisfies the full incident promise test.
Use the real weight at one for the writer change and at i for replacing
the unused modes. The same inverse is used in both steps. -/
theorem SeedBox.vacuum_tight {τ : ℝ} {χ : Test} {hχ : Completion χ} {u : Param}
    (B : SeedBox e hχ b τ u) (G : EinsteinFlow c) (hFlow : e.flow = G.flow)
    (hLift : e.lift = G.base.lift) (hRadius : e.radius ≤ G.base.radius) (ht : e.time ≤ G.time)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ)
    {D₀ : Diamond e b 0} (hd : HEq D₀ (B.D (0,u.2))) (w : Field x) (V : Inverse H D₀ false C)
    (S : Sectors x.H) (white b' : WhiteBasis) (A : Shear c) (hx : x.θ.boundary = A.boundary S b') :
    StationWriterChange w V A white ∧ ∀ W > 0, FaceInputTightness w V W := by
  obtain ⟨K,hK,hSpaces⟩ := B.vacuum_nuclear G hFlow hLift hRadius ht hGreen hτ hd
  obtain ⟨N,_,hN,hImage⟩ := hSpaces 1 norm_one
  have hRead (F : Profile) (hF : completed D₀.B F) :
      faceOneBodyOfAmp (V.f F) (V.norm F hF).1 ∈ N := by
    simpa only [one_smul] using hImage V F hF
  have hChange := stationWriterChange w V S white b' A hx hK.le hN hRead
  obtain ⟨N',hClosed,hN',hWriter⟩ := hSpaces Complex.I Complex.norm_I
  exact ⟨hChange, stationInputTightness w V B.spans.1 hK.le N' hClosed hN' (hWriter V) A white hChange⟩

end QG.Scalar.Measurements.Stations

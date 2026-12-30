import QG.Scalar.Measurements.Stations.QuantumFields.StationWickGauge
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan
import QG.Scalar.Measurements.Stations.Writing.StationWriterContraction
import QG.Scalar.Measurements.Stations.Writing.StationWriterNorm

/-! Polynomial approximation and exact rectangular norm transport on the whole incident space. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Recognition QG.Witness QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 800000


variable {H : Hilbert} {ι : Type} [Fintype ι]

/-- The coefficients and idle coordinates are held fixed as the right
multiplier varies. -/
def stationWickPolynomial (A : FaceWickCubic) (hbar : ℝ) (S : Sectors H)
    (b : WhiteBasis) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) :
    Between H (joint H ℕ) :=
  stationWriterPolynomial (fun g => unitaryOp (A.weyl hbar S b g)) r f a

/-- The finite white span is chosen for all terms at once, including
terms assigned to different rows. -/
theorem stationWickPolynomial_norm (A B : FaceWickCubic) (hbar : ℝ) (S : Sectors H)
    (b : WhiteBasis) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i)) :
    ‖stationWickPolynomial A hbar S b r f a‖ = ‖stationWickPolynomial B hbar S b r f a‖ := by
  have hLe (V W : FaceWickCubic) :
      ‖stationWickPolynomial V hbar S b r f a‖ ≤ ‖stationWickPolynomial W hbar S b r f a‖ := by
    obtain ⟨U,hU⟩ := stationWickGauge_exists V W S b hbar (fun i => shift (f i))
    exact stationWriterPolynomial_norm_le _ _ r f a U fun i =>
      hU (f i) (hf i) (Submodule.subset_span (Set.mem_range_self i))
  exact le_antisymm (hLe A B) (hLe B A)

section Incident

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {d C : ℝ} {D : Diamond e d z} {M : Harmonics} {positive : Bool}

theorem stationWickPolynomial_entry (V : Inverse M D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (b : WhiteBasis) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ)
    (hf : ∀ i, f i ∈ stationIncidentImage V) (j : ℕ) :
    faceWriterEntry (stationWickPolynomial A c.hbar S b r f a) j ∈
      generated (unitaryOp '' ((fun g => A.weyl c.hbar S b g) '' stationIncidentImage V)) := by
  rw [← stationWickSpan_generated V A S b]
  have hMem : faceWriterEntry (stationWickPolynomial A c.hbar S b r f a) j ∈
      (stationWickSpan V A S b).toSubalgebra.toSubmodule := by
    rw [stationWickSpan_toSubmodule, Set.image_image]
    exact stationWriterPolynomial_entry_mem _ _ r f a hf j
  exact fun Q hQ => (hQ _ (Or.inl hMem)).symm

/-- Approximate the original writer on a fixed vector in its original
idle. The polynomial is contractive on the entire Hilbert space. -/
theorem stationWickPolynomial_exists (V : Inverse M D positive C) (A : FaceWickCubic)
    (S : Sectors x.H) (b : WhiteBasis) (T : Between x.H (joint x.H ℕ)) (hT : ‖T‖ ≤ 1)
    (hGen : ∀ j, faceWriterEntry T j ∈
      generated (unitaryOp '' ((fun g => A.weyl c.hbar S b g) '' stationIncidentImage V)))
    (o : x.H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → ℕ) (f : κ → Amp) (a : κ → ℂ),
      (∀ i, f i ∈ stationIncidentImage V) ∧
      ‖stationWickPolynomial A c.hbar S b r f a‖ ≤ 1 ∧
      ‖stationWickPolynomial A c.hbar S b r f a o - T o‖ < δ := by
  rw [← stationWickSpan_generated V A S b] at hGen
  obtain ⟨s,U,hU,hEntries,hRows,hClose⟩ :=
    stationWriterContraction (stationWickSpan V A S b) T hT hGen o hδ
  have hSpan (j : ℕ) : faceWriterEntry U j ∈
      Submodule.span ℂ ((fun g => unitaryOp (A.weyl c.hbar S b g)) '' stationIncidentImage V) := by
    have h : faceWriterEntry U j ∈ (stationWickSpan V A S b).toSubalgebra.toSubmodule := hEntries j
    rw [stationWickSpan_toSubmodule, Set.image_image] at h
    exact h
  obtain ⟨κ,hκ,r,f,a,hf,rfl⟩ := stationWriterPolynomial_exists _ _ U s hSpan hRows
  exact ⟨κ,hκ,r,f,a,hf,hU,hClose⟩

end Incident

end QG.Scalar.Measurements.Stations

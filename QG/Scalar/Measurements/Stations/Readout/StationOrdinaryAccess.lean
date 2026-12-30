import QG.Scalar.Measurements.Stations.Recovery.StationCompressionAccess
import QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns
import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

/-! Common ordinary Fock tests on a family of incident labels. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private areaOrdinaryWeyl_mul from QG.Scalar.Measurements.Area.Resolvent.AreaWeylTrialColumns
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

set_option autoImplicit false

variable {H : Hilbert} {hbar : ℝ} {α ι : Type}

/-- The exact symplectic complement in the ambient amplitude space. -/
def stationExterior (D : Set Amp) : Set Amp :=
  {g | Amplitude g ∧ ∀ f ∈ D, (pairAmp g f).im = 0}

theorem stationOrdinaryAccess_commute (F : Fock H hbar) (D : Set Amp)
    (hD : ∀ f ∈ D, Amplitude f) :
    generated (unitaryOp '' (F.D '' D)) ⊆ commutant (unitaryOp '' (F.D '' stationExterior D)) := by
  have hPair (f : Amp) (hf : f ∈ D) (g : Amp) (hg : g ∈ stationExterior D) :
      Commute (unitaryOp (F.D g)) (unitaryOp (F.D f)) := by
    have h := hg.2 f hf
    have hp : pairAmp f g = pairAmp g f := sub_eq_zero.mp (by rw [pair_skew, h]; simp)
    apply ContinuousLinearMap.ext
    intro v
    change F.D g (F.D f v) = F.D f (F.D g v)
    rw [areaOrdinaryWeyl_mul F hg.1 (hD _ hf), areaOrdinaryWeyl_mul F (hD _ hf) hg.1,
      real_phase hp, real_phase hp.symm, add_comm g f]
  rintro T hT _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  apply hT
  rintro _ (⟨_, ⟨f, hf, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)
  · exact hPair _ hf _ hg
  · exact (patch_adjoint_commute_left _ _ (hPair _ hf _ hg).symm).symm

/-- Apply both orders of access to arbitrary profile indices. All
complement conditions are on the untransported incident amplitudes. -/
theorem stationOrdinaryAccess (l : Filter α) (F : Fock H hbar) (f : ι → Amp)
    (A : Set ι) (hA : ∀ i ∈ A, Amplitude (f i)) (N : α → Algebra H)
    (hN : ∀ᶠ t in l, generated (N t) = N t)
    (hIn : ∀ i ∈ A, ∃ U : α → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U t) ∈ N t) ∧ ∀ v, Tendsto (fun t => U t v) l (𝓝 (F.D (f i) v)))
    (hOut : ∀ g : Amp, Amplitude g → (∀ i ∈ A, (pairAmp g (f i)).im = 0) →
      ∃ U : α → Unitary H H, (∀ᶠ t in l, unitaryOp (U t) ∈ commutant (N t)) ∧
        ∀ v, Tendsto (fun t => U t v) l (𝓝 (F.D g v)))
    {n : ℕ} (I : Iso (Dits n) H) {ε δ : ℝ} (hδ : ε < δ)
    (hCP : StationFiniteCP I (generated (unitaryOp '' (F.D '' (f '' A))))
      (commutant (unitaryOp '' (F.D '' stationExterior (f '' A)))) ε) :
    let M := commutant (unitaryOp '' (F.D '' stationExterior (f '' A)))
    ∀ᶠ t in l, CompressedFaceAccess I M (N t) δ ∧ CompressedFaceAccess I (N t) M δ := by
  refine stationCompressionAccess l I _ _ N (stationOrdinaryAccess_commute F _ ?_) hN ?_ ?_ hδ hCP
  · rintro _ ⟨i, hi, rfl⟩
    exact hA i hi
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact hIn i hi
  · rintro _ ⟨g, hg, rfl⟩
    exact hOut g hg.1 (fun i hi => hg.2 _ ⟨i, hi, rfl⟩)

end QG.Scalar.Measurements.Stations

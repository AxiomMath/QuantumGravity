import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! The two additive phases in the Wick average respect the regional Fock split. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic.BandFockProduct Canonical.BH.Driven
open Scattering (fock_energy_bounded_wave)
open Scattering.RadialRegistration (base)
open private shellParts shellParts_preserving from QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorWave
open private countSpectralPhase from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private countDiagonal_commute from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem hiddenPhase_wave (c : Constants) (A : Spectrum completedHilbert)
    (hA : A = (base c).F.energy ∨ A = (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors) :
    ∃ w : Space3 → ℝ, ∀ t n v, ∀ᵐ k ∂volume,
      completedSectors.wave n (A.bounded (wave t) v) k =
        wave t (∑ i : Fin n, w (k i)) • completedSectors.wave n v k := by
  rcases hA with rfl | rfl
  · refine ⟨fun k => c.hbar * ‖k‖, fun t n v => ?_⟩
    change ∀ᵐ k ∂volume,
      (base c).F.wave n ((base c).F.energy.bounded (wave t) v) k =
        wave t (∑ i : Fin n, c.hbar * ‖k i‖) • (base c).F.wave n v k
    simpa only [freeTotal_time] using fock_energy_bounded_wave (base c).F (waveBB t) n v
  · exact ⟨fun k => (c.hbar * ‖k‖)^2,
      fun t n v => (relativeEntry_countSquareEnergy c.hbar).spectral_bounded
        completedSectors (waveBB t) n v⟩

private theorem hiddenPhase_parts {a b n : ℕ} (h : a + b = n)
    (π : Equiv.Perm (Fin n)) (w : Space3 → ℝ) (k : Shell n) (t : ℝ) :
    wave t (∑ i, w (k i)) =
      wave t (∑ i, w ((shellParts h π k).1 i)) *
        wave t (∑ i, w ((shellParts h π k).2 i)) := by
  subst n
  have hsum : (∑ i, w (k i)) =
      (∑ i, w ((shellParts rfl π k).1 i)) + ∑ i, w ((shellParts rfl π k).2 i) := by
    rw [← Equiv.sum_comp π (fun i => w (k i)), Fin.sum_univ_add]
    rfl
  rw [hsum]
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

/-- The physical-energy and squared one-particle energy phases act on both
sides of the regional Fock join and preserve the two support regions. -/
theorem newton_hidden_phase_join (c : Constants) (A : Spectrum completedHilbert)
    (hA : A = (base c).F.energy ∨ A = (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors)
    {V : Set Space3} (hV : MeasurableSet V) (t : ℝ)
    {u v : (base c).H.E} (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v) :
    let P : Unitary (base c).H (base c).H := countSpectralPhase A t
    ∃ (hu' : InRegion (base c) Vᶜ (P u)) (hv' : InRegion (base c) V (P v)),
      P (join hV hu hv) = join hV hu' hv' := by
  intro P
  obtain ⟨w, hWave⟩ := hiddenPhase_wave c A hA
  have hP (n : ℕ) (z : (base c).H.E) : ∀ᵐ k ∂volume,
      (base c).F.wave n (P z) k =
        wave t (∑ i : Fin n, w (k i)) • (base c).F.wave n z k :=
    hWave t n z
  have hRegion {U : Set Space3} {z : (base c).H.E} (hz : InRegion (base c) U z) :
      InRegion (base c) U (P z) := by
    intro n
    filter_upwards [hz n, hP n z] with k hk hp σ hσ
    exact hk σ (fun hz => hσ (by rw [hp, Pi.smul_apply, hz, smul_zero]))
  let hu' := hRegion hu
  let hv' := hRegion hv
  refine ⟨hu', hv', completedSectors.ext ?_⟩
  intro n
  let cut (l : Fin (n+1)) : l.val + (n-l.val) = n :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt)
  have hLeft (l : Fin (n+1)) (π : Equiv.Perm (Fin n)) : ∀ᵐ k : Shell n ∂volume,
      (base c).F.wave l.val (P u) (shellParts (cut l) π k).1 =
        wave t (∑ i, w ((shellParts (cut l) π k).1 i)) •
          (base c).F.wave l.val u (shellParts (cut l) π k).1 :=
    (shellParts_preserving (cut l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (hP l.val u))
  have hRight (l : Fin (n+1)) (π : Equiv.Perm (Fin n)) : ∀ᵐ k : Shell n ∂volume,
      (base c).F.wave (n-l.val) (P v) (shellParts (cut l) π k).2 =
        wave t (∑ i, w ((shellParts (cut l) π k).2 i)) •
          (base c).F.wave (n-l.val) v (shellParts (cut l) π k).2 :=
    (shellParts_preserving (cut l) π).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (hP (n-l.val) v))
  change (base c).F.wave n (P (join hV hu hv)) =ᵐ[volume]
    (base c).F.wave n (join hV hu' hv')
  filter_upwards [hP n (join hV hu hv), join_wave hV hu hv n, join_wave hV hu' hv' n,
    ae_all_iff.mpr fun l => ae_all_iff.mpr (hLeft l),
    ae_all_iff.mpr fun l => ae_all_iff.mpr (hRight l)] with k hp hJoin hJoin' hL hR
  rw [hp, hJoin, hJoin']
  funext σ
  simp only [Pi.smul_apply, smul_eq_mul, tensorWave, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π _ => ?_
  have h₁ := hL l π
  have h₂ := hR l π
  have hPhase := hiddenPhase_parts (cut l) π w k t
  simp only [shellParts, Function.comp_def] at h₁ h₂ hPhase
  simp only [Function.comp_def]
  rw [h₁, h₂, hPhase]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The total-energy phase on a joined state. -/
theorem newton_hidden_energy_phase_join (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (t : ℝ) {u v : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v) :
    let P := countSpectralPhase (base c).F.energy t
    ∃ (hu' : InRegion (base c) Vᶜ (P u)) (hv' : InRegion (base c) V (P v)),
      P (join hV hu hv) = join hV hu' hv' :=
  newton_hidden_phase_join c _ (Or.inl rfl) hV t hu hv

/-- The phase of the sum of the squared one-particle energies on a joined state. -/
theorem newton_hidden_square_phase_join (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (t : ℝ) {u v : (base c).H.E}
    (hu : InRegion (base c) Vᶜ u) (hv : InRegion (base c) V v) :
    let P := countSpectralPhase ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors) t
    ∃ (hu' : InRegion (base c) Vᶜ (P u)) (hv' : InRegion (base c) V (P v)),
      P (join hV hu hv) = join hV hu' hv' :=
  newton_hidden_phase_join c _ (Or.inr rfl) hV t hu hv

/-- Both phases commute with exact number projections and every measurable
free-energy projection. -/
theorem newton_hidden_phase_project (c : Constants) (A : Spectrum completedHilbert)
    (hA : A = (base c).F.energy ∨ A = (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors)
    (t : ℝ) (v : (base c).H.E) :
    let P := countSpectralPhase A t
    (∀ n : ℕ, (base c).F.number.P {(n : ℝ)} (P v) = P ((base c).F.number.P {(n : ℝ)} v)) ∧
      (∀ D : Set ℝ, MeasurableSet D →
        (base c).F.energy.P D (P v) = P ((base c).F.energy.P D v)) := by
  obtain ⟨w, hWave⟩ := hiddenPhase_wave c A hA
  exact ⟨fun n => countDiagonal_commute completedSectors ShellObservable.number
    (measurableSet_singleton (n : ℝ)) hWave t v,
    fun _ hD => countDiagonal_commute completedSectors (ShellObservable.charge c.hbar)
      (measurable_fst hD) hWave t v⟩

end QG.Scalar.Fields

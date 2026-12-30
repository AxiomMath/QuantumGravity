import QG.Scalar.Fields.Flight.Optics.FlightEnergyFull
import QG.Scalar.Fields.Flight.Optics.FlightAffineComparison
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Transfer a compact flat profile through a local comparison of Cauchy
data. The reverse identity is needed only on the specified profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private annular_toEnergy pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Local comparison at energy order only. The skew transpose is tested
on smooth annular directions. Both cutoffs may act outside the ball. -/
def FlightEnergyMatch (c : Constants) (M : ℝ) (g : Amp) (r : Amp → ℝ) : Prop :=
  ∃ T U : Amp → Amp, BoundedReal T ∧ BoundedReal U ∧
    (∀ f, Amplitude f → normAmp (T f) ≤ M * normAmp f) ∧
    (∀ f, Amplitude f → normAmp (U f) ≤ M * normAmp f) ∧
    (∀ v w, Annular v → Annular w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im) ∧
    U (T (toEnergy c g)) =ᵐ[volume] toEnergy c g ∧
    ∀ z, Annular z → r z = (pairAmp z (toAmp c (T (toEnergy c g)))).im

private theorem probe_bounds_of_pair {B M : ℝ} {F : Amp → FaceAffineL2 B} {a : FaceAffineL2 B}
    {v : Amp} {d : ℝ} (hM : 0 ≤ M) (hv : Amplitude v) (hu : normAmp v ≤ M * d)
    (hl : d ≤ M * normAmp v) (he : ∀ z, Annular z → ⟪a,F z⟫_ℝ = (pairAmp z v).im) :
    FlightProbeBounds M F a d := by
  have hPair z (hz : Annular z) : |⟪a,F z⟫_ℝ| = |(pairAmp v z).im| := by
    rw [he z hz,← pair_conj v z,Complex.conj_im,abs_neg]
  constructor
  · intro z hz
    rw [hPair z hz]
    exact (Complex.abs_im_le_norm _).trans ((pair_bound hv hz.1).trans
      (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)))
  intro R hR h
  refine hl.trans (mul_le_mul_of_nonneg_left
    (Geometry.normAmp_le_of_annular_im_bound hv hR ?_) hM)
  intro z hz
  rw [← hPair z hz]
  exact h z hz

/-- One exact unweighted intertwining supplies both norms. In particular
there is no extra propagation assumption at half derivative order. -/
theorem flight_probe_transport (c : Constants) {B M : ℝ} {F : Amp → FaceAffineL2 B}
    {a : FaceAffineL2 B} {g : Amp} (hM : 0 < M) (hg : Amplitude g)
    (hy : Amplitude (toEnergy c g))
    (h : FlightEnergyMatch c M g fun z => ⟪a,F z⟫_ℝ) :
    FlightProbeBounds M F a (normAmp g) ∧
      FlightProbeBounds M (F ∘ toEnergy c) a (normAmp (toEnergy c g)) := by
  obtain ⟨T,U,hT,hU,ht,hu,hs,hid,hTest⟩ := h
  let y := toEnergy c g
  have hy₀ : Amplitude (toAmp c y) := amplitude_ae hg (toAmp_toEnergy c g).symm
  have hrev (v w : Amp) (hv : Annular v) (hw : Annular w) :
      (pairAmp (toAmp c (U v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (T w))).im := by
    rw [← pair_conj (toAmp c w),← pair_conj (toAmp c (T w)),Complex.conj_im,Complex.conj_im,
      hs w v hw hv]
  have hv := mapValid hT hy
  obtain ⟨hv₀,hUpper⟩ := flight_energy_full c hM hT hU ht hu hs hy hy₀
  have hLower := (flight_energy_full c hM hU hT hu ht hrev hv hv₀).2
  have he : toAmp c (U (T y)) =ᵐ[volume] g := by
    refine EventuallyEq.trans ?_ (toAmp_toEnergy c g)
    filter_upwards [hid] with k hk
    simp only [y,toAmp,weightedAmp,hk]
  rw [normCongr he] at hLower
  rw [normCongr (toAmp_toEnergy c g)] at hUpper
  refine ⟨probe_bounds_of_pair hM.le hv₀ hUpper hLower hTest,
    probe_bounds_of_pair hM.le hv (ht _ hy) ((normCongr hid).symm.trans_le (hu _ hv)) ?_⟩
  intro z hz
  refine (hTest _ (annular_toEnergy c hz)).trans ?_
  rw [pair_toEnergy_left,
    realFrame_pair_congr EventuallyEq.rfl (toEnergy_toAmp c _)]

end QG.Scalar.Fields

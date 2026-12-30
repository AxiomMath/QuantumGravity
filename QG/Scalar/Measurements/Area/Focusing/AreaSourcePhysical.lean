import QG.Scalar.Measurements.Area.Focusing.AreaSourceWindow
import QG.Scalar.Measurements.Area.Focusing.AreaReadout
import QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleEnergy
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-! Physical source probes, the exact blank domain, and the nested reads. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.AreaSource QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Laboratory

open private areaProbe_off_mode from QG.Scalar.Measurements.Area.Focusing.AreaProbe

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band} {Y : Profile}

private theorem areaSource_singleProbe_data (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo - I.A) (hRight : δ < I.B - A.hi)
    (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex) :
    ContDiff ℝ ∞ (A.probe δ t j j) ∧ tsupport (A.probe δ t j j) ⊆ I.range := by
  have h := areaProbe_smoothList A hδ hLeft hRight ht j
  obtain ⟨_, _, hI, hK⟩ := h.1
  exact ⟨contDiff_infty.mpr (h.2.1 j), (hK j).trans hI⟩

/-- The source window samples the checked explicit polar column of the frozen inverse. -/
theorem areaSourceProbe_polar_inverse_eq (B : QG.Canonical.Null.FlatInverse e H I)
    (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo - I.A) (hRight : δ < I.B - A.hi) (ht : t ∈ Icc A.lo A.hi) (j : Fin 5) :
    B.test (A.probe δ t (polarQuadrupoleMode j)) =ᵐ[volume]
      polarQuadrupoleAmplitude c H I j (A.probe δ t (polarQuadrupoleMode j) (polarQuadrupoleMode j)) := by
  let g := A.probe δ t (polarQuadrupoleMode j) (polarQuadrupoleMode j)
  have he : A.probe δ t (polarQuadrupoleMode j) = polarQuadrupoleProfile j g := by
    funext k
    by_cases hk : k = polarQuadrupoleMode j
    · subst k
      simp [polarQuadrupoleProfile, g]
    · rw [areaProbe_off_mode A δ t hk]
      simp [polarQuadrupoleProfile, hk]
  obtain ⟨hg,hgS⟩ := areaSource_singleProbe_data A hδ hLeft hRight ht (polarQuadrupoleMode j)
  change _ =ᵐ[volume] polarQuadrupoleAmplitude c H I j g
  rw [he]
  exact polarQuadrupoleAmplitude_inverse_eq B j hg hgS

/-- The odd source probe uses the original odd quadrupole column on that same window. -/
theorem areaSourceProbe_odd_inverse_eq (B : QG.Canonical.Null.FlatInverse e H I)
    (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo - I.A) (hRight : δ < I.B - A.hi) (ht : t ∈ Icc A.lo A.hi) (j : Fin 5) :
    B.test (A.probe δ t (oddQuadrupoleMode j)) =ᵐ[volume]
      oddQuadrupoleAmplitude c H I j (A.probe δ t (oddQuadrupoleMode j) (oddQuadrupoleMode j)) := by
  let g := A.probe δ t (oddQuadrupoleMode j) (oddQuadrupoleMode j)
  have he : A.probe δ t (oddQuadrupoleMode j) = oddQuadrupoleProfile j g := by
    funext k
    by_cases hk : k = oddQuadrupoleMode j
    · subst k
      simp [oddQuadrupoleProfile, g]
    · rw [areaProbe_off_mode A δ t hk]
      simp [oddQuadrupoleProfile, hk]
  obtain ⟨hg,hgS⟩ := areaSource_singleProbe_data A hδ hLeft hRight ht (oddQuadrupoleMode j)
  change _ =ᵐ[volume] oddQuadrupoleAmplitude c H I j g
  rw [he]
  exact oddQuadrupoleAmplitude_inverse_eq B j hg hgS

/-- The remaining physical supplier is the blank's spectral square domain
for the actual dilated probe. This is equivalent to the shift clause at
the exact signed slope. -/
theorem areaSourceProbe_shift_iff_square_domain (B : QG.Canonical.Null.FlatInverse e H I)
    (w : Field x) (A : Window I Y) (hY : smoothList Y I.range)
    {L δ t : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hLeft : δ < A.lo - I.A)
    (hRight : δ < I.B - A.hi) (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex) :
    let D := w.Φ (dilate L (B.test (A.probe δ t j)))
    Shift D (w.W (dilate L (B.test Y)) x.o) (A.slope δ j t) ↔
      x.o ∈ (D.mult (fun v : ℝ => ((v^2 : ℝ) : ℂ))).domain := by
  intro D
  rw [← fieldLaw_fourth_iff_square_domain D x.o]
  exact ⟨And.left, areaProbe_areaSource_shift B w A hY hL hδ hLeft hRight ht j⟩

/-- The physical probes and both nested readout limits follow on the same
window from the blank-square supplier. -/
theorem areaSourceProbe_and_reads_of_square_domain (B : QG.Canonical.Null.FlatInverse e H I)
    (w : Field x) (A : Window I Y) (hY : smoothList Y I.range) (S : Set Species)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hLeft : δ < A.lo - I.A) (hRight : δ < I.B - A.hi)
    (hBlank : ∀ j, j.type ∈ S → ∀ t ∈ Icc A.lo A.hi,
      x.o ∈ ((w.Φ (dilate L (B.test (A.probe δ t j)))).mult
        (fun v : ℝ => ((v^2 : ℝ) : ℂ))).domain) :
    (∀ j, j.type ∈ S → ∀ t ∈ Icc A.lo A.hi,
      let f := dilate L (B.test (A.probe δ t j))
      smoothList (A.probe δ t j) I.range ∧ Amplitude f ∧
        Shift (w.Φ f) (w.W (dilate L (B.test Y)) x.o) (A.slope δ j t)) ∧
    (∀ J p, p ∈ Icc (0 : ℝ) 1 → ∀ ρ : State x.H, prepare (Y := Y) w B.test L p ρ →
      ∃ read : ℕ → ℝ,
        (∀ N, Tendsto (quadrature w B.test A L δ (areaSourceLines S J) ρ N) atTop (𝓝 (read N))) ∧
        Tendsto read atTop (𝓝 (p * resolved c A δ (areaSourceLines S J)))) := by
  have hShift (j : ModeIndex) (hj : j.type ∈ S) (t : ℝ) (ht : t ∈ Icc A.lo A.hi) :=
    (areaSourceProbe_shift_iff_square_domain B w A hY hL hδ hLeft hRight ht j).2 (hBlank j hj t ht)
  constructor
  · intro j hj t ht
    have hProbe := areaProbe_smoothList A hδ hLeft hRight ht j
    exact ⟨hProbe, dilate_valid hL (B.finite _ hProbe).1, hShift j hj t ht⟩
  · intro J p _ ρ hρ
    exact source_quadrature_limits A hδ hY (areaSourceLines S J) hρ
      (fun j hj t ht => hShift j (mem_areaSourceLines.mp hj).1 t ht)


end QG.Scalar.Laboratory

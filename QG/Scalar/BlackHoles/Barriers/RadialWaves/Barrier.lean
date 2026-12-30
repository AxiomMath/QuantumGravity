import QG.Scalar.BlackHoles.Barriers.RadialWaves.RadialWave
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Darboux
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! The exterior barrier, with the same coefficients for every coherent input.
The scalar and axial equations use the Volterra series. The even equation uses
the first order Darboux transform on the axial solution. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

def centrifugal (l : ℕ) : ℝ := (l : ℝ) * (l+1)

def radialCorrection (s : Species) : ℝ :=
  if s = .scalar then 2 else -6

def amplitudeA (s : Species) (l : ℕ) (z : ℝ) : ℂ :=
  (outgoing (centrifugal l) (radialCorrection s) z).1

def amplitudeB (s : Species) (l : ℕ) (z : ℝ) : ℂ :=
  let b := (outgoing (centrifugal l) (radialCorrection s) z).2 * phaseFactor z
  if s = .polar then b * twist l z else b

theorem radialPotential_eq {s : Species} (hs : s ≠ .polar) (l : ℕ) (x : ℝ) :
    radialPotential (centrifugal l) (radialCorrection s) x = radialV s l (radius x) := by
  cases s <;> simp_all [radialPotential, radialCorrection, centrifugal, radialV,
    neg_div, sub_eq_add_neg]

/-- All entries including current conservation are constructed before packaging. -/
def directJost {s : Species} (hs : s ≠ .polar) (l : ℕ) {z : ℝ} (hz : 0 < z) :
    Jost s l z := by
  let a := centrifugal l
  let c := radialCorrection s
  obtain ⟨hc, he⟩ := radialWave_equation a c hz
  obtain ⟨hi, ho⟩ := radialWave_limits a c hz
  have hb : amplitudeB s l z = (outgoing a c z).2 * phaseFactor z := by
    simp only [amplitudeB, ite_eq_right hs, a, c]
  refine ⟨radialWave a c z, amplitudeA s l z, amplitudeB s l z, ⟨hc, ?_⟩, hi, ?_, ?_⟩
  · intro r hr
    simpa only [a, c, radialPotential_eq hs, radius_tortoise hr] using he (tortoise r)
  · rw [hb]
    exact ho
  · rw [hb]
    exact flux hz hc he hi ho

theorem all_solutions (s : Species) (l : ℕ) (hs : validMode s l) (z : ℝ) (hz : 0 < z) :
    ∃ f : Jost s l z, amplitudeA s l z = f.A ∧ amplitudeB s l z = f.B := by
  by_cases hp : s = .polar
  · subst s
    obtain ⟨g, ha, hb⟩ := polarJost (hs (by decide)) hz
      (directJost (s := .odd) (by decide) l hz)
    exact ⟨g, ha.symm, hb.symm⟩
  · exact ⟨directJost hp l hz, rfl, rfl⟩

theorem amplitude_smooth (s : Species) (l j : ℕ) :
    ContDiffOn ℝ j (amplitudeA s l) (Ioi 0) ∧ ContDiffOn ℝ j (amplitudeB s l) (Ioi 0) := by
  have hd := outgoing_smooth (centrifugal l) (radialCorrection s) j
  have hb := hd.snd.mul (phaseFactor_smooth j)
  refine ⟨hd.fst, ?_⟩
  by_cases hp : s = .polar
  · subst s
    exact hb.mul (smooth_twist l j)
  · unfold amplitudeB
    simp only [ite_eq_right hp]
    exact hb

/-- The single barrier used by the launch, pressure and release settings. -/
def barrierAt : Barrier where
  A := amplitudeA
  B := amplitudeB
  solutions := all_solutions
  even _ _ _ _ := ⟨rfl, rfl⟩
  smooth s l _ j := amplitude_smooth s l j

theorem stationary (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
    scattering barrierAt i z ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      0 < Γ barrierAt i.type i.degree z ∧ Γ barrierAt i.type i.degree z ≤ 1 :=
  ⟨scattering_unitary barrierAt i hz, transmission_bounds barrierAt i.high hz⟩

end QG.Scalar.Barriers

import QG.Scalar.Scattering.LateTime.Groups.LateIncidentLine
import QG.Scalar.Scattering.LateTime.Groups.LateLineSpin
import QG.Scalar.Scattering.LateTime.Groups.LateShellJet

/-! Physical incident density in a fixed rest chart. The combined
density has a uniform derivative even at small masses. The same line
is used before the incoming spin sum and inside the angular integral. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def lateLegFloor (c : Constants) (μ : ℝ) := min 1 c.hbar / 4 * μ^2

theorem late_leg_floor (c : Constants) {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    lateLegFloor c μ ∈ Ioc (0 : ℝ) 1 := by
  unfold lateLegFloor
  have h := hμ.1
  have hp : 0 < c.hbar := c.quantum
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_left (sq_nonneg _)
    (by linarith only [min_le_left (1 : ℝ) c.hbar])).trans (pow_le_one₀ h.le hμ.2)

/-- The incident spin component including both physical Jacobians. -/
def lateDensityLine (c : Constants) (ϑ : Cutoff) {m n : ℕ} (U : Sector (2+m+n))
    (i : Spins (2+m+n)) (k : Shell n) (v : Space3) (q : Shell (2+m)) (y : ℝ) : ℂ :=
  let P := momentumAt ϑ v y
  let p := shellAt q (massAt ϑ y) P
  ((halfDensity (2+m) (massAt ϑ y) P.1 * jac c p : ℝ) : ℂ) *
    U (Fin.append (c.hbar⁻¹ • p) k) i

theorem late_incident_density (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {U : Sector (2+m+n)} {E μ D : ℝ}, E ≤ 1 →
    μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWaveJet c U E μ D →
    ∀ (i : Spins (2+m+n)) (k : Shell n) (v : Space3) (q : Shell (2+m)),
      total q = (1,0) → (∀ l, q l ≠ 0) →
      LateRadialLine ϑ k v q (lateLegFloor c μ) (K*D) (lateDensityLine c ϑ U i k v q) := by
  obtain ⟨C,hC,hs⟩ := late_shell_jet c ϑ (2+m)
  obtain ⟨J,hJ,hi⟩ := late_incident_line c m n hC
  refine ⟨2*C*J,by positivity,?_⟩
  intro U E μ D hE hμ hD hu i k v q hq hne
  obtain ⟨_,hp,hj,_,hd⟩ := hs v q hq hne
  have h := hi (ϑ := ϑ) (v := v) hq hp (fun y hy => (hd y hy).2.1) hE hμ hD hu k i
  rw [mul_assoc (2*C)]
  exact h.density hC hj fun y hy => ⟨(hd y hy).2.2.1,(hd y hy).2.2.2.1⟩

end QG.Scalar.Scattering

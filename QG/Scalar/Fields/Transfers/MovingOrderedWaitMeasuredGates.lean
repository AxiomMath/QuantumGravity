import QG.Scalar.Fields.Transfers.MovingOrderedWaitMassShell

/-! The upper, intermediate and strong additive gates on the common
physical Fock realization commute with the exact energy and charges. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Recognition
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

variable {c : Constants} (x : Realized c)

def movingOrderedWaitAdditiveGate {w : Space3 → ℝ} (hw : Measurable w) (g : ℝ → ℂ) : Op x.H :=
  ((sharpAdditiveObservable w hw).spectral (fockCoordinates x.F)).bounded g

/-- Both additive gate factors act as ordinary scalar functions of the
same occupation coordinates, including outside the dyadic shell. -/
theorem movingOrderedWaitAdditiveGate_commute {w u : Space3 → ℝ} (hw : Measurable w) (hu : Measurable u)
    {g k : ℝ → ℂ} (hg : IsBoundedBorel g) (hk : IsBoundedBorel k) :
    Commute (movingOrderedWaitAdditiveGate x hw g) (movingOrderedWaitAdditiveGate x hu k) := by
  let S := fockCoordinates x.F
  let A := movingOrderedWaitAdditiveGate x hw g
  let B := movingOrderedWaitAdditiveGate x hu k
  have hA (n : ℕ) (v : x.H.E) := (sharpAdditiveObservable w hw).spectral_bounded S hg n v
  have hB (n : ℕ) (v : x.H.E) := (sharpAdditiveObservable u hu).spectral_bounded S hk n v
  apply ContinuousLinearMap.ext
  intro v
  change A (B v) = B (A v)
  apply S.ext
  intro n
  filter_upwards [hA n (B v), hB n (A v), hA n v, hB n v] with p h₁ h₂ h₃ h₄
  dsimp only [A, B, movingOrderedWaitAdditiveGate] at *
  rw [h₁,h₂,h₄,h₃,smul_smul,smul_smul,mul_comm]

/-- The actual additive guard preserves every Borel charge cut and the
signed physical flight. It is diagonal in the free-energy transfer
sense, on all occupations. -/
theorem movingOrderedWaitAdditiveGate_conserves {w : Space3 → ℝ} (hw : Measurable w)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    let A := movingOrderedWaitAdditiveGate x hw g
    (∀ V : Set Four, MeasurableSet V → Commute A (x.F.charge.P V)) ∧
      (∀ t : ℝ, Commute A (x.F.free t : Op x.H)) ∧ TrialTransferUp x.F.energy A 0 := by
  intro A
  let S := fockCoordinates x.F
  have hA (n : ℕ) (v : x.H.E) := (sharpAdditiveObservable w hw).spectral_bounded S hg n v
  have hCut (V : Set Four) (hV : MeasurableSet V) : Commute A (x.F.charge.P V) := by
    apply ContinuousLinearMap.ext
    intro v
    let P := x.F.charge.P V
    change A (P v) = P (A v)
    apply S.ext
    intro n
    filter_upwards [hA n (P v), hA n v, x.F.particles V hV n v, x.F.particles V hV n (A v)]
      with p h₁ h₂ h₃ h₄
    change x.F.wave n (A (P v)) p = x.F.wave n (P (A v)) p
    change x.F.wave n (A (P v)) p = _ at h₁
    change x.F.wave n (A v) p = _ at h₂
    simp only [S, fockCoordinates] at h₁ h₂
    rw [h₁,h₃,h₄,h₂]
    split_ifs <;> simp
  refine ⟨hCut,?_,TrialTransferUp.of_commutes fun b => ?_⟩
  · intro t
    apply ContinuousLinearMap.ext
    intro v
    let F := x.F.free t
    change A (F v) = F (A v)
    apply S.ext
    intro n
    filter_upwards [hA n (F v), hA n v, fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
      fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (A v)] with p h₁ h₂ h₃ h₄
    change x.F.wave n (A (F v)) p = x.F.wave n (F (A v)) p
    change x.F.wave n (A (F v)) p = _ at h₁
    change x.F.wave n (A v) p = _ at h₂
    change x.F.wave n (F v) p = _ at h₃
    change x.F.wave n (F (A v)) p = _ at h₄
    simp only [S,fockCoordinates] at h₁ h₂
    rw [h₁,h₃,h₄,h₂,smul_smul,smul_smul,mul_comm]
  · rw [x.F.totalEnergy _ measurableSet_Iic]
    exact hCut _ (measurable_fst measurableSet_Iic)

end QG.Scalar.Fields

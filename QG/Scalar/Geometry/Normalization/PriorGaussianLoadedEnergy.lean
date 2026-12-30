import QG.Canonical.BlackHoles.Recenter
import QG.Boson.Free
import QG.Spectral.Transport
import QG.Spectral.Forms

/-! Reduce the actual physical first moments to square-root graphs after
the full ordered load and spectral identification. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration Recognition

variable {c : Constants} {x : Realized c}

private theorem realized_energy_transport (x : Realized c) :
    Transported x.D.energy x.F.energy x.energyMap := by
  intro s hs u
  rw [x.C.energy s hs, x.F.totalEnergy s hs]
  exact x.Q.charges _ (measurable_fst hs) u

theorem realized_energy_law (x : Realized c) (u : x.H.E) :
    x.D.energy.law u = x.F.energy.law (x.energyMap u) :=
  (Spectral.transportLaw (realized_energy_transport x) u).symm

theorem loaded_energy_law (w : Field x) (ρ : State x.H) (R : ℝ) (y s b : Amp)
    (σ : State x.H) (hσ : ∀ i, σ.vec i = loadOrder w R y s b (ρ.vec i)) :
    moments σ x.D.energy =
      Measure.sum (fun i => x.F.energy.law (x.energyMap (loadOrder w R y s b (ρ.vec i)))) := by
  simp only [moments, hσ, realized_energy_law]

private theorem energy_integrability_iff (x : Realized c) (u : ℕ → x.H.E) :
    Integrable id (Measure.sum (fun i => x.F.energy.law (u i))) ↔
      ∃ q : ℕ → x.H.E, (∀ i, Graph x.F.energy.root (u i) (q i)) ∧
        Summable (fun i => ‖q i‖ ^ 2) := by
  have hp : x.F.energy.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  rw [integrable_sum_measure_iff]
  have hEq {i : ℕ} {z : x.H.E} (hz : Graph x.F.energy.root (u i) z) :
      (∫ e, ‖id e‖ ∂x.F.energy.law (u i)) = ‖z‖ ^ 2 := by
    rw [rootMoment hp hz]
    exact integral_congr_ae ((positiveAE hp (u i)).mono fun e he => by
      change ‖e‖ = e
      exact Real.norm_of_nonneg he)
  constructor
  · rintro ⟨hD, hSum⟩
    have hd (i : ℕ) := (rootDom hp (u i)).mpr (hD i)
    let q (i : ℕ) := x.F.energy.root ⟨u i, hd i⟩
    have hq (i : ℕ) : Graph x.F.energy.root (u i) (q i) := ⟨hd i, rfl⟩
    exact ⟨q, hq, hSum.congr (fun i => hEq (hq i))⟩
  · rintro ⟨q, hq, hSum⟩
    exact ⟨fun i => (rootDom hp (u i)).mp (hq i).choose,
      hSum.congr (fun i => (hEq (hq i)).symm)⟩

/-- Integrability of the actual prepared law is equivalent to a square summable
family in the free root graph after applying both identified unitaries. -/
theorem loaded_energy_integrability_iff (w : Field x) (ρ : State x.H) (R : ℝ)
    (y s b : Amp) (σ : State x.H)
    (hσ : ∀ i, σ.vec i = loadOrder w R y s b (ρ.vec i)) :
    Integrable id (moments σ x.D.energy) ↔
      ∃ q : ℕ → x.H.E, (∀ i, Graph x.F.energy.root
        (x.energyMap (loadOrder w R y s b (ρ.vec i))) (q i)) ∧
        Summable (fun i => ‖q i‖ ^ 2) := by
  rw [loaded_energy_law w ρ R y s b σ hσ, energy_integrability_iff]

/-- Under the actual square-root graph relations, the signed calibration error
is exactly the signed difference of the two free root prices. -/
theorem calibration_energyError_eq (w : Field x) {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {A : Canonical.BH.Continuation g J}
    {a : ℝ} {p : Prior} {n : ℕ} (T : Control p w A a n) (R : ℝ)
    (ρ : State x.H) (s : Amp)
    (hρ : ∀ i, (T.ρ R).vec i = loadOrder w R (A.y a) s
      (multiplier T.diff T.mass • T.velocity) (ρ.vec i))
    (q : ℕ → x.H.E) (hq : ∀ i, Graph x.F.energy.root (x.energyMap
      (loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity) (ρ.vec i))) (q i))
    (hSum : Summable (fun i => ‖q i‖ ^ 2)) (u : x.H.E)
    (hu : Graph x.F.energy.root (x.energyMap (fresh w R (A.y a))) u) :
    energyError T R = R * (‖u‖ ^ 2 - ∑' i, ‖q i‖ ^ 2) := by
  have hp : x.F.energy.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hI := (loaded_energy_integrability_iff w ρ R (A.y a) s
    (multiplier T.diff T.mass • T.velocity) (T.ρ R) hρ).mpr ⟨q, hq, hSum⟩
  unfold energyError rawMean ScalarModel.firstMoment
  simp only [id_eq]
  rw [realized_energy_law, ← rootMoment hp hu]
  rw [loaded_energy_law w ρ R (A.y a) s (multiplier T.diff T.mass • T.velocity) (T.ρ R) hρ]
    at hI ⊢
  change Integrable (fun e : ℝ => e) _ at hI
  rw [integral_sum_measure hI]
  simp_rw [← rootMoment hp (hq _)]


/-- The other energy-domain clause in the physical contract is the free
square-root condition on the fresh vector after its spectral identification. -/
theorem fresh_energy_root_iff (w : Field x) (R : ℝ) (y : Amp) :
    fresh w R y ∈ x.D.energy.root.domain ↔ x.energyMap (fresh w R y) ∈ x.F.energy.root.domain :=
  Spectral.transportMem (realized_energy_transport x) radMeas _


end QG.Scalar.Geometry.PriorGaussian

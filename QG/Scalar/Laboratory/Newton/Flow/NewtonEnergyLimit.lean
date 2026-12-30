import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientError
import QG.Scalar.Laboratory.Newton.Flow.NewtonUniformVariation

/-! Consistency of the actual finite Hamiltonian on the reference
compact. The common list can contain arbitrarily many inactive rows. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The weak gradient of the same finite sum converges uniformly on
the full reference family. The cutoff derivative terms cancel by the
differentiated partition identity on each point's own near list. -/
theorem newton_energy_limit (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → K*t^7 ≤ P.b₀*a^3 →
      TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass) →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ {H : ℝ} {Q : Set E}, IsCompact Q → NewtonScaledReference c a t H Q →
      ∀ {lo hi : ℝ}, 0 < lo → 4*hi ≤ c.mass*a → (∀ z ∈ Q, strongFree z ∈ Icc lo hi) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ I : Finset ℕ,
        NewtonDyadList (c.mass*a) lo hi L I →
        (∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i)) →
        ∀ z ∈ Q, weakNorm (newtonGradient (newtonPhysicalEnergy d P hL I) z -
          ((trialEinsteinPhysicalGradient c).gradient z + z)) ≤ ε := by
  obtain ⟨r,K,hr,hK,limit⟩ := newton_uniform_variation c
  refine ⟨r,K,hr,hK,?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hV G hb hℓ H Q hc ref lo hi hlo hhi hQ ε hε
  have hη : 0 < ε/5 := by positivity
  have rows := limit d P ht htr hV hb hℓ hc ref (4*(c.mass*a)/lo) hη
  filter_upwards [newton_dyad_list_tail (hi := hi) G.scale_pos hlo rows,
    eventually_gt_atTop (2*(c.mass*a)/lo)] with L steps hLarge hL I hI pair z hz
  let e := strongFree z
  let g := (trialEinsteinPhysicalGradient c).gradient z
  have hRange := hQ z hz
  have he : 0 < e := hlo.trans_le hRange.1
  have hE : 2*(c.mass*a) < L*e :=
    ((div_lt_iff₀ hlo).mp hLarge).trans_le (mul_le_mul_of_nonneg_left hRange.1 hL.le)
  obtain ⟨J,hJ,hNear⟩ := newton_energy_near d P G (L*e)
  have hJI : J ⊆ I := fun i hiJ => (hI i).mpr ⟨e,hRange,(hNear i).mp hiJ⟩
  have scaleAt := newton_dyad_list_scale G.scale_pos hL hlo hhi hI
  have bound := newton_gradient_error (x := z) (f := newtonPhysicalRow d P hL)
    (g := fun i => newtonDyadGradient c a (L/scale i) e (H-e) z g)
    (fun i hi => pair i hi z) hJI hJ
    (fun _ _ hj => newton_row_off_near d P hL hNear hj rfl) hη.le
    (fun i hi => steps I hI i (hJI hi) hL (scaleAt i (hJI hi)) z hz)
  rw [newton_dyad_gradient_sum c A.a_pos he hL hE J hNear,add_comm z g] at bound
  exact bound.trans (by linarith)

end QG.Scalar.Laboratory

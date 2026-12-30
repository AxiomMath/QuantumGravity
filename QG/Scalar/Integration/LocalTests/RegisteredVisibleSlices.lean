import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
import QG.Scalar.Scattering.RadialRegistration

/-! Spectral slices and finite decompositions of the regional Fock product. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson
open QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- A scalar spectral projection only masks coefficients on the original shell. -/
theorem inRegion_project {c : Constants} {V : Set Space3} {v : (base c).H.E}
    (hv : InRegion (base c) V v) (A : ShellObservable ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    InRegion (base c) V ((A.spectral completedSectors).P S v) := by
  intro n
  filter_upwards [hv n, A.spectral_event completedSectors S hS n v] with k hk hcut σ hn
  apply hk σ
  intro hz
  apply hn
  change completedSectors.wave n v k σ = 0 at hz
  change completedSectors.wave n ((A.spectral completedSectors).P S v) k σ = 0
  rw [hcut]
  split
  · exact hz
  · rfl

variable {c : Constants} {x : Realized c} {V : Set Space3} {v w : x.H.E}

theorem join_norm (hV : MeasurableSet V) (hv : InRegion x Vᶜ v) (hw : InRegion x V w) :
    ‖join hV hv hw‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), join_inner]
  change (⟪v, v⟫_ℂ * ⟪w, w⟫_ℂ).re = _
  rw [Complex.mul_re]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem join_sum_left (hV : MeasurableSet V) (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    {ι : Type*} [Fintype ι] (u : ι → x.H.E) (hu : ∀ i, InRegion x Vᶜ (u i))
    (hsum : ∑ i, u i = v) : join hV hv hw = ∑ i, join hV (hu i) hw := by
  apply eq_of_coherent
  intro f hf
  rw [join_coherent hV hv hw hf, ← hsum, inner_sum, Finset.sum_mul, inner_sum]
  exact Finset.sum_congr rfl (fun i _ => (join_coherent hV (hu i) hw hf).symm)

theorem join_sum_right (hV : MeasurableSet V) (hv : InRegion x Vᶜ v) (hw : InRegion x V w)
    {ι : Type*} [Fintype ι] (u : ι → x.H.E) (hu : ∀ i, InRegion x V (u i))
    (hsum : ∑ i, u i = w) : join hV hv hw = ∑ i, join hV hv (hu i) := by
  apply eq_of_coherent
  intro f hf
  rw [join_coherent hV hv hw hf, ← hsum, inner_sum, Finset.mul_sum, inner_sum]
  exact Finset.sum_congr rfl (fun i _ => (join_coherent hV hv (hu i) hf).symm)


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries

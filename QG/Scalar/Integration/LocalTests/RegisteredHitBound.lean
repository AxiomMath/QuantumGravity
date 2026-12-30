import QG.Scalar.Integration.LocalTests.RegisteredHitForm
import QG.Scalar.Integration.LocalTests.RegisteredHitSum
import QG.Scalar.Integration.LocalTests.RegisteredHitTuple

/-! Uniform estimate of the sixteen-leg multiplier on the ordered
occupation cut for a compact family of one-leg modes. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- Fix the total count and the size of the orthonormal list. The
distance works simultaneously for all lists drawn from the compact
set. All slots in the orthogonal complement are unrestricted. -/
theorem hitOccupied_bound (c : Constants) (g : Bump) (n d : ℕ)
    {K : Set HitLeg} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ e : Fin d → HitLeg, Orthonormal ℂ e → (∀ j, e j ∈ K) →
      ∀ u ∈ hitOccupied e n, ‖hitError c g n D u‖ ≤ ε * ‖u‖ := by
  classical
  let cost := ε / ((Fintype.card (HitLabel n d) : ℝ) + 1)
  have hc : 0 < cost := div_pos he (by positivity)
  let δ := cost / 2
  have hd : 0 < δ := half_pos hc
  obtain ⟨R, hR, hModes⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hitLeg_uniform hK (show 0 < min 1 (δ^2 / 16) by positivity))).exists
  have hParts : ∀ᶠ D : ℝ in atTop, ∀ a : HitLabel n d,
      ∀ e : Fin d → HitLeg, Orthonormal ℂ e → (∀ j, e j ∈ K) →
      ∀ u ∈ hitSummand e a, ‖hitError c g n D u‖ ≤ cost * ‖u‖ := by
    rw [eventually_all]
    intro a
    obtain ⟨A, hA⟩ := Finset.powersetCard_nonempty.mpr a.property
    obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hA
    filter_upwards [hitTuple_bound c g A hCard hR hd] with D hBox e ho hMem u hu
    have hCut := hitSummand_tail ho hSub hCard hd.le
      (fun j => hModes (e j) (hMem j) (ho.norm_eq_one j)) hu
    calc
      _ ≤ δ * ‖u‖ + ‖u - hitRestrict A R u‖ := hBox u
      _ ≤ δ * ‖u‖ + δ * ‖u‖ := add_le_add le_rfl hCut
      _ = cost * ‖u‖ := by rw [← add_mul, show δ + δ = cost from add_halves _]
  filter_upwards [hParts] with D h e ho hMem
  exact hitSum_bound _ (hitSummand e) (hitSummand_orthogonal ho) he.le
    (fun a => h a e ho hMem)

end QG.Scalar.Integration.RegisteredNearby

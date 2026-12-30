import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingTaylor

/-! Bounded-strength actions and probe increments at a comoving energy radius. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Dynamics.Einstein (cutEntry)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private comoving_half_of_succ from QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingTaylor

set_option autoImplicit false

/-- Bounded signed strengths preserve every comoving graph up to the chosen order. -/
theorem response_comoving_action {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 1 →
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {u : x.H.E}, ComovingGraph x L R m M u →
      ComovingGraph x L R m (C*M) (w.W (t • dilate L (amplitude c.hbar z)) u) := by
  choose K hK hAction using fun j : ℕ => response_comoving_weyl w A S B hx hF z j
  let orders := Finset.range (m+1)
  let C := max 1 (∑ j ∈ orders, K j)
  have hC : 1 ≤ C := le_max_left _ _
  have hMem {j : ℕ} (hj : j ≤ m) : j ∈ orders := Finset.mem_range.mpr (by omega)
  have hCost {j : ℕ} (hj : j ≤ m) : K j ≤ C :=
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hK i)) (hMem hj)).trans
      (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(eventually_all_finset orders).mpr (fun j _ => hAction j)] with L hAt
  intro t ht R M hR _ u hu
  refine ⟨mul_nonneg (zero_le_one.trans hC) hu.1, fun j hj => ?_⟩
  obtain ⟨y, hy, hyN⟩ := hu.2 j hj
  have hBound := hAt j (hMem hj) t ht hy
  dsimp only at hBound
  rw [LinearIsometryEquiv.apply_symm_apply] at hBound
  refine bound_enlarge hBound ?_
  calc
    _ ≤ C * (R^j * M) :=
      mul_le_mul (hCost hj) hyN (norm_nonneg _) (zero_le_one.trans hC)
    _ = _ := by ring

/-- A marked probe minus the identity costs one input order and a factor of
the square root of the incident radius divided by the dilation length. -/
theorem response_comoving_probe_difference {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R M : ℝ}, 1 ≤ R → R ≤ L →
      ∀ {u : x.H.E}, ComovingGraph x L R (m+1) M u →
      ComovingGraph x L R m (C * (Real.sqrt R / L) * M)
        (w.W (responseProbe L (amplitude c.hbar z)) u - u) := by
  choose K hK hIncrement using fun j : ℕ => response_comoving_increment w hx hF z j
  let orders := Finset.range (m+1)
  let C := max 1 (∑ j ∈ orders, K j)
  have hC : 1 ≤ C := le_max_left _ _
  have hMem {j : ℕ} (hj : j ≤ m) : j ∈ orders := Finset.mem_range.mpr (by omega)
  have hCost {j : ℕ} (hj : j ≤ m) : K j ≤ C :=
    (Finset.single_le_sum (fun i _ => hK i) (hMem hj)).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(eventually_all_finset orders).mpr (fun j _ => hIncrement j)] with L hAt
  intro R M hR hRL u hu
  have hL := hR.trans hRL
  have hL₀ := zero_lt_one.trans_le hL
  have hM := hu.1
  have hC₀ := zero_le_one.trans hC
  have ht : |L⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hL₀)]
    exact inv_le_one_of_one_le₀ hL
  refine ⟨by positivity, fun j hj => ?_⟩
  have hj' : j+1 ≤ m+1 := Nat.succ_le_succ hj
  have hBound := hAt j (hMem hj) L⁻¹ ht hR hRL hM
    (comoving_half_of_succ hR hu hj') (hu.2 (j+1) hj')
  dsimp only at hBound
  rw [LinearIsometryEquiv.apply_symm_apply, abs_of_pos (inv_pos.mpr hL₀)] at hBound
  refine bound_enlarge hBound ?_
  calc
    _ ≤ C * L⁻¹ * Real.sqrt R * R^j * M := by gcongr; exact hCost hj
    _ = _ := by rw [div_eq_mul_inv]; ring

end QG.Scalar.Fields

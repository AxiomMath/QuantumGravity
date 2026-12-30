import QG.Scalar.Fields.Newton.Profiles.NewtonProbeSharp
import QG.Scalar.Fields.Newton.Profiles.NewtonWaitPower
import QG.Spectral.Compact

/-! Sharp polynomial bounds for two probe applications after the installed wait. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Both commuting probe outputs grow at most as the three-quarter power
of length, uniformly over the compact set of opening labels and all dates. -/
theorem newton_wait_probe_twice_sharp {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (h : Label) (hc : commutingShift h = 0) (D : Set Label) (hD : IsCompact D) :
    ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∀ t : ℝ,
      let u := x.wait t (launch w z L)
      let X := (w.Φ (responseProbe L (amplitude c.hbar h))).operator
      ∃ g k, Graph X u g ∧ Graph X g k ∧
        ‖g‖ ≤ L^(3/4 : ℝ) ∧ ‖k‖ ≤ L^(3/4 : ℝ) := by
  obtain ⟨C, _, hTwice⟩ := newton_probe_square_sharp w A S B hx h hc
  have hδ : 0 < (1/24 : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hδ).eventually_ge_atTop C,
    newtonWait_compact_powerGraph hF ho w A S B hx D hD 1 _ hδ] with L hL hCL hG z hz t
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨y, hy, hN⟩ := hG z hz t
  rw [Nat.cast_one] at hy hN
  obtain ⟨g, k, hg, hk, hkN⟩ := hTwice hL hy
  have hSecond : ‖k‖ ≤ L^(3/4 : ℝ) := calc
    _ ≤ (C / L) * ‖y‖ := hkN
    _ ≤ (L^(1/24 : ℝ) / L) * L^(5 * (1 : ℝ) / 3 + 1/24) :=
      mul_le_mul (div_le_div_of_nonneg_right hCL hL₀.le) hN (norm_nonneg _) (by positivity)
    _ = L^(3/4 : ℝ) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hL₀, ← Real.rpow_sub_one hL₀.ne']
      norm_num
  let u := x.wait t (launch w z L)
  let X := w.Φ (responseProbe L (amplitude c.hbar h))
  change Graph X.operator u g at hg
  change Graph X.operator g k at hk
  have hu : ‖u‖ = 1 := by
    simp only [u, launch, LinearIsometryEquiv.norm_map, vacuum_norm x]
  have hPair := symmetricPair (symmetricOfSelfAdjoint (X.real id measurable_id)) hg hk
  have hSq : ‖g‖^2 ≤ ‖k‖ := calc
    _ = (⟪g, g⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ ≤ ‖⟪g, g⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖⟪u, k⟫_ℂ‖ := by rw [hPair]
    _ ≤ ‖u‖ * ‖k‖ := norm_inner_le_norm _ _
    _ = ‖k‖ := by rw [hu, one_mul]
  have hFirst : ‖g‖ ≤ L^(3/4 : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (hSq.trans hSecond).trans
      (le_self_pow₀ (Real.one_le_rpow hL (by norm_num)) (by decide))
  exact ⟨g, k, hg, hk, hFirst, hSecond⟩

end QG.Scalar.Fields

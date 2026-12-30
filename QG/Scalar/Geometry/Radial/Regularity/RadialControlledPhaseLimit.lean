import QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
import QG.Scalar.Geometry.Flow.ScaleGradient

/-! Transfer of lower weighted coordinates from a controlled higher order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

/-- The bounded scale drop reads any lower coordinate of the same
smooth amplitude. -/
theorem radial_scaleDrop_coordinates {m q : ℕ} (hm : m ≤ q) {y : Amp}
    (hy : SmoothEnergy y) : scaleDrop (q-m) (coordinates q y) = coordinates m y := by
  have h (j : ℕ) : scaleDrop j (coordinates (m+j) y) = coordinates m y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change scaleDrop j (scaleBase (coordinates ((m+j)+1) y)) = _
      rw [← coordinates_lower (hy ((m+j)+1)), ih]
  simpa only [Nat.add_sub_of_le hm] using h (q-m)

/-- Lower-coordinate defects are bounded by the bounded scale drop of
the higher-coordinate defects. -/
theorem radial_scaleDrop_coordinate_difference_le {m q : ℕ} (hm : m ≤ q)
    {y z : Amp} (hy : SmoothEnergy y) (hz : SmoothEnergy z) :
    ‖coordinates m y - coordinates m z‖ ≤
      ‖scaleDrop (q-m)‖ * ‖coordinates q y - coordinates q z‖ := by
  rw [← radial_scaleDrop_coordinates hm hy, ← radial_scaleDrop_coordinates hm hz, ← map_sub]
  exact (scaleDrop (q-m)).le_opNorm _

/-- A smooth phase limit requires a completed generator estimate only at
orders at least six. The bounded scale drop recovers every lower strong
derivative from order six. -/
theorem radial_phase_limit_of_high_order_vanishing_defect {L : ℝ → Amp → Amp}
    (B : ℕ → ℝ → Phase →L[ℝ] Phase) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      ∀ m, 6 ≤ m → B m s (coordinates (m+1) y) = coordinates m (L s y))
    (hB : ∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H) H, ‖B m s‖ ≤ C)
    {x : Amp} (hx : SmoothEnergy x) (u : ℕ → ℝ → Amp)
    (hStart : Tendsto (fun n => coordinates 2 (u n 0)) atTop (𝓝 (coordinates 2 x)))
    (V : ℕ → ℕ → ℝ → Phase)
    (hu : ∀ n s, s ∈ Icc (-H) H → SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H → ∀ m, 6 ≤ m →
      HasDerivAt (fun r => coordinates m (u n r)) (V n m s) s)
    (hDefect : ∀ m, 6 ≤ m → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-H) H,
      ‖V n m s - coordinates m (L s (u n s))‖ < ε)
    (hBound : ∀ m, ∃ K : ℝ, ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K)
    (hCauchy : ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∀ s ∈ Icc (-H) H,
      normAmp (u n s - u j s) ≤ ε) :
    ∃ f : ℝ → Amp, f 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (f s)) ∧
      (∀ m, TendstoUniformlyOn (fun n s => coordinates m (u n s))
        (fun s => coordinates m (f s)) atTop (Icc (-H) H)) ∧
      ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (f r))
        (coordinates m (L s (f s))) s := by
  let S := Icc (-H) H
  let I := Ioo (-H) H
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith,by linarith⟩
  obtain ⟨f,hf,hConv⟩ := smooth_limit_of_coordinate_cauchy hu
    (coordinate_cauchy_of_physical_cauchy hu hBound hCauchy)
  have hIni : f 0 =ᵐ[volume] x :=
    SmallBranch.ae_eq_of_coordinates_eq (hf 0 h0 2) (hx 2)
      (tendsto_nhds_unique ((hConv 2).tendsto_at h0) hStart)
  have hVel (m : ℕ) (hm : 6 ≤ m) : TendstoUniformlyOn
      (fun n s => V n m s)
      (fun s => coordinates m (L s (f s))) atTop S := by
    obtain ⟨C,hC,hCm⟩ := hB m hm
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hδ : 0 < ε / (2*(C+1)) := by positivity
    filter_upwards [hDefect m hm (ε/2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (hConv (m+1)) _ hδ] with n hn hn' s hs
    have hdiff :
        ‖coordinates m (L s (f s)) - coordinates m (L s (u n s))‖ < ε/2 := by
      rw [← (hL s hs _ (hf s hs)).2 m hm, ← (hL s hs _ (hu n s hs)).2 m hm, ← map_sub]
      have hi : ‖coordinates (m+1) (f s) - coordinates (m+1) (u n s)‖ <
          ε / (2*(C+1)) := by
        simpa only [dist_eq_norm] using hn' s hs
      refine (((B m s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hCm s hs).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))).trans_lt ?_
      calc
        _ < (C+1) * (ε / (2*(C+1))) := mul_lt_mul_of_pos_left hi (by positivity)
        _ = ε/2 := by field_simp
    rw [dist_eq_norm]
    calc
      _ = ‖(coordinates m (L s (f s)) - coordinates m (L s (u n s))) -
          (V n m s - coordinates m (L s (u n s)))‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith [hdiff,hn s hs]
  refine ⟨f,hIni,hf,hConv,fun s hs m => ?_⟩
  have hsI : s ∈ I := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let q := max m 6
  have hmq : m ≤ q := le_max_left _ _
  have hq : 6 ≤ q := le_max_right _ _
  have hD := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hVel q hq).mono Ioo_subset_Icc_self)
    (Eventually.of_forall fun n r hr => hEq n r (Ioo_subset_Icc_self hr) q hq)
    (fun r hr => (hConv q).tendsto_at (Ioo_subset_Icc_self hr)) hsI
  have hD' := (scaleDrop (q-m)).hasFDerivAt.comp_hasDerivAt s hD
  rw [radial_scaleDrop_coordinates hmq ((hL s (Ioo_subset_Icc_self hsI) _ (hf s
    (Ioo_subset_Icc_self hsI))).1)] at hD'
  apply hD'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hsI] with r hr
  exact (radial_scaleDrop_coordinates hmq (hf r (Ioo_subset_Icc_self hr))).symm

end QG.Scalar.Geometry.Dirichlet

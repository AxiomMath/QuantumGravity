import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! Strong passage from high-frequency trajectories to the exact uncut phase equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

private theorem radial_high_inv_tendsto_zero :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul 2

/-- Uniform cutoff bounds and physical order-zero Cauchy control yield
one smooth uncut solution with all the weighted strong derivatives.
A bigger signed interval puts both endpoint derivatives in an open comparison. -/
theorem radial_phase_limit_of_vanishing_defect {L : ℝ → Amp → Amp}
    (B : ℕ → ℝ → Phase →L[ℝ] Phase) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      ∀ m, B m s (coordinates (m+1) y) = coordinates m (L s y))
    (hB : ∀ m, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H) H, ‖B m s‖ ≤ C)
    {x : Amp} (hx : SmoothEnergy x) (u : ℕ → ℝ → Amp)
    (hStart : Tendsto (fun n => coordinates 2 (u n 0)) atTop (𝓝 (coordinates 2 x)))
    (V : ℕ → ℕ → ℝ → Phase)
    (hu : ∀ n s, s ∈ Icc (-H) H → SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H → ∀ m,
      HasDerivAt (fun r => coordinates m (u n r))
        (V n m s) s)
    (hDefect : ∀ m ε, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (-H) H,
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
  have hIni : f 0 =ᵐ[volume] x := by
    exact SmallBranch.ae_eq_of_coordinates_eq (hf 0 h0 2) (hx 2)
      (tendsto_nhds_unique ((hConv 2).tendsto_at h0) hStart)
  have hVel (m : ℕ) : TendstoUniformlyOn
      (fun n s => V n m s)
      (fun s => coordinates m (L s (f s))) atTop S := by
    obtain ⟨C,hC,hCm⟩ := hB m
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hδ : 0 < ε / (2*(C+1)) := by positivity
    filter_upwards [hDefect m (ε/2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (hConv (m+1)) _ hδ] with n hn hn' s hs
    have hdiff :
        ‖coordinates m (L s (f s)) - coordinates m (L s (u n s))‖ < ε/2 := by
      rw [← (hL s hs _ (hf s hs)).2 m, ← (hL s hs _ (hu n s hs)).2 m,← map_sub]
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
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hVel m).mono Ioo_subset_Icc_self)
    (Eventually.of_forall fun n r hr => hEq n r (Ioo_subset_Icc_self hr) m)
    (fun r hr => (hConv m).tendsto_at (Ioo_subset_Icc_self hr)) hsI

private theorem radial_toEnergy_toAmp (v : Amp) : toEnergy units (toAmp units v) =ᵐ[volume] v := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hv : 0 < Real.sqrt (units.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
  exact smul_inv_smul₀ hv.ne' (v k)

private theorem radial_toAmp_toEnergy (v : Amp) : toAmp units (toEnergy units v) =ᵐ[volume] v := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hv : 0 < Real.sqrt (units.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
  exact inv_smul_smul₀ hv.ne' (v k)

open QG.ScalarModel.BH

/-- The physical-energy limit of the exact affine generator is an ordinary
amplitude function with the required energy-coordinate rates. Existence
of an ordinary Fourier L² endpoint is handled by the separate dual bound. -/
theorem radial_affine_path_of_uncut_energy
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hTH : T < H)
    {L : ℝ → Amp → Amp} (f : ℝ → Amp) {x : Amp}
    (h₀ : f 0 =ᵐ[volume] toEnergy units x)
    (hSmooth : ∀ s ∈ Icc (-H) H, SmoothEnergy (f s))
    (hDeriv : ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (f r))
      (coordinates m (L s (f s))) s)
    (hRead : ∀ s ∈ Icc (-T) T, ∀ {y z}, SmoothEnergy y → SmoothEnergy z →
      y =ᵐ[volume] z → RadialAffinePhaseRate A (d+s) z (coordinates 6 (L s y))) :
    ∃ w : ℝ → Amp, ∃ F : ℝ → Phase, w 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
          (coordinates m (L s (f s))) s) ∧
        F s = coordinates 6 (L s (f s)) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s)) (F s)) := by
  let w := toAmp units ∘ f
  have hA (r : ℝ) : toEnergy units (w r) =ᵐ[volume] f r := radial_toEnergy_toAmp _
  have h₀' : w 0 =ᵐ[volume] toAmp units (toEnergy units x) := by
    filter_upwards [h₀] with k hk
    simp only [w,Function.comp_apply,toAmp,weightedAmp,hk]
  refine ⟨w,fun s => coordinates 6 (L s (f s)),
    h₀'.trans (radial_toAmp_toEnergy x),fun s hs => ?_⟩
  have hsI : s ∈ Ioo (-H) H := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hSmooth' (r : ℝ) (hr : r ∈ Icc (-H) H) : SmoothEnergy (toEnergy units (w r)) :=
    fun j => x_of_ae (hSmooth r hr j) (hA r).symm
  have hS := Ioo_subset_Icc_self hsI
  refine ⟨hSmooth' s hS,fun m => (hDeriv s hs m).congr_of_eventuallyEq ?_,rfl,
    hRead s hs (hSmooth s hS) (hSmooth' s hS) (hA s).symm⟩
  filter_upwards [isOpen_Ioo.mem_nhds hsI] with r hr
  exact SmallBranch.coordinates_congr (hSmooth' r (Ioo_subset_Icc_self hr) m)
    (hSmooth r (Ioo_subset_Icc_self hr) m) (hA r)

end QG.Scalar.Geometry.Dirichlet

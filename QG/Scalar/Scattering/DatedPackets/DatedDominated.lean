import QG.Boson.Free
import QG.Scalar.Scattering.Radial.FockSectorStrong
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Summable square-integrable errors give a common majorant without
passing to a further subsequence. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

private theorem datedDominated_L2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} {v : ℕ → X → ℂ} {b : ℕ → ℝ}
    (hu : MemLp u 2 μ) (hv : ∀ m, MemLp (v m) 2 μ)
    (hb : ∀ m, 0 ≤ b m) (hs : Summable b)
    (he : ∀ m, (∫ k, ‖u k - v m k‖ ^ 2 ∂μ) ≤ (b m) ^ 2) :
    ∃ G : X → ℝ, MemLp G 2 μ ∧ ∀ᵐ k ∂μ,
      (∀ m, ‖v m k‖ ≤ G k) ∧ Tendsto (fun m => v m k) atTop (𝓝 (u k)) := by
  let e (m : ℕ) (k : X) := u k - v m k
  have hLp (m : ℕ) : MemLp (e m) 2 μ := hu.sub (hv m)
  let d (m : ℕ) : Lp ℝ 2 μ := (hLp m).norm.toLp (fun k => ‖e m k‖)
  have hNorm (m : ℕ) : ‖d m‖ = ‖sqRep μ (e m)‖ := by
    change ‖(hLp m).norm.toLp (fun k => ‖e m k‖)‖ = _
    rw [sqRepEq (hLp m), Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_norm _ (hLp m).aestronglyMeasurable]
  have hLe (m : ℕ) : ‖d m‖ ≤ b m := by
    have hSq : ‖d m‖ ^ 2 ≤ (b m) ^ 2 := by
      rw [hNorm, sqNorm (hLp m)]
      exact he m
    exact (Real.le_sqrt_of_sq_le hSq).trans_eq (Real.sqrt_sq (hb m))
  have hSummable : Summable (fun m => ‖d m‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hLe
  let D : Lp ℝ 2 μ := ∑' m, d m
  have hEq (m : ℕ) : d m =ᵐ[μ] fun k => ‖e m k‖ := (hLp m).norm.coeFn_toLp
  have hPoint : ∀ᵐ k ∂μ, HasSum (fun m => ‖e m k‖) (D k) := by
    filter_upwards [Lp.hasSum_coeFn_tsum
      (tsum_enorm_ne_top_iff_summable_norm.mpr hSummable), ae_all_iff.mpr hEq] with k hk hm
    exact hk.congr_fun (fun m => (hm m).symm)
  refine ⟨fun k => ‖u k‖ + D k, hu.norm.add (Lp.memLp D), ?_⟩
  filter_upwards [hPoint] with k hk
  constructor
  · intro m
    have hBound : ‖e m k‖ ≤ D k :=
      hk.tsum_eq ▸ hk.summable.le_tsum m (fun _ _ => norm_nonneg _)
    calc
      ‖v m k‖ = ‖u k - (u k - v m k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u k‖ + ‖e m k‖ := norm_sub_le _ _
      _ ≤ ‖u k‖ + D k := add_le_add_right hBound _
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_eq_norm, e, norm_sub_rev] using hk.summable.tendsto_atTop_zero

private theorem datedDominated_component_sq {n : ℕ} {w : Sector n}
    (hw : ∀ i, MemLp (fun k => w k i) 2 volume) (i : Spins n) :
    (∫ k, ‖w k i‖ ^ 2) ≤ (sectorInner w w).re := by
  rw [sectorInner_diag_re]
  have hInt (j : Spins n) := (hw j).integrable_norm_pow (by decide)
  exact integral_mono (hInt i) (integrable_finsetSum _ fun j _ => hInt j)
    (fun k => Finset.single_le_sum (fun j _ => sq_nonneg ‖w k j‖) (Finset.mem_univ i))

/-- Summable errors in the ordered Cartesian sector norm give almost
everywhere convergence and a common square-integrable bound for each spin. -/
theorem datedDominated_sector {c : Constants} {n : ℕ} {u : Sector n} {v : ℕ → Sector n}
    (hu : Ordered (cartesian c u)) (hv : ∀ m, Ordered (cartesian c (v m)))
    (he : Summable (fun m => normSector (cartesian c (u - v m)))) (i : Spins n) :
    ∃ H : Shell n → ℝ, MemLp H 2 volume ∧ ∀ᵐ k ∂volume,
      (∀ m, ‖cartesian c (v m) k i‖ ≤ H k) ∧
        Tendsto (fun m => cartesian c (v m) k i) atTop (𝓝 (cartesian c u k i)) := by
  have hSub (m : ℕ) (k : Shell n) (j : Spins n) :
      cartesian c (u - v m) k j = cartesian c u k j - cartesian c (v m) k j := by
    simp only [cartesian, Pi.sub_apply, sub_div]
  refine datedDominated_L2 (hu.1 i) (fun m => (hv m).1 i)
    (fun _ => Real.sqrt_nonneg _) he (fun m => ?_)
  have hMem (j : Spins n) : MemLp (fun k => cartesian c (u - v m) k j) 2 volume := by
    have h : MemLp (fun k => cartesian c u k j - cartesian c (v m) k j) 2 volume :=
      (hu.1 j).sub ((hv m).1 j)
    simpa only [hSub] using h
  simp only [Real.sq_sqrt (sectorInner_diag_nonneg _), ← hSub]
  exact datedDominated_component_sq hMem i

/-- Summable Hilbert-space errors imply convergence of the entire sequence
of coordinate waves, almost everywhere simultaneously for all spins. -/
theorem datedDominated_wave {H : Hilbert} (S : Sectors H) (n : ℕ)
    {u : H.E} {v : ℕ → H.E} (he : Summable (fun m => ‖u - v m‖)) :
    ∀ᵐ k ∂volume, ∀ i, Tendsto (fun m => S.wave n (v m) k i) atTop (𝓝 (S.wave n u k i)) := by
  apply ae_all_iff.mpr
  intro i
  have hBound (m : ℕ) : (∫ k, ‖S.wave n u k i - S.wave n (v m) k i‖ ^ 2) ≤
      ‖u - v m‖ ^ 2 := by
    have hSub : S.wave n (u - v m) =ᵐ[volume] S.wave n u - S.wave n (v m) :=
      fock_wave_sub (S.fock 1) n u (v m)
    have hSum := fock_sector_diagonal_hasSum (S.fock 1) (u - v m)
    calc
      _ = ∫ k, ‖S.wave n (u - v m) k i‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hSub] with k hk
        simp only [hk, Pi.sub_apply]
      _ ≤ (sectorInner (S.wave n (u - v m)) (S.wave n (u - v m))).re :=
        datedDominated_component_sq (S.valid n (u - v m)).1 i
      _ ≤ _ := hSum.tsum_eq ▸ hSum.summable.le_tsum n
        (fun j _ => sectorInner_diag_nonneg (S.wave j (u - v m)))
  obtain ⟨_, _, h⟩ := datedDominated_L2 ((S.valid n u).1 i) (fun m => (S.valid n (v m)).1 i)
    (fun _ => norm_nonneg _) he hBound
  exact h.mono fun _ hk => hk.2

end QG.Scalar.Scattering

import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Strong convergence from convergence and domination in Fock sectors. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert} {hbar : ℝ}

theorem fock_wave_sub (F : Fock H hbar) (n : ℕ) (v w : H.E) :
    F.wave n (v - w) =ᵐ[volume] F.wave n v - F.wave n w := by
  let S : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  have hneg : S.wave n (-w) =ᵐ[volume] -S.wave n w := by
    simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) w
  simpa only [S, sub_eq_add_neg] using
    (S.wave_add n v (-w)).trans (EventuallyEq.rfl.add hneg)

private theorem sectorInner_diag_sub_le {n : ℕ} {u v : Sector n}
    (hu : SymmetricSector u) (hv : SymmetricSector v) :
    (sectorInner (u - v) (u - v)).re ≤
      2 * ((sectorInner u u).re + (sectorInner v v).re) := by
  have hU : Integrable (fun k => ∑ i, ‖u k i‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => (hu.1 i).integrable_norm_pow (by decide)
  have hV : Integrable (fun k => ∑ i, ‖v k i‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => (hv.1 i).integrable_norm_pow (by decide)
  have hUV : Integrable (fun k => ∑ i, ‖(u - v) k i‖ ^ 2) volume := by
    apply integrable_finsetSum
    intro i _
    exact ((hu.1 i).sub (hv.1 i)).integrable_norm_pow (by decide)
  simp only [sectorInner_diag_re, ← integral_add hU hV, ← integral_const_mul]
  refine integral_mono hUV ((hU.add hV).const_mul 2) (fun k => ?_)
  change (∑ i, ‖u k i - v k i‖ ^ 2) ≤ 2 * ((∑ i, ‖u k i‖ ^ 2) + ∑ i, ‖v k i‖ ^ 2)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u k i) (v k i)) 2
  nlinarith only [h, sq_nonneg (‖u k i‖ - ‖v k i‖)]

/-- The strong Fock limit follows from dominated convergence of the squared sector errors. -/
theorem fock_tendsto_of_sector_diagonal {α : Type*} {l : Filter α}
    (F : Fock H hbar) {u : α → H.E} {v : H.E} {bound : ℕ → ℝ}
    (hbound : Summable bound)
    (hdom : ∀ᶠ a in l, ∀ n,
      (sectorInner (F.wave n (u a - v)) (F.wave n (u a - v))).re ≤ bound n)
    (hsector : ∀ n, Tendsto
      (fun a => (sectorInner (F.wave n (u a - v)) (F.wave n (u a - v))).re) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  have hsum := tendsto_tsum_of_dominated_convergence hbound hsector
    (hdom.mono fun a ha n => by
      rw [Real.norm_of_nonneg (sectorInner_diag_nonneg (F.wave n (u a - v)))]
      exact ha n)
  have hsquares : Tendsto (fun a => ‖u a - v‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero, (fock_sector_diagonal_hasSum F _).tsum_eq] using hsum
  have hn : Tendsto (fun a => Real.sqrt (‖u a - v‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsquares
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hn

/-- Sectorwise convergence lifts strongly when input sector masses dominate both families. -/
theorem fock_tendsto_of_sector_bounds {α : Type*} {l : Filter α} (F : Fock H hbar)
    {A : α → Op H} {B : Op H} {C D : ℝ} (v : H.E)
    (hA : ∀ᶠ a in l, ∀ n, (sectorInner (F.wave n (A a v)) (F.wave n (A a v))).re ≤
      C ^ 2 * (sectorInner (F.wave n v) (F.wave n v)).re)
    (hB : ∀ n, (sectorInner (F.wave n (B v)) (F.wave n (B v))).re ≤
      D ^ 2 * (sectorInner (F.wave n v) (F.wave n v)).re)
    (hsector : ∀ n, Tendsto (fun a =>
      (sectorInner (F.wave n (A a v) - F.wave n (B v))
        (F.wave n (A a v) - F.wave n (B v))).re) l (𝓝 0)) :
    Tendsto (fun a => A a v) l (𝓝 (B v)) := by
  let b n := (2 * (C ^ 2 + D ^ 2)) * (sectorInner (F.wave n v) (F.wave n v)).re
  have hb : Summable b := (fock_sector_diagonal_hasSum F v).summable.mul_left _
  have hEq (a : α) (n : ℕ) :=
    congrArg Complex.re (Boson.sectorInner_congr (fock_wave_sub F n (A a v) (B v))
      (fock_wave_sub F n (A a v) (B v)))
  refine fock_tendsto_of_sector_diagonal F hb (hA.mono fun a ha n => ?_) (fun n => ?_)
  · rw [hEq a n]
    refine (sectorInner_diag_sub_le (F.valid n (A a v)) (F.valid n (B v))).trans ?_
    unfold b
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha n) (hB n)) (by norm_num)
  · refine (hsector n).congr' (Eventually.of_forall fun a => ?_)
    exact (hEq a n).symm

end QG.Scalar.Scattering

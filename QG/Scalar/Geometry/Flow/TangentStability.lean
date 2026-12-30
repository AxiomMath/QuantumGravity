import QG.Scalar.Geometry.Flow.EinsteinVariation
import QG.Scalar.Geometry.Flow.TangentLaws

/-! Uniform weak estimates for the actual derivative, with one bound
over both time directions and every smooth initial direction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants} (F : EinsteinFlow c)

private theorem norm_of_phase {v : Amp} (hv : X 0 v) :
    phaseXTwo (coordinates 0 v) = normAmp v := by
  rw [phaseXTwo, ← xNorm_sq hv, Real.sqrt_sq (xNorm_nonneg _ _), xNorm_zero_eq_normAmp]

/-- Differentiate the two-trajectory stability estimate. The product of
the order-three bound and the time horizon is independent of the size. -/
theorem tangent_energy_bound :
    ∃ K ≥ 1, ∀ {δ : ℝ} {x w : Amp}, δ ∈ Ioc 0 F.size →
      SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy w →
      ∀ t, |t| ≤ F.time / δ → SmoothEnergy (F.tangent x w t) →
        HasDerivAt (fun h : ℝ => coordinates 0 (F.flow (x + h • w) t))
          (coordinates 0 (F.tangent x w t)) 0 →
        normAmp (F.tangent x w t) ≤ K * normAmp w := by
  obtain ⟨C, hC, hstable⟩ := F.stable
  let E := Real.exp (C * F.growth * F.time)
  have hg : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hC.le hg.le) F.sizes.2.1.le)
  refine ⟨2 * E, by linarith, ?_⟩
  intro δ x w hδ hx hsize hw t ht hv hd
  have hδ₀ := hδ.1
  have h₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨mul_pos zero_lt_two hδ₀, mul_le_mul_of_nonneg_left hδ.2 zero_le_two⟩
  have hbase := F.dynamics hx hsize hδ
  have hM (s : ℝ) (hs : |s| ≤ F.time / δ) : xNorm 3 (F.flow x s) ≤ F.growth * δ :=
    (lower_X (by decide : 3 ≤ 6) ((hbase.1.2 s (abs_le.mp hs)).2.1 6)).2.trans
      (hbase.2.2 s hs).1
  have hstep : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| * xNorm 6 w < δ := by
    have hc : ContinuousAt (fun h : ℝ => |h| * xNorm 6 w) 0 := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simpa only [abs_zero, zero_mul] using hδ₀ :
      |(0 : ℝ)| * xNorm 6 w < δ))).filter_mono nhdsWithin_le_nhds
  rw [← norm_of_phase (hv 0)]
  apply le_of_tendsto (phaseXTwo_continuous.continuousAt.tendsto.comp hd.tendsto_slope_zero)
  filter_upwards [hstep, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  have hxw : SmoothEnergy (x + h • w) := fun m => x_add (hx m) (x_smul h (hw m))
  have hh₂ : xNorm 6 (x + h • w) ≤ 2 * δ := by
    refine (xNorm_add_le (hx 6) (x_smul h (hw 6))).trans ?_
    rw [xNorm_smul _ (hw 6)]
    linarith
  have htime : F.time / δ ≤ 4 * F.time / (2 * δ) := by
    rw [div_le_div_iff₀ hδ₀ h₂.1]
    nlinarith only [mul_pos F.sizes.2.1 hδ₀]
  have hu : solves F.radius F.gradient.grad (x + h • w) (F.flow (x + h • w)) (F.time / δ) :=
    let hsol := (F.solved _ hxw _ hh₂ h₂).1
    ⟨hsol.1, fun s hs => hsol.2 s (Icc_subset_Icc (neg_le_neg htime) htime hs)⟩
  have hX := (hu.2 t (abs_le.mp ht)).2.1 0
  have hY := (hbase.1.2 t (abs_le.mp ht)).2.1 0
  have hB := hstable le_rfl hu hbase.1 hM t ht
  have hexp : Real.exp (C * (F.growth * δ) * |t|) ≤ E := by
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc C F.growth, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hδ₀).mp ht)
      (mul_nonneg hC.le hg.le)
  have hscale : normAmp (x + h • w - x) = |h| * normAmp w := by
    rw [add_sub_cancel_left, ← xNorm_zero_eq_normAmp, xNorm_smul h (hw 0), xNorm_zero_eq_normAmp]
  rw [hscale] at hB
  have hbound := hB.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))))
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]
  rw [← coordinates_sub hX hY, ← coordinates_smul _ (x_sub hX hY),
    norm_of_phase (x_smul _ (x_sub hX hY)), ← xNorm_zero_eq_normAmp,
    xNorm_smul _ (x_sub hX hY), xNorm_zero_eq_normAmp, abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hne')]
  exact hbound.trans_eq (by ring)

/-- On this interval the linearized initial value problem has a unique
strong solution with a common physical energy bound. -/
structure TangentInterval (K : ℝ) (x : Amp) (T : ℝ) : Prop where
  solved : solves F.radius F.gradient.grad x (F.flow x) T
  initial : ∀ w, SmoothEnergy w → F.tangent x w 0 =ᵐ[volume] w
  equation : ∀ w, SmoothEnergy w → F.gradient.Tangent (F.flow x) (F.tangent x w) T
  bound : ∀ w, SmoothEnergy w → ∀ t, |t| ≤ T → normAmp (F.tangent x w t) ≤ K * normAmp w
  unique : ∀ {S : ℝ} {v w : ℝ → Amp}, S ≤ T →
    F.gradient.Tangent (F.flow x) v S → F.gradient.Tangent (F.flow x) w S →
    v 0 =ᵐ[volume] w 0 → ∀ t, |t| ≤ S → v t =ᵐ[volume] w t

theorem tangent_intervals :
    ∃ d > 0, d ≤ F.size ∧ ∃ K ≥ 1, ∀ {δ : ℝ} {x : Amp},
      δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        F.TangentInterval K x (F.time / δ) := by
  obtain ⟨d, hd, hdF, hv⟩ := F.first_variation
  obtain ⟨r, hr, _, hu⟩ := F.gradient.tangent_unique
  obtain ⟨K, hK, hb⟩ := F.tangent_energy_bound
  have hg : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  refine ⟨min d (r / F.growth / 2), lt_min hd (half_pos (div_pos hr hg)),
    (min_le_left ..).trans hdF, K, hK, ?_⟩
  intro δ x hδ hx hsize
  have hδd : δ ∈ Ioc 0 d := ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδd.2.trans hdF⟩
  have hsolve := (F.dynamics hx hsize hδF).1
  refine ⟨hsolve, fun w hw => (hv hδd hx hsize hw).1,
    fun w hw => (hv hδd hx hsize hw).2.1, ?_, ?_⟩
  · intro w hw t ht
    obtain ⟨_, heq, S, hS, h⟩ := hv hδd hx hsize hw
    exact hb hδF hx hsize hw t ht (heq t ht).1 ((h 0).2.1 t (ht.trans hS.le))
  · intro S v w hS hv hw
    have hsmall : F.growth * δ < r := by
      rw [mul_comm, ← lt_div_iff₀ hg]
      exact (hδ.2.trans (min_le_right ..)).trans_lt (half_lt_self (div_pos hr hg))
    have hsol := F.solves_of_growth_bound hx hsize (F.public_size hδF) hsmall
    have htime := hS.trans (F.public_time hδ.1).le
    exact hu le_rfl (x := x)
      ⟨hsol.1, fun t ht => hsol.2 t (Icc_subset_Icc (neg_le_neg htime) htime ht)⟩ hv hw

end QG.Scalar.Geometry.EinsteinFlow

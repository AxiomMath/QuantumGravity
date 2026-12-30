import QG.Scalar.Scattering.LowerClock.LowerClockOccupationMajorant
import QG.Scalar.Scattering.LowerClock.LowerClockBandCompression

/-! The norm tail of the physical occupation compression. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c}

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore
open private lowerClock_occupation_sum_le from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum

private def occupationTail (f : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if N / 2 < k then f k else 0

private theorem occupationTail_summable {f : ℕ → ℝ} (hf : Summable f) (h₀ : ∀ i, 0 ≤ f i)
    (N : ℕ) : Summable (occupationTail f N) :=
  hf.of_nonneg_of_le (fun i => by simp only [occupationTail]; split <;> first | exact h₀ i | rfl)
    (fun i => by simp only [occupationTail]; split <;> first | rfl | exact h₀ i)

private theorem occupationTail_tendsto_zero {f : ℕ → ℝ} (hf : Summable f) (h₀ : ∀ i, 0 ≤ f i) :
    Tendsto (fun N => ∑' k, occupationTail f N k) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun N => occupationTail f N k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2*k)] with N hN
    simp [occupationTail, show ¬ N / 2 < k by omega]
  have hm : ∀ N k, ‖occupationTail f N k‖ ≤ f k := by
    intro N k
    simp only [occupationTail]
    split
    · rw [Real.norm_of_nonneg (h₀ k)]
    · simpa only [norm_zero] using h₀ k
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hf h (Eventually.of_forall hm)

private theorem lowerClock_occupationTail_sum_le (N M : ℕ) {f g : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i)
    (K : ℝ) (hK : 0 ≤ K) (W : ℕ → ℕ → ℕ → ℂ)
    (hW : ∀ a ∈ Finset.Icc 2 M, ∀ b ∈ Finset.Icc 2 M,
      ∀ n ∈ Finset.range (min a b - 1), ‖W a b n‖ ≤ f (a-n) * f (b-n) * g n * K)
    (hz : ∀ a ∈ Finset.Icc 2 M, ∀ b ∈ Finset.Icc 2 M,
      ∀ n ∈ Finset.range (min a b - 1), a ≤ N → b ≤ N → W a b n = 0) :
    ‖∑ a ∈ Finset.Icc 2 M, ∑ b ∈ Finset.Icc 2 M, ∑ n ∈ Finset.range (min a b-1),
      W a b n‖ ≤ ((∑' r, occupationTail f N r) * (∑' s, f s) * (∑' n, g n) +
      (∑' r, f r) * (∑' s, occupationTail f N s) * (∑' n, g n) +
      (∑' r, f r) * (∑' s, f s) * (∑' n, occupationTail g N n)) * K := by
  let F := occupationTail f N
  let G := occupationTail g N
  have hF (i) : 0 ≤ F i := by dsimp only [F, occupationTail]; split <;> first | exact hf₀ i | rfl
  have hG (i) : 0 ≤ G i := by dsimp only [G, occupationTail]; split <;> first | exact hg₀ i | rfl
  let q₁ (a b n : ℕ) := F (a-n) * f (b-n) * g n
  let q₂ (a b n : ℕ) := f (a-n) * F (b-n) * g n
  let q₃ (a b n : ℕ) := f (a-n) * f (b-n) * G n
  have hn₁ (a b n : ℕ) : 0 ≤ q₁ a b n := mul_nonneg (mul_nonneg (hF _) (hf₀ _)) (hg₀ _)
  have hn₂ (a b n : ℕ) : 0 ≤ q₂ a b n := mul_nonneg (mul_nonneg (hf₀ _) (hF _)) (hg₀ _)
  have hn₃ (a b n : ℕ) : 0 ≤ q₃ a b n := mul_nonneg (mul_nonneg (hf₀ _) (hf₀ _)) (hG _)
  have hs (a) (ha : a ∈ Finset.Icc 2 M) (b) (hb : b ∈ Finset.Icc 2 M)
      (n) (hn : n ∈ Finset.range (min a b-1)) :
      ‖W a b n‖ ≤ (q₁ a b n + q₂ a b n + q₃ a b n) * K := by
    by_cases h₁ : N / 2 < a-n
    · have he : q₁ a b n = f (a-n) * f (b-n) * g n := by
        simp only [q₁, F, occupationTail, h₁, ite_true]
      exact (hW a ha b hb n hn).trans
        (mul_le_mul_of_nonneg_right (by rw [← he]; linarith [hn₂ a b n, hn₃ a b n]) hK)
    by_cases h₂ : N / 2 < b-n
    · have he : q₂ a b n = f (a-n) * f (b-n) * g n := by
        simp only [q₂, F, occupationTail, h₂, ite_true]
      exact (hW a ha b hb n hn).trans
        (mul_le_mul_of_nonneg_right (by rw [← he]; linarith [hn₁ a b n, hn₃ a b n]) hK)
    by_cases h₃ : N / 2 < n
    · have he : q₃ a b n = f (a-n) * f (b-n) * g n := by
        simp only [q₃, G, occupationTail, h₃, ite_true]
      exact (hW a ha b hb n hn).trans
        (mul_le_mul_of_nonneg_right (by rw [← he]; linarith [hn₁ a b n, hn₂ a b n]) hK)
    · have hn' := Finset.mem_range.mp hn
      rw [hz a ha b hb n hn (by omega) (by omega), norm_zero]
      exact mul_nonneg (add_nonneg (add_nonneg (hn₁ a b n) (hn₂ a b n)) (hn₃ a b n)) hK
  have hF' := occupationTail_summable hf hf₀ N
  have hG' := occupationTail_summable hg hg₀ N
  calc
    _ ≤ ∑ a ∈ Finset.Icc 2 M, ∑ b ∈ Finset.Icc 2 M, ∑ n ∈ Finset.range (min a b-1),
        (q₁ a b n + q₂ a b n + q₃ a b n) * K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hs a ha b hb n hn)
    _ ≤ _ := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_right _ hK
      exact add_le_add (add_le_add
        (lowerClock_occupation_sum_le M F f g hF hf₀ hg₀ hF' hf hg)
        (lowerClock_occupation_sum_le M f F g hf₀ hF hg₀ hf hF' hg))
        (lowerClock_occupation_sum_le M f f G hf₀ hf₀ hG hf hf hG')

private theorem lowerClock_cut_contract (B : ℝ) (N : ℕ) (u : x.H.E) :
    ‖cut x B N u‖ ≤ ‖u‖ := by
  rw [LowerClock.cut_apply_eq_gate]
  exact (lowerClock_gate_contract B _).trans
    ((fromSpectral x.F.number).toEvents.contract measurableSet_Iic u)

private theorem lowerClock_cut_residual_wave (B : ℝ) {N M a : ℕ} (hN : N ≤ M)
    (ha : a ∈ Finset.Icc 2 N) (u : x.H.E) :
    x.F.wave a (cut x B M (u - cut x B N u)) =ᵐ[volume] 0 := by
  have ha' : a ∈ Finset.Icc 2 M :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2.trans hN⟩
  filter_upwards [LowerClock.cut_wave x B M a (u - cut x B N u),
    fock_wave_sub x.F a u (cut x B N u), LowerClock.cut_wave x B N a u] with z hM hsub hcut
  change x.F.wave a (cut x B M (u - cut x B N u)) z = (0 : Spins a → ℂ)
  rw [hM, hsub, Pi.sub_apply, hcut]
  by_cases hE : (freeTotal c.hbar z).1 ∈ LowerClock.energySlice c B a
  · rw [ite_eq_left ⟨ha', hE⟩, ite_eq_left ⟨ha, hE⟩, sub_self]
  · simp [hE]

private theorem lowerClock_opNorm_of_core_entries (R : Op x.H) {D : ℝ}
    (hD : 0 ≤ D) (hR : ∀ u v : collisionCoreSubmodule x,
      ‖⟪(v : x.H.E), R u⟫_ℂ‖ ≤ D * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖) : ‖R‖ ≤ D := by
  have hv (u : collisionCoreSubmodule x) (v : x.H.E) : ‖⟪v, R u⟫_ℂ‖ ≤ D * ‖(u : x.H.E)‖ * ‖v‖ := by
    have hc : Continuous (fun z : x.H.E => ⟪z, R u⟫_ℂ) := continuous_id.inner continuous_const
    exact closure_minimal (fun z hz => hR u ⟨z, hz⟩)
      (isClosed_le hc.norm (continuous_const.mul continuous_norm)) (dense_collisionCore x v)
  have hu (u v : x.H.E) : ‖⟪v, R u⟫_ℂ‖ ≤ D * ‖u‖ * ‖v‖ := by
    have hc : Continuous (fun z : x.H.E => ⟪v, R z⟫_ℂ) := continuous_const.inner R.continuous
    exact closure_minimal (fun z hz => hv ⟨z, hz⟩ v)
      (isClosed_le hc.norm ((continuous_const.mul continuous_norm).mul continuous_const))
      (dense_collisionCore x u)
  refine R.opNorm_le_bound hD fun u => ?_
  have h := hu u (R u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
  by_cases hzu : ‖R u‖ = 0
  · rw [hzu]
    positivity
  · have hp : 0 < ‖R u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzu)
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [pow_two] using h

private theorem lowerClock_bandCompression_tendsto (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ} (hB : B ∈ Ioo 0 (min (c.mass/2) c.vertex⁻¹))
    (b : ℕ) (R : Op x.H)
    (hentry : ∀ M (u v : collisionCoreSubmodule x), finiteCount x M u → finiteCount x M v →
      ⟪(v : x.H.E), R u⟫_ℂ = LowerClock.band p A ϑ d b M (cut x B M u) (cut x B M v))
    (f g : ℕ → ℝ) (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i)
    (hterm : ∀ M u v r s n, 2 ≤ r → 2 ≤ s →
      ‖RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d b)) (ActiveBands.block d A c b r s)) n
        (cut x B M u) (cut x B M v)‖ ≤ f r * f s * g n * (‖cut x B M u‖ * ‖cut x B M v‖)) :
    Tendsto (fun N => cut x B N * R * cut x B N) atTop (𝓝 R) := by
  let S := ∑' k, f k
  let T := ∑' k, g k
  let δ (N : ℕ) := (∑' k, occupationTail f N k) * S * T +
    S * (∑' k, occupationTail f N k) * T + S * S * (∑' k, occupationTail g N k)
  have hδ (N : ℕ) : 0 ≤ δ N := by
    have h₁ : 0 ≤ ∑' k, occupationTail f N k := tsum_nonneg fun k => by
      unfold occupationTail; split <;> first | exact hf₀ k | rfl
    have h₂ : 0 ≤ ∑' k, occupationTail g N k := tsum_nonneg fun k => by
      unfold occupationTail; split <;> first | exact hg₀ k | rfl
    dsimp only [δ, S, T]
    have hS : 0 ≤ S := tsum_nonneg hf₀
    have hT : 0 ≤ T := tsum_nonneg hg₀
    change 0 ≤ _ * S * T + S * _ * T + S * S * _
    positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h₁ := occupationTail_tendsto_zero hf hf₀
    have h₂ := occupationTail_tendsto_zero hg hg₀
    simpa only [δ, zero_mul, mul_zero, add_zero] using
      (((h₁.mul_const S).mul_const T).add ((h₁.const_mul S).mul_const T)).add (h₂.const_mul (S*S))
  have ht (N : ℕ) : ‖R - cut x B N * R * cut x B N‖ ≤ 4 * δ N := by
    let P := cut x B N
    have hPadj : P.adjoint = P := lowerClock_cut_adjoint B N
    have hCore (u : x.H.E) : P u ∈ collisionCoreSubmodule x :=
      ⟨N, B, LowerClock.cut_boundedEnergy x B N u, lowerClock_cut_count B N u⟩
    let Q (u : collisionCoreSubmodule x) : collisionCoreSubmodule x := ⟨P u, hCore u⟩
    have hres (u : collisionCoreSubmodule x) : ‖(↑(u - Q u) : x.H.E)‖ ≤ 2 * ‖(u : x.H.E)‖ := by
      exact (norm_sub_le _ _).trans (by linarith [lowerClock_cut_contract B N (u : x.H.E)])
    have hbnd (u v : collisionCoreSubmodule x) (o : Bool) :
        ‖⟪(↑(if o then v else v - Q v) : x.H.E), R (if o then u - Q u else Q u)⟫_ℂ‖ ≤
          2 * δ N * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ := by
      let U : collisionCoreSubmodule x := if o then u - Q u else Q u
      let V : collisionCoreSubmodule x := if o then v else v - Q v
      have hUeq : (↑U : x.H.E) = if o then (↑u : x.H.E) - ↑(Q u) else ↑(Q u) := by
        cases o <;> rfl
      rw [← hUeq]
      let M := max N (max U.property.choose V.property.choose)
      have hNM : N ≤ M := le_max_left _ _
      have hU : finiteCount x M U := finiteCount_mono
        ((le_max_left _ _).trans (le_max_right _ _)) U.property.choose_spec.choose_spec.2
      have hV : finiteCount x M V := finiteCount_mono
        ((le_max_right _ _).trans (le_max_right _ _)) V.property.choose_spec.choose_spec.2
      change ‖⟪(V : x.H.E), R U⟫_ℂ‖ ≤ _
      rw [hentry M U V hU hV]
      let K := ‖cut x B M U‖ * ‖cut x B M V‖
      let W (a s n : ℕ) := RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d b))
          (ActiveBands.block d A c b (a-n) (s-n))) n (cut x B M U) (cut x B M V)
      change ‖∑ a ∈ Finset.Icc 2 M, ∑ s ∈ Finset.Icc 2 M,
        ∑ n ∈ Finset.range (min a s-1), W a s n‖ ≤ _
      have hBnd := lowerClock_occupationTail_sum_le N M hf hg hf₀ hg₀ K (by dsimp only [K]; positivity) W
        (fun a _ s _ n hn => by
          have hn' := Finset.mem_range.mp hn
          exact hterm M U V (a-n) (s-n) n (by omega) (by omega))
        (fun a ha s hs n hn haN hsN => by
          have hn' := Finset.mem_range.mp hn
          have ha' : a ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, haN⟩
          have hs' : s ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, hsN⟩
          cases o
          · have hz := lowerClock_cut_residual_wave B hNM hs' (v : x.H.E)
            have hzero : x.F.wave ((s-n)+n) (cut x B M V) =ᵐ[volume] 0 := by
              rw [show s-n+n = s by omega]
              simpa only [V, Bool.false_eq_true, ite_false, Submodule.coe_sub] using hz
            exact lowerClock_band_lift_zero_right p A ϑ d b (by omega) (by omega) n _ _ hzero
              (lowerClock_allBandDomain p d A hA hS hrows ϑ hB b M V U s hs a ha n (by rwa [min_comm]))
          · have hz := lowerClock_cut_residual_wave B hNM ha' (u : x.H.E)
            have hzero : x.F.wave ((a-n)+n) (cut x B M U) =ᵐ[volume] 0 := by
              rw [show a-n+n = a by omega]
              simpa only [U, ite_true, Submodule.coe_sub] using hz
            exact lowerClock_lifted_zero_left p (by omega) (by omega) ϑ
              (w := some (ActiveBands.width d b)) (ActiveBands.width_bounds d b) _ n _ _ hzero
              (lowerClock_allBandDomain p d A hA hS hrows ϑ hB b M U V a ha s hs n hn))
      refine hBnd.trans ?_
      change δ N * K ≤ _
      rw [show 2 * δ N * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ =
        δ N * (2 * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖) by ring]
      apply mul_le_mul_of_nonneg_left _ (hδ N)
      refine (mul_le_mul (lowerClock_cut_contract B M _) (lowerClock_cut_contract B M _)
        (norm_nonneg _) (norm_nonneg _)).trans ?_
      cases o
      · simp only [U, V, Bool.false_eq_true, ite_false]
        rw [show 2 * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖ =
          ‖(u : x.H.E)‖ * (2 * ‖(v : x.H.E)‖) by ring]
        exact mul_le_mul (lowerClock_cut_contract B N _) (hres v) (norm_nonneg _) (norm_nonneg _)
      · simp only [U, V, ite_true]
        exact mul_le_mul_of_nonneg_right (hres u) (norm_nonneg _)
    refine lowerClock_opNorm_of_core_entries _ (by positivity [hδ N]) fun u v => ?_
    change ‖⟪(v : x.H.E), (R - P * R * P) u⟫_ℂ‖ ≤ _
    rw [sub_apply, inner_sub_right, mul_apply_eq_comp, mul_apply_eq_comp, ← P.adjoint_inner_left, hPadj]
    have he :
        ⟪(v : x.H.E), R u⟫_ℂ - ⟪P v, R (P u)⟫_ℂ =
          ⟪(v : x.H.E), R ((u : x.H.E) - P u)⟫_ℂ +
            ⟪(v : x.H.E) - P v, R (P u)⟫_ℂ := by
      rw [map_sub, inner_sub_right, inner_sub_left]
      abel
    rw [he]
    exact (norm_add_le _ _).trans <| (add_le_add
      (by simpa only [ite_true, Submodule.coe_sub] using hbnd u v true)
      (by simpa only [Bool.false_eq_true, ite_false, Submodule.coe_sub] using hbnd u v false)).trans_eq
      (by ring)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun N => by simpa only [dist_eq_norm, norm_sub_rev] using ht N)
  simpa only [mul_zero] using hδlim.const_mul 4

/-- The genuine occupation compressions approach the represented angular
operator in norm, so conjugation by the free group has a uniform error. -/
theorem lowerClock_gatedCompression_tendsto (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ G : LowerClockGatedOperator p A ϑ d B,
      Tendsto (fun N => cut x B N * G.op * cut x B N) atTop (𝓝 G.op) := by
  obtain ⟨E₁, hE₁, hBands⟩ := lowerClock_bandOperators p A ϑ d hA hS hrows
  obtain ⟨E₂, hE₂, hMajorant⟩ := lowerClock_band_occupationMajorant p d A hA hS hrows ϑ
  let E₃ := min (c.mass / 4) (c.vertex⁻¹ / 2)
  have hcM := planck_pos c
  have hcV := vertex_pos c
  have hE₃ : 0 < E₃ := lt_min (by positivity) (by positivity)
  refine ⟨min (min E₁ E₂) E₃, lt_min (lt_min hE₁ hE₂) hE₃, fun B hB G => ?_⟩
  have hB₁ : B ∈ Ioc 0 E₁ := ⟨hB.1, (hB.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩
  have hB₂ : B ∈ Ioc 0 E₂ := ⟨hB.1, (hB.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  have hB₃ : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) := by
    have h := hB.2.trans (min_le_right _ _)
    exact ⟨hB.1, lt_min ((h.trans (min_le_left _ _)).trans_lt (by linarith))
      ((h.trans (min_le_right _ _)).trans_lt (by linarith [inv_pos.mpr hcV]))⟩
  obtain ⟨R, hR, hSum, hEntry⟩ := hBands B hB₁ G
  let P := cut x B
  have hP (N : ℕ) : ‖P N‖ ≤ 1 := (P N).opNorm_le_bound zero_le_one fun u => by
    simpa only [one_mul] using lowerClock_cut_contract B N u
  have hBand (b : ℕ) : Tendsto (fun N => P N * R b * P N) atTop (𝓝 (R b)) := by
    obtain ⟨f, g, hf, hg, hf₀, hg₀, hterm⟩ := hMajorant B hB₂ b
    exact lowerClock_bandCompression_tendsto p A d ϑ hA hS hrows hB₃ b (R b)
      (hEntry b) f g hf hg hf₀ hg₀ hterm
  have hDom (N b : ℕ) : ‖P N * R b * P N‖ ≤ ‖R b‖ := by
    calc
      _ ≤ ‖P N * R b‖ * ‖P N‖ := norm_mul_le _ _
      _ ≤ (‖P N‖ * ‖R b‖) * ‖P N‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖R b‖) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (hP N) (norm_nonneg _)) (hP N) (norm_nonneg _)
        (mul_nonneg zero_le_one (norm_nonneg _))
      _ = _ := by simp
  have h := tendsto_tsum_of_dominated_convergence hR hBand (Eventually.of_forall hDom)
  rw [hSum.tsum_eq] at h
  apply h.congr
  intro N
  let S := ContinuousLinearMap.mulLeftRight ℂ (Op x.H) (P N) (P N)
  exact (S.hasSum hSum).tsum_eq

end QG.Scalar.Scattering

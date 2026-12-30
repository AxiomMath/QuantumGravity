import QG.Scalar.Scattering.Trees.Vertices.Nonzero
import QG.Scalar.Scattering.Trees.Vertices.Product
import QG.Scalar.Scattering.SoftLimits.Packets.Singleton

/-! Construct a nonnegative compact envelope, localize it away from its
other ordered images and normalize by the physical packet injection. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

private theorem separated_bump {n : ℕ} (k : Shell n) (hi : Function.Injective k)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ContDiffBump k, A.rOut < δ ∧ ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → A (k ∘ σ) = 0 := by
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → r < dist (k ∘ σ) k := by
    apply eventually_all.mpr
    intro σ
    by_cases h : σ = 1
    · exact Eventually.of_forall fun _ hs => (hs h).elim
    have hne : k ∘ σ ≠ k := by
      intro he
      exact h (Equiv.ext fun j => hi (congrFun he j))
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hne)] with r hr _
    exact hr.2
  obtain ⟨r, hr, hs⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and hsep).exists
  let A : ContDiffBump k := ⟨r/2, r, half_pos hr.1, half_lt_self hr.1⟩
  exact ⟨A, hr.2, fun σ h => A.zero_of_le_dist (hs σ h).le⟩

theorem normalized_product {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} (k : Shell n) (hi : Function.Injective k) (δ : ℝ) (hδ : 0 < δ)
    (hk : ∀ q ∈ Metric.closedBall k δ, ∀ l, q l ≠ 0)
    (f : Fin n → Amp)
    (hf : ∀ l v, v ≠ 0 → ∀ a (m : ℕ), ContDiffAt ℝ m (fun z => f l z a) v)
    (hsc : ∀ l v, v ≠ 0 → Screen v (f l v)) (i : Spins n)
    (hn : ∀ l, f l (k l) (i l) ≠ 0) :
    ∃ A : Shell n → ℝ, (∀ q, 0 ≤ A q) ∧ 0 < A k ∧
      supported (Metric.closedBall k δ) (productPacket A f) ∧
      (∀ j (m : ℕ), ContDiff ℝ m (fun q => productPacket A f q j)) ∧
      ‖p.inject n (productPacket A f)‖ = 1 := by
  obtain ⟨A, hA, hs⟩ := separated_bump k hi δ hδ
  have hc := isCompact_closedBall k δ
  have hsm (m : ℕ) : ContDiff ℝ m (⇑A) := A.contDiff
  have hst (q : Shell n) (h : q ∉ Metric.closedBall k δ) : A q = 0 :=
    A.zero_of_le_dist (hA.le.trans (le_of_not_ge (mt Metric.mem_closedBall.mpr h)))
  let u := productPacket A f
  have hu := productPacket_supported A f hc hk hsm hst hf hsc
  have hcu := productPacket_smooth A f hc hk hsm hst hf
  have horder := ((smooth_singleton c hc hk hu hcu).1 u rfl).2.1
  have hcenter : A k = 1 := A.one_of_mem_closedBall (Metric.mem_closedBall_self A.rIn_pos.le)
  have hne : u k i ≠ 0 := by
    change (A k : ℂ) * (∏ l, f l (k l) (i l)) ≠ 0
    rw [hcenter, Complex.ofReal_one, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hn l
  have hperm (σ : Equiv.Perm (Fin n)) (h : σ ≠ 1) : u (k ∘ σ) = 0 := by
    funext j
    simp [u, productPacket, hs σ h]
  have hpos := norm_pos_iff.mpr (inject_ne_zero_of_separated p u horder
    (fun j => (hcu j 0).continuous) k (hk k (Metric.mem_closedBall_self hδ.le)) i hne hperm)
  let a := ‖p.inject n u‖⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  let B (q : Shell n) := a * A q
  have hB (m : ℕ) : ContDiff ℝ m B := contDiff_const.mul (hsm m)
  have hBst (q : Shell n) (h : q ∉ Metric.closedBall k δ) : B q = 0 := by simp [B, hst q h]
  have hv := productPacket_supported B f hc hk hB hBst hf hsc
  have hcv := productPacket_smooth B f hc hk hB hBst hf
  refine ⟨B, fun q => mul_nonneg ha.le (A.nonneg' q), by simpa [B, hcenter] using ha, hv, hcv, ?_⟩
  have hvo := ((smooth_singleton c hc hk hv hcv).1 _ (Set.mem_singleton _)).2.1
  have heq : productPacket B f = a • u := by
    funext q j
    simp only [u, B, productPacket, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [heq] at hvo ⊢
  rw [inject_scale_norm p a ha horder hvo]
  exact inv_mul_cancel₀ hpos.ne'

end QG.Scalar.Scattering

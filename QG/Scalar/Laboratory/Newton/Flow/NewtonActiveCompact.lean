import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Boson.AmpSpace
import Mathlib.Topology.Sequences

/-! A compactness test for all active dyads near a positive reference set.
The energy inputs may move independently of the radius and stage. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Canonical.CellRegion

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem active_subsequence {c : Constants} {a : ℝ} (ha : 0 < a) {e L : ℕ → ℝ}
    {i : ℕ → ℕ} {E : ℝ} (hE : 0 < E) (he : Tendsto e atTop (𝓝 E))
    (hL : ∀ n, 0 < L n) (ht : Tendsto L atTop atTop)
    (hMass : ∀ n, movingOrderedWaitTaylorMassProfile c a (L n / scale (i n) * e n) ≠ 0) :
    ∃ s > (0 : ℝ), s * E ∈ Icc (5/8 * (c.mass*a)) (7/4 * (c.mass*a)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (i ∘ φ) atTop atTop ∧
        Tendsto (fun n => L (φ n) / scale (i (φ n))) atTop (𝓝 s) := by
  let u n := L n / scale (i n) * e n
  have hu (n : ℕ) : u n ∈ Icc (5/8 * (c.mass*a)) (7/4 * (c.mass*a)) :=
    Ioo_subset_Icc_self (movingOrderedWaitTaylorMassProfile_support c ha (hMass n))
  obtain ⟨t,ht',φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hu
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ht₀ : 0 < t := (by positivity : 0 < 5/8 * (c.mass*a)).trans_le ht'.1
  have hs := div_pos ht₀ hE
  have he' := he.comp hφ.tendsto_atTop
  have hRatio : Tendsto (fun n => L (φ n) / scale (i (φ n))) atTop (𝓝 (t / E)) := by
    refine (hlim.div he' hE.ne').congr' ?_
    filter_upwards [he'.eventually (eventually_gt_nhds hE)] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  have hScale : Tendsto (fun n => scale (i (φ n))) atTop atTop := by
    refine ((ht.comp hφ.tendsto_atTop).atTop_mul_pos (inv_pos.mpr hs)
      (hRatio.inv₀ hs.ne')).congr fun n => ?_
    change L (φ n) * (L (φ n) / scale (i (φ n)))⁻¹ = _
    rw [inv_div, ← mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ (hL _).ne']
  refine ⟨t / E,hs,by rw [div_mul_cancel₀ _ hE.ne']; exact ht',φ,hφ,?_,hRatio⟩
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [hScale.eventually_ge_atTop (scale k)] with n hn
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hn

/-- It suffices to prove the desired property on sequences approaching
one member of the compact set at one positive limiting scale ratio.
The resulting radius and lower threshold work for the entire set. -/
theorem newton_active_compact {c : Constants} {a : ℝ} (ha : 0 < a)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hc : IsCompact (ampLp '' Q))
    {Z : Type*} (u : Z → Amp) (valid : Z → Prop) (P : ℝ → ℕ → Z → Prop)
    (hSeq : ∀ y ∈ Q, ∀ (L : ℕ → ℝ) (i : ℕ → ℕ) (f : ℕ → Z),
      (∀ n, 0 < L n) → Tendsto L atTop atTop → Tendsto i atTop atTop →
      (∀ n, Amplitude (u (f n))) → (∀ n, valid (f n)) →
      Tendsto (fun n => normAmp (u (f n) - y)) atTop (𝓝 0) →
      (∀ n, movingOrderedWaitTaylorMassProfile c a
        (L n / scale (i n) * normAmp (u (f n)) ^ 2) ≠ 0) →
      ∀ s > (0 : ℝ), s * normAmp y ^ 2 ∈ Icc (5/8 * (c.mass*a)) (7/4 * (c.mass*a)) →
        Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s) →
        ∀ᶠ n in atTop, P (L n) (i n) (f n)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L in atTop, ∀ p ∈ Q, ∀ f : Z, Amplitude (u f) → valid f →
      normAmp (u f - p) ≤ ρ → ∀ i, movingOrderedWaitTaylorMassProfile c a
        (L / scale i * normAmp (u f) ^ 2) ≠ 0 → P L i f := by
  classical
  by_contra! hNo
  let δ (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have bad (n : ℕ) : ∃ L : ℝ, (n:ℝ)+1 ≤ L ∧ ∃ p ∈ Q, ∃ f : Z, Amplitude (u f) ∧
      valid f ∧ normAmp (u f - p) ≤ δ n ∧ ∃ i, movingOrderedWaitTaylorMassProfile c a
        (L / scale i * normAmp (u f) ^ 2) ≠ 0 ∧ ¬ P L i f :=
    frequently_atTop.mp (hNo (δ n) (by dsimp only [δ]; positivity)) _
  choose L hL p hp f hf hv hNear i hMass hBad using bad
  have hL₀ n : 0 < L n := (by positivity : 0 < (n:ℝ)+1).trans_le (hL n)
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hL n))
      tendsto_natCast_atTop_atTop
  obtain ⟨_,⟨y,hy,rfl⟩,φ,hφ,hpLim⟩ := hc.tendsto_subseq (x := fun n => ampLp (p n))
    (fun n => mem_image_of_mem _ (hp n))
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDiff : Tendsto (fun n => ampLp (u (f (φ n))) - ampLp (p (φ n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hδ.comp hφ.tendsto_atTop)
    rw [← ampLp_sub (hf _) (hQ _ (hp _)).1, ampLp_norm (amplitude_sub (hf _) (hQ _ (hp _)).1)]
    exact hNear _
  have hLim : Tendsto (fun n => ampLp (u (f (φ n)))) atTop (𝓝 (ampLp y)) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hDiff.add hpLim
  have he : Tendsto (fun n => normAmp (u (f (φ n))) ^ 2) atTop (𝓝 (normAmp y ^ 2)) := by
    simpa only [ampLp_norm (hf _),ampLp_norm (hQ _ hy).1] using hLim.norm.pow 2
  obtain ⟨s,hs,hCollar,ψ,hψ,hi,hRatio⟩ :=
    active_subsequence (L := L ∘ φ) (i := i ∘ φ) ha (pow_pos (hQ _ hy).2 2) he
      (fun n => hL₀ _) (ht.comp hφ.tendsto_atTop) (fun n => hMass (φ n))
  let k := φ ∘ ψ
  have hY := (ampLp_tendsto (fun n => hf (k n)) (hQ _ hy).1).mp (hLim.comp hψ.tendsto_atTop)
  obtain ⟨n,hn⟩ := (hSeq y hy (L ∘ k) (i ∘ k) (f ∘ k) (fun _ => hL₀ _)
    (ht.comp (hφ.comp hψ).tendsto_atTop) hi (fun _ => hf _) (fun _ => hv _) hY
    (fun _ => hMass _) s hs hCollar hRatio).exists
  exact hBad (k n) hn

end QG.Scalar.Laboratory

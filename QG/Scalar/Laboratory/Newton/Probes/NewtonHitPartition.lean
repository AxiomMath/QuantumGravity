import QG.Scalar.Laboratory.Newton.Probes.NewtonHitThreshold
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-! Finite threshold expansions of the removed momentum and spin kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Fields Recognition
open private hitThreshold_sum from QG.Scalar.Laboratory.Newton.Probes.NewtonHitThreshold
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hitProbe_indicator (h : Space3 → ℝ) (f : Amp) (t : ℝ) (x : Modes 1) :
    relativeEntry_countProbe ((h ⁻¹' Iic t).indicator f) 0 x =
      if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0 := by
  by_cases hx : h (x.1 0) ≤ t
  · simp only [ite_eq_left hx, relativeEntry_countProbe,
      indicator_of_mem (show x.1 0 ∈ h ⁻¹' Iic t from hx)]
  · simp only [ite_eq_right hx, relativeEntry_countProbe,
      indicator_of_notMem (show x.1 0 ∉ h ⁻¹' Iic t from hx), Pi.zero_apply, map_zero, mul_zero]

private theorem hitProbe_sub (f g : Amp) (x : Modes 1) :
    relativeEntry_countProbe (f - g) 0 x =
      relativeEntry_countProbe f 0 x - relativeEntry_countProbe g 0 x := by
  simp only [relativeEntry_countProbe, Pi.sub_apply, map_sub, mul_sub]

/-- Every threshold of a supported amplitude is approximated uniformly in
the removed-leg L² norm by finitely many supported physical amplitudes. -/
theorem newton_hit_threshold_partition (h : Space3 → ℝ) (hh : Measurable h) (f : Amp)
    (hf : Amplitude f) {V : Set Space3} (hSupport : ∀ᵐ k ∂volume, k ∉ V → f k = 0)
    (hNoAtom : ∀ t : ℝ, ∀ᵐ k ∂volume, k ∈ V → h k ≠ t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (d : ℕ) (u : Fin d → Amp), (∀ i, Amplitude (u i)) ∧
      (∀ i, ∀ᵐ k ∂volume, k ∉ V → u i k = 0) ∧ ∃ a : Fin d → ℝ,
      let K (t : ℝ) (x : Modes 1) : ℂ :=
        (if h (x.1 0) ≤ t then relativeEntry_countProbe f 0 x else 0) -
          ∑ i, if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0
      ∀ t, MemLp (K t) 2 (dm 1) ∧ (∫ x, ‖K t x‖ ^ 2 ∂dm 1) ≤ δ ^ 2 := by
  let g := relativeEntry_countProbe f 0
  let p (x : Modes 1) := x.1 0
  let H (x : Modes 1) := h (p x)
  let K₀ (t : ℝ) (x : Modes 1) := if H x ≤ t then g x else 0
  let F := newtonHitThresholdLp (μ := dm 1) H g
  have hg : MemLp g 2 (dm 1) := relativeEntry_countProbe_memLp hf 0
  have hp : Measure.QuasiMeasurePreserving p (dm 1) volume :=
    (volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins 1))))
  have hH : Measurable H := hh.comp hp.measurable
  have hLevels (t : ℝ) : ∀ᵐ x ∂dm 1, g x ≠ 0 → H x ≠ t := by
    filter_upwards [hp.ae hSupport, hp.ae (hNoAtom t)] with x hs ht hgx
    refine ht ?_
    by_contra hx
    apply hgx
    change p x ∉ V at hx
    simp only [g, relativeEntry_countProbe, show f (x.1 0) = 0 from hs hx,
      Pi.zero_apply, map_zero, mul_zero]
  have hF : Continuous F := newton_hit_threshold_continuous H hH hg hLevels
  have hBot : F ⊥ = 0 := by
    have hEmpty : ((fun x => (H x : EReal)) ⁻¹' Iic ⊥) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => EReal.coe_ne_bot (H x) (bot_unique hx)
    change sqRep (dm 1) (((fun x => (H x : EReal)) ⁻¹' Iic ⊥).indicator g) = 0
    rw [hEmpty, indicator_empty]
    exact sqZero (dm 1)
  have hMask (t : ℝ) : ((fun x => (H x : EReal)) ⁻¹' Iic (t : EReal)).indicator g = K₀ t := by
    funext x
    simp only [indicator_apply, mem_preimage, mem_Iic, EReal.coe_le_coe_iff, K₀]
  have hCut (t : ℝ) : MemLp (K₀ t) 2 (dm 1) :=
    hMask t ▸ newton_hit_threshold_memLp H hH hg (t : EReal)
  have hRep (t : ℝ) : F t = sqRep (dm 1) (K₀ t) :=
    congrArg (sqRep (dm 1)) (hMask t)
  have hAtBot : Tendsto (fun t : ℝ => F t) atBot (𝓝 0) := by
    change Tendsto (F ∘ Real.toEReal) atBot (𝓝 0)
    rw [← hBot]
    exact (hF.tendsto ⊥).comp EReal.tendsto_coe_atBot
  obtain ⟨d, a, hGrid⟩ := newton_hit_threshold_grid (fun t : ℝ => F t)
    (hF.comp continuous_coe_real_ereal) hAtBot ((hF.tendsto ⊤).comp EReal.tendsto_coe_atTop) hδ
  let G : ℕ → Amp
    | 0 => 0
    | j + 1 => (h ⁻¹' Iic (a j)).indicator f
  have hG (j : ℕ) : Amplitude (G j) := by
    cases j with
    | zero => exact zero_amplitude
    | succ j =>
      have hs : MeasurableSet (h ⁻¹' Iic (a j)) := hh measurableSet_Iic
      simpa only [compl_compl] using amplitude_offBand hs.compl hf
  have hGS (j : ℕ) : ∀ᵐ k ∂volume, k ∉ V → G j k = 0 := by
    cases j with
    | zero => exact ae_of_all _ fun _ _ => rfl
    | succ j =>
      filter_upwards [hSupport] with k hk hNot
      simp [G, indicator_apply, hk hNot]
  let u (i : Fin d) := G (i.val + 1) - G i.val
  have hZero : relativeEntry_countProbe (0 : Amp) 0 = 0 := by
    funext x
    simp [relativeEntry_countProbe]
  refine ⟨d, u, fun i => amplitude_sub (hG (i.val + 1)) (hG i.val), fun i => ?_, fun i => a i, ?_⟩
  · filter_upwards [hGS (i.val + 1), hGS i.val] with k hu₁ hu₂ hk
    simp [u, hu₁ hk, hu₂ hk]
  · intro scaledKernel t
    obtain ⟨k, hk, hOrder, hError⟩ := hGrid t
    let K (x : Modes 1) := K₀ t x - ∑ i : Fin d, if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0
    have hSum (x : Modes 1) :
        (∑ i : Fin d, if a i ≤ t then relativeEntry_countProbe (u i) 0 x else 0) =
          relativeEntry_countProbe (G k) 0 x := by
      let b (j : ℕ) := relativeEntry_countProbe (G j) 0 x
      simp only [u, hitProbe_sub]
      exact (hitThreshold_sum a b hk hOrder).trans
        (sub_eq_self.mpr (show b 0 = 0 from congrFun hZero x))
    have hK : K = K₀ t - relativeEntry_countProbe (G k) 0 :=
      funext fun x => by simp only [K, hSum, Pi.sub_apply]
    have hVec : sqRep (dm 1) (relativeEntry_countProbe (G k) 0) =
        if k = 0 then 0 else F (a (k - 1)) := by
      cases k with
      | zero =>
        rw [ite_eq_left rfl, show G 0 = 0 from rfl, hZero, sqZero]
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, hRep]
        exact congrArg (sqRep (dm 1)) (funext (hitProbe_indicator h f (a j)))
    have hGK := relativeEntry_countProbe_memLp (hG k) 0
    have hD := (hCut t).sub hGK
    change MemLp K 2 (dm 1) ∧ (∫ x, ‖K x‖ ^ 2 ∂dm 1) ≤ δ ^ 2
    rw [hK]
    refine ⟨hD, ?_⟩
    rw [← sqNorm hD, sqSub (hCut t) hGK, ← hRep, hVec]
    exact pow_le_pow_left₀ (norm_nonneg _) hError 2

end QG.Scalar.Laboratory

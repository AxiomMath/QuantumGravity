import QG.Scalar.Measurements.Stations.Waves.StationWaveWard
import Mathlib.MeasureTheory.Integral.Prod

/-! Identify the strong radial pairing with the scalar source integrals. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem launchSlice_integrable {f Y : QuotientPoint → ℝ} (hf : Continuous f)
    {K : Set QuotientPoint} (hK : IsCompact K) (hs : tsupport f ⊆ K)
    (hY : ∀ p ∈ tsupport f, ContinuousAt Y p) :
    Integrable (fun p => f p * Y p) volume := by
  have hOff (p : QuotientPoint) (hp : p ∉ tsupport f) : f p * Y p = 0 :=
    by rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have hF : Continuous (fun p => f p * Y p) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport f
    · exact hf.continuousAt.mul (hY p hp)
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hp] with q hq
      exact (hOff q hq).symm
  exact hF.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun p hp => hOff p fun h => hp (hs h))

private theorem launchSlice_fubini {l : ℝ} (hl : 0 ≤ l) {F : QuotientPoint → ℝ}
    (hF : Integrable F volume) (hOff : ∀ s ∉ Ioc (0:ℝ) l, ∀ x, F (s,x) = 0) :
    (∫ p, F p) = ∫ s in (0:ℝ)..l, ∫ x, F (s,x) := by
  rw [intervalIntegral.integral_of_le hl, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_prod F hF
  · intro s hs
    simp only [hOff s hs, integral_zero]

theorem stationLaunchSlice {b d l : ℝ} (hb : 0 < b) (hl : 0 < l) (hd : b ≤ d)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard d (-b) u v W) {χ₀ : QuotientPoint → ℝ}
    {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g)
    (hPath : ∀ w m, m.type = .odd → ∀ s, ⇑(P.path w m s) =ᵐ[volume]
      fun x => stationWaveLoad χ₀ (W w m) (s,x))
    {f f₀ : QuotientPoint → ℝ} (hf : Continuous f) (hf₀ : Continuous f₀)
    (hs : ∀ a ∈ tsupport f ∪ tsupport f₀,
      0 < a.1 ∧ a.1 < l ∧ 0 < a.2 ∧ a.1+a.2 ≤ b ∧ χ₀ a = 1)
    {U : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hU : ∀ s, ⇑(U s) =ᵐ[volume] fun x => f (s,x) - f₀ (s,x))
    (w : Label) {m : ModeIndex} (hm : m.type = .odd) :
    (∫ s in (0:ℝ)..l, ⟪P.path w m s,U s⟫_ℝ) =
      (∫ p, f p * W w m p) - ∫ s in (0:ℝ)..l, ∫ x in (0:ℝ)..b, W w m (s,x) * f₀ (s,x) := by
  let K := tsupport f ∪ tsupport f₀
  let R := Ioc (0:ℝ) l ×ˢ Ioc (0:ℝ) b
  have hR : K ⊆ R := by
    intro p hp
    obtain ⟨hs₀, hsl, hx₀, hbx, _⟩ := hs p hp
    exact ⟨⟨hs₀, hsl.le⟩, ⟨hx₀, by linarith⟩⟩
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_tsupport f).union (isClosed_tsupport f₀))
      (hR.trans fun _ hp => ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)
  let Y := W w m
  have hY (p : QuotientPoint) (hp : p ∈ K) : ContinuousAt Y p := by
    obtain ⟨hs₀, _, hx₀, hbx, _⟩ := hs p hp
    exact ((hWave w m hm).regular p (by linarith) (hbx.trans hd) hx₀).continuousAt
  let F (p : QuotientPoint) := f p * Y p
  let G (p : QuotientPoint) := f₀ p * Y p
  have hF : Integrable F volume :=
    launchSlice_integrable hf hK subset_union_left (fun p hp => hY p (Or.inl hp))
  have hG : Integrable G volume :=
    launchSlice_integrable hf₀ hK subset_union_right (fun p hp => hY p (Or.inr hp))
  have hOff (p : QuotientPoint) (hp : p ∉ K) : f p = 0 ∧ f₀ p = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hp (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h => hp (Or.inr h)⟩
  have hPair (s : ℝ) : ⟪P.path w m s,U s⟫_ℝ = ∫ x, F (s,x) - G (s,x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hPath w m hm s, hU s] with x hW hRep
    rw [hW, hRep, RCLike.inner_apply']
    by_cases hx : (s,x) ∈ K
    · obtain ⟨_, _, hx₀, _, hOne⟩ := hs (s,x) hx
      simp only [stationWaveLoad, ite_eq_left hx₀, hOne, one_mul, F, G, Y]
      simp [mul_sub, mul_comm]
    · obtain ⟨hfz, hf₀z⟩ := hOff (s,x) hx
      simp [F, G, hfz, hf₀z]
  have hDiff : (∫ p, F p - G p) = ∫ s in (0:ℝ)..l, ∫ x, F (s,x) - G (s,x) := by
    apply launchSlice_fubini hl.le (hF.sub hG)
    intro s hs x
    obtain ⟨hfz, hf₀z⟩ := hOff (s,x) (fun h => hs (hR h).1)
    simp [F, G, hfz, hf₀z]
  have hGRect : (∫ p, G p) = ∫ s in (0:ℝ)..l, ∫ x in (0:ℝ)..b, Y (s,x) * f₀ (s,x) := by
    rw [launchSlice_fubini hl.le hG (fun s hs x => by
      simp [G, (hOff (s,x) (fun h => hs (hR h).1)).2])]
    apply intervalIntegral.integral_congr
    intro s _
    change (∫ x, G (s,x)) = ∫ x in (0:ℝ)..b, Y (s,x) * f₀ (s,x)
    rw [intervalIntegral.integral_of_le hb.le]
    calc
      _ = ∫ x in Ioc (0:ℝ) b, G (s,x) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp [G, (hOff (s,x) (fun h => hx (hR h).2)).2]
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun x _ => mul_comm _ _
  simp_rw [hPair]
  rw [← hDiff, integral_sub hF hG, hGRect]

end QG.Scalar.Measurements.Stations

import QG.Scalar.Measurements.Area.Menus

/-! The one-letter specialization and the right derivative at an absent letter. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Canonical.Null Canonical.AreaSource QG.Scalar.Laboratory.RelativeVariational

section Lower

variable {H : Hilbert}

/-- Lower semicontinuity in a normal reference state, for convergence on
bounded tests. No finiteness of the relative entropy is needed. -/
theorem intervalCost_le_liminf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] (M : Algebra H) (σ ω : State H)
    (ρ : ι → State H) (h : ∀ A, Tendsto (fun i => (ρ i).read A) l (𝓝 (ω.read A))) :
    intervalCost M σ ω ≤ liminf (fun i => intervalCost M σ (ρ i)) l := by
  let f (i : ι) := relativeEnvelope M σ (ρ i)
  have hpt (x : ℝ) : relativeEnvelope M σ ω x ≤ liminf (fun i => f i x) l := by
    apply iSup_le
    intro Z
    have ht : Tendsto (fun i => ENNReal.ofReal (operatorTest σ (ρ i) Z.val x)) l
        (𝓝 (ENNReal.ofReal (operatorTest σ ω Z.val x))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      unfold operatorTest
      have hr := (Complex.continuous_re.tendsto _).comp
        ((tendsto_const_nhds (x := σ.read Z.val)).sub (h Z.val))
      have hq := (Complex.continuous_re.tendsto _).comp (h (Z.val.adjoint * Z.val))
      exact tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul hr).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul hq))
    exact ht.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun i =>
      le_iSup (fun A : M => ENNReal.ofReal (operatorTest σ (ρ i) A.val x)) Z))
  exact (lintegral_mono hpt).trans (lintegral_liminf_le fun i => relativeEnvelope_measurable M σ (ρ i))

private theorem positive_priors : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Ioc 0 1 :=
  Ioc_mem_nhdsGT zero_lt_one

theorem derivative_of_divided_bounds (M : Algebra H) (σ ω : State H)
    (ρ : ℝ → State H) (s : ℝ → ℝ) (hs : s 0 = 0)
    (hFin : intervalCost M σ ω ≠ ⊤)
    (hρ : ∀ p ∈ Ioc (0 : ℝ) 1, ∀ A, (ρ p).read A =
      ((1-p : ℝ) : ℂ) * ω.read A + (p : ℂ) * σ.read A)
    (hbound : ∀ p ∈ Ioc (0 : ℝ) 1, intervalCost M σ (ρ p) ≠ ⊤ ∧
      (intervalCost M σ (ρ p)).toReal ≤ s p / p ∧ s p / p ≤ (intervalCost M σ ω).toReal) :
    HasDerivWithinAt s (intervalCost M σ ω).toReal (Ici 0) 0 := by
  have hread (A : Op H) : Tendsto (fun p => (ρ p).read A) (𝓝[>] (0 : ℝ)) (𝓝 (ω.read A)) := by
    let f (p : ℝ) : ℂ := ((1-p : ℝ) : ℂ) * ω.read A + (p : ℂ) * σ.read A
    have hc : Continuous f := by unfold f; fun_prop
    have h0 : f 0 = ω.read A := by simp [f]
    rw [← h0]
    exact (hc.continuousWithinAt.tendsto).congr' (positive_priors.mono fun p hp => (hρ p hp A).symm)
  let q (p : ℝ) := ENNReal.ofReal (s p / p)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (intervalCost M σ ω)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · refine (intervalCost_le_liminf M σ ω ρ hread).trans (liminf_le_liminf ?_)
      filter_upwards [positive_priors] with p hp
      obtain ⟨hF, hL, _⟩ := hbound p hp
      exact (ENNReal.ofReal_toReal hF).ge.trans (ENNReal.ofReal_le_ofReal hL)
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [positive_priors] with p hp
      exact (ENNReal.ofReal_le_ofReal (hbound p hp).2.2).trans_eq (ENNReal.ofReal_toReal hFin)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply ((ENNReal.continuousAt_toReal hFin).tendsto.comp hq).congr'
  filter_upwards [positive_priors] with p hp
  have hn := ENNReal.toReal_nonneg.trans (hbound p hp).2.1
  simp only [Function.comp_apply, q, ENNReal.toReal_ofReal hn, slope_def_field, hs, sub_zero]

end Lower

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} {I : Band} {w : Field x} {B : FlatInverse e H I}
    {S : Set Species} {Y : Profile} {L : ℝ}

private theorem oneLetter_bounds {p s k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {entry : Option (Fin 1) → State x.H} {ρ : State x.H}
    {F : Corners x.H (intervalAlgebra w B S L)}
    (h : MenuFrames F entry ρ (fun _ => p) s k) :
    let M := intervalAlgebra w B S L
    let D := intervalCost M (entry (some 0)) (entry none)
    k = p * D.toReal ∧ s = k - (intervalCost M ρ (entry none)).toReal ∧
    (0 < p → intervalCost M (entry (some 0)) ρ ≠ ⊤ ∧
      (intervalCost M (entry (some 0)) ρ).toReal ≤ s / p ∧ s / p ≤ D.toReal) := by
  intro M D
  have hsub := (menuFrames_values h).2
  obtain ⟨d, hd0, hd, _, hk, r, hr, a, ha, hs⟩ := h
  have hk' : k = p * D.toReal := by
    have he : d (some 0) = D := (frameSubtraction_cost (hd (some 0))).1
    simpa only [Fintype.sum_option, Fin.sum_univ_one, menuWeight, hd0, ENNReal.toReal_zero,
      mul_zero, zero_add, he] using hk
  refine ⟨hk', hsub, fun hpos => ?_⟩
  obtain ⟨hF, z, hz, hLim⟩ := ha (some 0) hpos
  have hEq : a (some 0) = intervalCost M (entry (some 0)) ρ :=
    tendsto_nhds_unique hLim (frameRelative_tendsto F _ _ z r hz hr)
  rw [← hEq]
  refine ⟨hF.ne, (le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · rw [hs, Fintype.sum_option, Fin.sum_univ_one]
    rw [ite_eq_left (show 0 < menuWeight (fun _ : Fin 1 => p) (some 0) from hpos),
      mul_comm]
    simp only [menuWeight, Fin.sum_univ_one]
    apply le_add_of_nonneg_left
    split
    · exact mul_nonneg (sub_nonneg.mpr hp.2) ENNReal.toReal_nonneg
    · exact le_rfl
  · rw [hsub, hk', mul_comm D.toReal]
    exact sub_le_self _ ENNReal.toReal_nonneg

/-- A single physical displacement and the same price work simultaneously
at both endpoints and throughout the prior interval. The divided bounds
use the cost before any choice of an exhaustion. -/
theorem hiddenLetter_of_fixedMenus (fixed : FixedMenus w B) (hY : smoothList Y I.range)
    (hS : chosen S Y) (hL : 0 < L) :
    let M := intervalAlgebra w B S L
    ∃ (σ ω : State x.H) (ρ : ℝ → State x.H) (s : ℝ → ℝ),
      displaced w B L Y σ ∧ (∀ A, ω.read A = ev x.o A) ∧
      intervalCost M σ ω ≠ ⊤ ∧
      hiddenLetter w B S Y L s (intervalCost M σ ω).toReal ∧
      s 0 = 0 ∧ HasDerivWithinAt s (intervalCost M σ ω).toReal (Ici 0) 0 ∧
      ∀ p ∈ Ioc (0 : ℝ) 1,
        (∀ A, (ρ p).read A = ((1-p : ℝ) : ℂ) * ω.read A + (p : ℂ) * σ.read A) ∧
        intervalCost M σ (ρ p) ≠ ⊤ ∧
        (intervalCost M σ (ρ p)).toReal ≤ s p / p ∧ s p / p ≤ (intervalCost M σ ω).toReal := by
  intro M
  have menu (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :=
    fixed 1 (fun _ => Y) S (fun _ => ⟨hS, hY⟩) L hL (fun _ => p) (fun _ => hp.1)
      (by simpa only [Fin.sum_univ_one] using hp.2)
  obtain ⟨E, _, _, _, hω, hσ, _, hExists, hEvery⟩ := menu 0 ⟨le_rfl, zero_le_one⟩
  let σ := E (some 0)
  let ω := E none
  let D := intervalCost M σ ω
  have hσRead : areaRead w B S L σ 0 D.toReal := by
    refine ⟨ω, hω, hExists, fun F hF => ?_⟩
    obtain ⟨d, _, hd, _⟩ := hEvery F hF
    have he : d (some 0) = D := (frameSubtraction_cost (hd (some 0))).1
    exact ⟨D, he ▸ hd (some 0)⟩
  obtain ⟨F, hF⟩ := hExists
  have hFin : D ≠ ⊤ := by
    obtain ⟨d, _, hd, _⟩ := hEvery F hF
    have h := frameSubtraction_cost (hd (some 0))
    exact fun htop => h.2.1 (h.1.trans htop)
  have exists_p (p : ℝ) : ∃ (ρ : State x.H) (s : ℝ), p ∈ Icc (0 : ℝ) 1 →
      (∀ A, ρ.read A = ((1-p : ℝ) : ℂ) * ω.read A + (p : ℂ) * σ.read A) ∧
      areaRead w B S L ρ s (p * D.toReal) ∧ s = p * D.toReal - (intervalCost M ρ ω).toReal ∧
      (0 < p → intervalCost M σ ρ ≠ ⊤ ∧
        (intervalCost M σ ρ).toReal ≤ s / p ∧ s / p ≤ D.toReal) := by
    by_cases hp : p ∈ Icc (0 : ℝ) 1
    · obtain ⟨entry, ρ, s, k, hb, he, hρ, hEx, hFr⟩ := menu p hp
      have hb' : SameState (entry none) ω := fun A => (hb A).trans (hω A).symm
      have he' : SameState (entry (some 0)) σ := fun A => (he 0 A).trans (hσ 0 A).symm
      obtain ⟨hk, hs, hLtr⟩ := oneLetter_bounds hp (hFr F hF)
      rw [intervalCost_congr M he' hb'] at hk hLtr
      rw [intervalCost_congr M (ρ := ρ) (ρ' := ρ) (fun _ => rfl) hb', hk] at hs
      rw [intervalCost_congr M he' (σ := ρ) (σ' := ρ) (fun _ => rfl)] at hLtr
      refine ⟨ρ, s, fun _ => ⟨?_, ?_, hs, hLtr⟩⟩
      · intro A
        rw [hρ A, Fintype.sum_option]
        simp only [menuWeight, Fin.sum_univ_one, hb' A, he' A]
      · rw [← hk]
        exact ⟨entry none, hb, hEx, fun G hG => by
          obtain ⟨_, _, _, hSub, _⟩ := hFr G hG
          exact hSub⟩
    · exact ⟨ω, 0, fun h => (hp h).elim⟩
  choose ρ s h using exists_p
  have hs0 : s 0 = 0 := by
    obtain ⟨h0, _, hs, _⟩ := h 0 ⟨le_rfl, zero_le_one⟩
    have hEq : SameState (ρ 0) ω := fun A => by simpa using h0 A
    obtain ⟨d, hd0, hd, _⟩ := hEvery F hF
    have hzero : intervalCost M ω ω = 0 := (frameSubtraction_cost (hd none)).1.symm.trans hd0
    rw [hs, intervalCost_congr M hEq (σ := ω) (σ' := ω) (fun _ => rfl), hzero]
    simp
  have hr (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) := h p ⟨hp.1.le, hp.2⟩
  refine ⟨σ, ω, ρ, s, hσ 0, hω, hFin, ⟨σ, hσ 0, hσRead, ?_⟩, hs0, ?_, ?_⟩
  · intro p hp
    refine ⟨ρ p, fun A => ?_, (h p hp).2.1⟩
    exact ((h p hp).1 A).trans (by rw [hω])
  · exact derivative_of_divided_bounds M σ ω ρ s hs0 hFin
      (fun p hp => (hr p hp).1) (fun p hp => (hr p hp).2.2.2 hp.1)
  · exact fun p hp => ⟨(hr p hp).1, (hr p hp).2.2.2 hp.1⟩

end QG.Scalar.Measurements.Area

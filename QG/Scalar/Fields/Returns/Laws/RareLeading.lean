import QG.Scalar.Fields.Returns.Laws.RareSingle
import QG.Scalar.Fields.Returns.Laws.RareSector
import QG.Scalar.Fields.Returns.Laws.SectorCharge
import QG.Scalar.Fields.Returns.Laws.ChargeForm
import QG.Scalar.Fields.Returns.Laws.RareRate

/-! Off-vacuum charge laws of the two leading return columns. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal Topology NNReal
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {h : ℝ} {c : Constants} (S : Sectors H)

theorem test_remove_vacuum (F : Fock H h) (v : H.E) (z : ℂ)
    {a : Four → ℂ} (ha : a 0 = 0) :
    (Integrable a (F.charge.law v) ↔ Integrable a (F.charge.law (v - z • F.o))) ∧
    (∫ p, a p ∂F.charge.law v) = ∫ p, a p ∂F.charge.law (v - z • F.o) := by
  let D : Set Four := {0}ᶜ
  have hm : MeasurableSet D := (measurableSet_singleton _).compl
  have he : D.indicator a = a := by
    funext p
    by_cases hp : p = 0 <;> simp [D,hp,ha]
  have hv : F.charge.P D F.o = 0 := by
    apply (lawZero _ hm _).mp
    exact ae_iff.mp (vacuum_charge_ae F)
  have eq : (F.charge.law (v - z • F.o)).restrict D = (F.charge.law v).restrict D := by
    rw [← projLaw _ hm, ← projLaw _ hm, map_sub, map_smul, hv, smul_zero, sub_zero]
  have restr (u : H.E) : Integrable a (F.charge.law u) ↔ Integrable a ((F.charge.law u).restrict D) :=
    by simpa only [he, IntegrableOn] using (integrable_indicator_iff (μ := F.charge.law u) (f := a) hm)
  have integ (u : H.E) : (∫ p, a p ∂F.charge.law u) = ∫ p in D, a p ∂F.charge.law u :=
    by simpa only [he] using integral_indicator (μ := F.charge.law u) (f := a) hm
  rw [restr v, restr (v - z • F.o), integ v, integ (v - z • F.o), eq]
  exact ⟨Iff.rfl, rfl⟩

private theorem event_missing (h : ℝ) (D : Set Four) (hD : MeasurableSet D)
    {n : ℕ} {v : H.E} (hv : S.wave n v =ᵐ[volume] 0) :
    S.wave n ((S.fock h).charge.P D v) =ᵐ[volume] 0 := by
  filter_upwards [(ShellObservable.charge h).spectral_event S D hD n v, hv] with k he hz
  simpa only [hz, Pi.zero_apply, ite_self] using! he

theorem occupation_charge_sum {m n : ℕ} (hmn : m ≠ n)
    {v u : H.E} (hv : ∀ i, i ≠ m → S.wave i v =ᵐ[volume] 0)
    (hu : ∀ i, i ≠ n → S.wave i u =ᵐ[volume] 0) (α β : ℂ) :
    let A := (S.fock h).charge
    A.law (α • v + β • u) =
      (‖α‖₊ ^ 2) • A.law v + (‖β‖₊ ^ 2) • A.law u := by
  let A := (S.fock h).charge
  let := A.finite v
  let := A.finite u
  let := A.finite (α • v + β • u)
  apply finiteMeasureExt
  intro D hD
  have ho : ⟪A.P D v, A.P D u⟫_ℂ = 0 := by
    rw [sector_only_pairing S (n := n) (fun i hi => event_missing S h D hD (hu i hi)),
      sectorInner_congr (event_missing S h D hD (hv n hmn.symm)) EventuallyEq.rfl]
    simp [sectorInner]
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    NNReal.coe_pow, NNReal.coe_pow, coe_nnnorm, coe_nnnorm, A.mass _ _ hD,
    A.mass _ _ hD, A.mass _ _ hD, map_add, map_smul, map_smul,
    pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero]),
    norm_smul, norm_smul]
  ring

private theorem charge_unimodular (F : Fock H h) (v : H.E) {z : ℂ} (hz : ‖z‖ = 1) :
    F.charge.law (z • v) = F.charge.law v := by
  let := F.charge.finite v
  let := F.charge.finite (z • v)
  apply finiteMeasureExt
  intro D hD
  rw [F.charge.mass _ _ hD, F.charge.mass _ _ hD, map_smul, norm_smul, hz, one_mul]

private theorem leadingGraphs (d : History) (hd : closing c d) {r : Amp}
    (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    {v u : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    (hu : S.wave 2 u =ᵐ[volume] rarePairSector c d)
    (hu₀ : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1) :
    ∃ v' u', Graph ((S.fock c.hbar).energy.power (j/2)) v v' ∧
      Graph ((S.fock c.hbar).energy.power (j/2)) u u' := by
  let A := (S.fock c.hbar).charge
  let f : Four → ℂ := powerSymbol j ∘ Prod.fst
  let g : Four → ℂ := powerSymbol (j/2) ∘ Prod.fst
  have hf : BorelWeight j f := ⟨(powerMeas j).comp measurable_fst, fun p hp => by
    have h : 0 ≤ p.1 := (norm_nonneg p.2).trans hp
    change ‖(((1 + p.1) ^ j : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]⟩
  have hmake (w : H.E) (hi : Integrable f (A.law w)) :
      ∃ w', Graph ((S.fock c.hbar).energy.power (j/2)) w w' := by
    have hg : Measurable g := (powerMeas _).comp measurable_fst
    let := A.finite w
    have hc : ∀ᵐ p ∂A.law w, p ∈ cone := by
      rw [ae_iff]
      exact (lawZero _ measurableCone.compl w).mpr (by
        change (S.fock c.hbar).charge.P coneᶜ w = 0
        rw [charge_future _ c.quantum.le, zero_apply])
    have hnorm : (fun p => ‖f p‖) =ᵐ[A.law w] fun p => ‖g p‖ ^ 2 := by
      filter_upwards [hc] with p hp
      have h : 0 ≤ p.1 := (norm_nonneg p.2).trans hp
      have hpos : 0 < 1 + p.1 := by positivity
      change ‖(((1 + p.1) ^ j : ℝ) : ℂ)‖ = ‖(((1+p.1) ^ (j/2) : ℝ) : ℂ)‖ ^ 2
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), pow_two, ← Real.rpow_add hpos]
      congr 1
      ring
    have hw : MemLp g 2 (A.law w) := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      (hi.norm.congr hnorm)
    obtain ⟨w',hw'⟩ := graphExists.mp ((multMem A hg w).mpr hw)
    exact ⟨w', (charge_power _ _ _ _).mpr hw'⟩
  obtain ⟨v',hv'⟩ := hmake v ((single_sector_charge_integrable_iff S hv hv₀ hf.1).mpr
    (rareSingleSector_charge_integral c hr he hj hf).1)
  obtain ⟨u',hu'⟩ := hmake u ((single_sector_charge_integrable_iff S hu hu₀ hf.1).mpr
    (rarePairSector_charge_integral c d hd hj hf).1)
  exact ⟨v',u',hv',hu'⟩

theorem rare_leading_integral (d : History) (hd : closing c d) {r : Amp}
    (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    {v u : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    (hu : S.wave 2 u =ᵐ[volume] rarePairSector c d)
    (hu₀ : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    (s b : ℝ) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1) {a : Four → ℂ} (ha : BorelWeight j a) :
    let F := S.fock c.hbar
    let vq := (s : ℂ) • v + (b : ℂ) • u
    Integrable a (F.charge.law vq) ∧
      (∫ p, a p ∂F.charge.law vq) =
        (s ^ 2 : ℝ) * (∫ k, a (quantum c k) * sq r k) +
        (b ^ 2 : ℝ) * (∫ z : Space3 × Space3, a (quantum c z.1 + quantum c z.2) * pairSq c d z) := by
  let F := S.fock c.hbar
  obtain ⟨hi₁,he₁⟩ := rareSingleSector_charge_integral c hr he hj ha
  obtain ⟨hi₂,he₂⟩ := rarePairSector_charge_integral c d hd hj ha
  have h₁ : Integrable a (F.charge.law v) := (single_sector_charge_integrable_iff S hv hv₀ ha.1).mpr hi₁
  have h₂ : Integrable a (F.charge.law u) := (single_sector_charge_integrable_iff S hu hu₀ ha.1).mpr hi₂
  have hl₁ := (single_sector_charge_integral S hv hv₀ ha.1).trans he₁
  have hl₂ := (single_sector_charge_integral S hu hu₀ ha.1).trans he₂
  dsimp only
  rw [occupation_charge_sum S (h := c.hbar) (by decide : (1:ℕ) ≠ 2) hv₀ hu₀]
  refine ⟨h₁.smul_measure_nnreal.add_measure h₂.smul_measure_nnreal, ?_⟩
  rw [integral_add_measure h₁.smul_measure_nnreal h₂.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, hl₁, hl₂]
  simp only [NNReal.smul_def, NNReal.coe_pow, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.real_smul]

variable {x : Realized c}

/-- Once the off-vacuum expansion is controlled in the half-order graph,
the exact scalar and mixed pair coefficients give the uniform Rare law. -/
theorem rare_of_graph_expansion (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) (hd : closing c d) {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    {v u : x.H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    (hu : S.wave 2 u =ᵐ[volume] rarePairSector c d)
    (hu₀ : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    (herror : ∀ j ∈ Set.Ico (0 : ℝ) 1, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ z q : ℂ, ‖q‖ = 1 ∧ ∃ y,
        let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
        let U := (countScale L b n : ℂ) • v + (b n : ℂ) • u
        Graph (x.F.energy.power (j/2)) (q • V - z • x.F.o - U) y ∧
          ‖y‖ ≤ δ * (|b n| + |countScale L b n|)) :
    Rare w d r L b := by
  intro j hj ε hε
  obtain ⟨v',u',hv',hu'⟩ := leadingGraphs S d hd hr he hv hv₀ hu hu₀ hj
  let K := max ‖v'‖ ‖u'‖
  have hK : 0 ≤ K := (norm_nonneg v').trans (le_max_left _ _)
  let δ := min 1 (ε / (4 * (1 + 2 * K)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hbne : ∀ᶠ n in atTop, b n ≠ 0 :=
    hsmall.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))
  filter_upwards [hsmall.1.eventually_gt_atTop 0, herror j hj δ hδ, hbne] with n hLn her hbn
  obtain ⟨z,q,hq,y,hy,hyb⟩ := her
  intro a ha ha₀
  let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
  let s := countScale L b n
  let U := (s : ℂ) • v + (b n : ℂ) • u
  let Z := (s : ℂ) • v' + (b n : ℂ) • u'
  have hg : Graph (x.F.energy.power (j/2)) U Z := by
    rw [hF]
    exact graphMem.mpr (((S.fock c.hbar).energy.power (j/2)).graph.add_mem
      (((S.fock c.hbar).energy.power (j/2)).graph.smul_mem (s : ℂ) (graphMem.mp hv'))
      (((S.fock c.hbar).energy.power (j/2)).graph.smul_mem (b n : ℂ) (graphMem.mp hu')))
  have hZ : ‖Z‖ ≤ K * (|b n| + |s|) := by
    calc
      _ ≤ |s| * ‖v'‖ + |b n| * ‖u'‖ := by
        simpa [Z, norm_smul, Complex.norm_real, Real.norm_eq_abs] using
          norm_add_le ((s : ℂ) • v') ((b n : ℂ) • u')
      _ ≤ |s| * K + |b n| * K := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = _ := by ring
  obtain ⟨hi, _, hbnd⟩ := charge_difference_half x.F c.quantum hg hy ha
  obtain ⟨_,hlead⟩ := rare_leading_integral S d hd hr he hv hv₀ hu hu₀ s (b n) hj ha
  have hrem := test_remove_vacuum x.F (q • V) z ha₀
  have hlaw := charge_unimodular x.F V hq
  have hscaled := scaled_exit_law w d S hF hLn (b n)
  rw [hlaw, ← hscaled] at hrem
  change _ ∧ _ ∧ Integrable a (scaledLaw w d (L n) (b n)) ∧ _
  refine ⟨rareSingle_weighted_integrable c hr he hj ha, rarePair_weighted_integrable c d hd hj ha,
    hrem.1.mpr hi, ?_⟩
  rw [← hF] at hlead
  change (∫ p, a p ∂x.F.charge.law U) =
    (s ^ 2 : ℝ) * (∫ k, a (quantum c k) * sq r k) +
    (b n ^ 2 : ℝ) * (∫ z : Space3 × Space3, a (quantum c z.1 + quantum c z.2) * pairSq c d z) at hlead
  push_cast at hlead
  rw [hrem.2, sub_sub, ← hlead]
  refine hbnd.trans_lt ?_
  have hsq : (|b n| + |s|) ^ 2 ≤ 2 * (b n ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg (|b n| - |s|), sq_abs (b n), sq_abs s]
  have hbs : 0 < b n ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hbn) (sq_nonneg _)
  calc
    _ ≤ ((δ + 2 * K) * (|b n| + |s|)) * (δ * (|b n| + |s|)) := by
      apply mul_le_mul _ hyb (norm_nonneg _) (by positivity)
      rw [add_mul]
      exact add_le_add hyb (by linarith [hZ])
    _ = (δ + 2 * K) * δ * (|b n| + |s|) ^ 2 := by ring
    _ ≤ (1 + 2 * K) * (ε / (4 * (1 + 2 * K))) * (2 * (b n ^ 2 + s ^ 2)) := by
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ < ε * (b n ^ 2 + s ^ 2) := by
      have hne : 1 + 2 * K ≠ 0 := by positivity
      field_simp
      nlinarith [mul_pos hε hbs]

/-- The radiation remainder estimate with a subpower envelope suffices for
the half-order expansion, including separate vanishing errors in the two columns. -/
theorem rare_of_rated_expansion (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) (hd : closing c d) {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {v u : x.H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    (hu : S.wave 2 u =ᵐ[volume] rarePairSector c d)
    (hu₀ : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    (herror : ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ (C : ℝ) (E A B : ℕ → ℝ),
      subpower atTop L E 0 ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ z q : ℂ, ‖q‖ = 1 ∧ ∃ y,
        let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
        let s := countScale L b n
        let U := (s : ℂ) • v + (b n : ℂ) • u
        Graph (x.F.energy.power (j/2)) (q • V - z • x.F.o - U) y ∧
          ‖y‖ ≤ C * s ^ 2 + E n * (|b n| / L n + b n ^ 2 + |b n| * s) + A n * |b n| + B n * |s|) :
    Rare w d r L b := by
  apply rare_of_graph_expansion w S hF d hd hr he L b hsmall hv hv₀ hu hu₀
  intro j hj δ hδ
  obtain ⟨C,E,A,B,hE,hA,hB,h⟩ := herror j hj
  filter_upwards [h, rare_error_rate_with_errors hsmall hs hE hA hB C δ hδ] with n hn hrate
  obtain ⟨z,q,hq,y,hy,hnorm⟩ := hn
  exact ⟨z,q,hq,y,hy,hnorm.trans hrate⟩

end QG.Scalar.Fields

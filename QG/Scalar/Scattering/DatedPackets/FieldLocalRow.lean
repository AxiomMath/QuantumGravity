import QG.Scalar.Scattering.DatedPackets.FieldLocalDecay
import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

/-! Escape from a translated local mode on each fixed physical count. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Removal Fields

open private countOneMode countOneMode_preserving countSingleVector countSingleVector_norm_sq
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countContract_flip from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
open private fieldLocal_cis_add from QG.Scalar.Scattering.DatedPackets.FieldLocalDecay
open private fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {c : Constants} {x : Realized c}

private theorem fieldLocalRow_raw (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) (v : x.H.E) (t : ℝ) :
    ∀ᵐ p : Modes n ∂dm n, ∀ᵐ a : Modes 1 ∂dm 1,
      raw (S.wave (1+n) (fieldFlight x t v)) a p =
        cis (-t * ‖a.1 0 + ∑ j, p.1 j‖) * raw (S.wave (1+n) v) a p := by
  have h := fieldFlight_wave x (1+n) v t
  rw [hF] at h
  change ∀ᵐ k ∂volume, S.wave (1+n) (fieldFlight x t v) k =
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave (1+n) v k at h
  have he := (join_preserving 1 n).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins (1+n)))).ae h)
  have hRaw : ∀ᵐ z : Modes 1 × Modes n ∂(dm 1).prod (dm n),
      raw (S.wave (1+n) (fieldFlight x t v)) z.1 z.2 =
        cis (-t * ‖z.1.1 0 + ∑ j, z.2.1 j‖) * raw (S.wave (1+n) v) z.1 z.2 := by
    filter_upwards [he] with z hz
    change S.wave (1+n) (fieldFlight x t v) (join z.1 z.2).1 =
      forward c.hbar t ‖(freeTotal c.hbar (join z.1 z.2).1).2‖ •
        S.wave (1+n) v (join z.1 z.2).1 at hz
    have hMomentum : (freeTotal c.hbar (join z.1 z.2).1).2 =
        c.hbar • (z.1.1 0 + ∑ j, z.2.1 j) := by
      rw [freeTotal_space, ← Finset.smul_sum]
      congr 1
      simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
    have hPhase : forward c.hbar t ‖(freeTotal c.hbar (join z.1 z.2).1).2‖ =
        cis (-t * ‖z.1.1 0 + ∑ j, z.2.1 j‖) := by
      rw [hMomentum, norm_smul, Real.norm_of_nonneg c.quantum.le]
      have hCancel (r : ℝ) : t * (c.hbar * r) / c.hbar = t * r := by
        field_simp [c.quantum.ne']
      simp only [forward, cis, hCancel, neg_mul, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg]
    simp only [raw, hz, Pi.smul_apply, smul_eq_mul, hPhase]
    ring
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hRaw)

private theorem fieldLocalRow_fourier (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) {f : Amp} (hf : Amplitude f) (v : x.H.E) (t : ℝ) (b : Space3) :
    ∀ᵐ p : Modes n ∂dm n,
      S.wave n (relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
        (fieldFlight x t v)) p.1 p.2 =
        ∑ i : Spins 1, ∫ k, cis (-t * ‖k + ∑ j, p.1 j‖ + ⟪k,-b⟫_ℝ) *
          (conj (f k (i 0)) * raw (S.wave (1+n) v) ((fun _ => k),i) p) := by
  have hTrans := (Measure.quasiMeasurePreserving_fst
    (ν := (Measure.count : Measure (Spins n)))).ae
    (relativeEntry_countAnnihilation_translated S n hf (fieldFlight x t v) b)
  filter_upwards [hTrans, fieldLocalRow_raw S hF n v t] with p hp hRaw
  rw [hp p.2]
  have h := countOneMode_preserving.quasiMeasurePreserving.ae hRaw
  have hSpin := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [Measure.ae_count_iff.mp hSpin i] with k hk
  change raw (S.wave (1+n) (fieldFlight x t v)) ((fun _ => k),i) p =
    cis (-t * ‖k + ∑ j, p.1 j‖) * raw (S.wave (1+n) v) ((fun _ => k),i) p at hk
  change cis (-⟪k,b⟫_ℝ) * (conj (f k (i 0)) * _) = _
  rw [hk, inner_neg_right, fieldLocal_cis_add]
  ring

private theorem fieldLocalRow_norm_sq {H : Hilbert} (S : Sectors H)
    (n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) (u : H.E) :
    ‖relativeEntry_countAnnihilation S n hK u‖ ^ 2 =
      ∫ p : Modes n, ‖S.wave n (relativeEntry_countAnnihilation S n hK u) p.1 p.2‖ ^ 2 ∂dm n := by
  let w := relativeEntry_countAnnihilation S n hK u
  have hw := relativeEntry_countAnnihilation_wave S n hK u
  calc
    ‖w‖ ^ 2 = (sectorInner (S.wave n w) (S.wave n w)).re := by
      rw [sectorInner_congr hw hw]
      exact countSingleVector_norm_sq S
        (relativeEntry_countContract_valid (S.valid (1+n) u) hK)
    _ = _ := (sector_integral_sq (S.valid n w)).symm

private theorem fieldLocalRow_tendsto (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) {f : Amp} (hf : Amplitude f) (v : x.H.E) (b : ℝ → Space3) :
    Tendsto (fun t => ‖relativeEntry_countAnnihilation S n
      (relativeEntry_countProbe_memLp hf (b t)) (fieldFlight x t v)‖) (cocompact ℝ) (𝓝 0) := by
  let W (t : ℝ) := relativeEntry_countAnnihilation S n
    (relativeEntry_countProbe_memLp hf (b t)) (fieldFlight x t v)
  let U := S.wave (1+n) v
  let K := relativeEntry_countProbe f 0
  let C := ∫ a, ‖K a‖ ^ 2 ∂dm 1
  let R (p : Modes n) := ∫ a, ‖raw U a p‖ ^ 2 ∂dm 1
  let F (t : ℝ) (p : Modes n) := S.wave n (W t) p.1 p.2
  have hRaw : MemLp (fun z : Modes n × Modes 1 => raw U z.2 z.1) 2 ((dm n).prod (dm 1)) :=
    countContract_flip (S.valid (1+n) v)
  have hR := hRaw.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hDom : Integrable (fun p => C * R p) (dm n) := hR.integral_prod_left.const_mul C
  have hRows : ∀ᵐ p ∂dm n, MemLp (fun a => raw U a p) 2 (dm 1) := by
    filter_upwards [hRaw.aestronglyMeasurable.prodMk_left, hR.prod_right_ae] with p hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have hBound (t : ℝ) : ∀ᵐ p ∂dm n, ‖F t p‖ ^ 2 ≤ C * R p := by
    have hw := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins n)))).ae
      (relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf (b t))
        (fieldFlight x t v))
    filter_upwards [hRows, hw, fieldLocalRow_raw S hF n v t] with p hp hOut hFlight
    let A (a : Modes 1) := relativeEntry_countProbe f (b t) a *
      raw (S.wave (1+n) (fieldFlight x t v)) a p
    have hFibre : F t p = ∫ a, A a ∂dm 1 := congrFun hOut p.2
    have hNorm : (∫ a, ‖A a‖ ∂dm 1) = ∫ a, ‖K a‖ * ‖raw U a p‖ ∂dm 1 := by
      apply integral_congr_ae
      filter_upwards [hFlight] with a ha
      simp only [A, ha, K, U, relativeEntry_countProbe, norm_mul, fibrePhase_norm, one_mul]
    have hc := regularIntegralMul_le_sqrt (relativeEntry_countProbe_memLp hf 0).norm
      hp.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hb := (norm_integral_le_integral_norm A).trans (hNorm ▸ hc)
    rw [hFibre]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
  have hInt (t : ℝ) : (∫ p, ‖F t p‖ ^ 2 ∂dm n) = ‖W t‖ ^ 2 :=
    (fieldLocalRow_norm_sq S n _ _).symm
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  apply tendsto_of_seq_tendsto
  intro s hs
  have hLim : Tendsto (fun l => ∫ p, ‖F (s l) p‖ ^ 2 ∂dm n) atTop (𝓝 0) := by
    rw [← integral_zero (Modes n) ℝ (μ := dm n)]
    refine tendsto_integral_of_dominated_convergence (F := fun l p => ‖F (s l) p‖ ^ 2)
      (fun p => C * R p)
      (fun l => (sector_memLp (S.valid n (W (s l)))).aestronglyMeasurable.norm.pow 2)
      hDom (fun l => (hBound (s l)).mono fun _ hp => by
        rwa [Real.norm_of_nonneg (sq_nonneg _)]) ?_
    have hRows3 : ∀ᵐ p ∂dm n, ∀ i : Spins 1,
        MemLp (fun k : Space3 => raw U ((fun _ => k),i) p) 2 volume := by
      filter_upwards [hRows] with p hp i
      have h := hp.comp_measurePreserving countOneMode_preserving
      have hm := Measure.ae_count_iff.mp h.aestronglyMeasurable.prodMk_right i
      have hi := Measure.ae_count_iff.mp (h.integrable_norm_pow (by decide)).prod_left_ae i
      exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
    filter_upwards [hRows3, ae_all_iff.mpr (fun l : ℕ => fieldLocalRow_fourier S hF n hf v
      (s l) (b (s l)))] with p hp he
    have hSum := tendsto_finsetSum (Finset.univ : Finset (Spins 1)) fun i _ =>
      (fieldLocalDecay ((hf.1 (i 0)).star.integrable_mul (hp i))
        (∑ j, p.1 j) (fun t => -b t)).comp hs
    have hfLim : Tendsto (fun l => F (s l) p) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, Function.comp_def] using hSum.congr (fun l => (he l).symm)
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hfLim.norm.pow 2
  simpa only [Function.comp_def, hInt, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, W] using
    hLim.sqrt

/-- On a fixed physical count, every translated probe annihilates the flying
state with vanishing norm at both time ends, uniformly in the translation. -/
theorem fieldLocalRow_decay (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (v : x.H.E) {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in cocompact ℝ, ∀ b : Space3,
      ‖relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
        (fieldFlight x t v)‖ < ε := by
  let L (t : ℝ) (b : Space3) := ‖relativeEntry_countAnnihilation S n
    (relativeEntry_countProbe_memLp hf b) (fieldFlight x t v)‖
  intro ε hε
  classical
  let b (t : ℝ) := if h : ∃ b : Space3, ¬ L t b < ε then Classical.choose h else 0
  have h := (fieldLocalRow_tendsto S hF n hf v b).eventually (gt_mem_nhds hε)
  filter_upwards [h] with t ht
  change L t (b t) < ε at ht
  by_contra! hBad
  have hb : ∃ b : Space3, ¬ L t b < ε := by
    obtain ⟨b₀, hb₀⟩ := hBad
    exact ⟨b₀, not_lt_of_ge hb₀⟩
  unfold b at ht
  rw [dite_eq_left hb] at ht
  exact Classical.choose_spec hb ht

end QG.Scalar.Scattering

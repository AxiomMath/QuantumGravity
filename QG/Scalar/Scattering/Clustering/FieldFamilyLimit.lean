import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Clustering.FieldSplitPair
import QG.Scalar.Scattering.Radial.OccupationPacketNorm

/-! The common limit of field-family pairings at the two late ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private split_phase_integrable split_conj_phase from QG.Scalar.Scattering.Clustering.FieldSplitSector
open private split_inner_sum from QG.Scalar.Scattering.Clustering.FieldSplitPair

private theorem fieldFamily_energy_smul (c : Constants) {n : ℕ} (p : SignedPhasePartition n)
    {r : ℝ} (hr : 0 < r) (k : Shell n) :
    signedPhaseEnergy c p (r • k) = r * signedPhaseEnergy c p k := by
  unfold signedPhaseEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_comm c.hbar r, ← Finset.smul_sum, norm_smul,
    Real.norm_of_nonneg hr.le]
  ring

private theorem fieldFamily_phase_limit {n : ℕ} {a : Shell n → ℝ} (ha : Measurable a)
    (hscale : ∀ r : ℝ, 0 < r → ∀ k, a (r • k) = r * a k)
    {f : Shell n → ℂ} (hf : Integrable f) :
    Tendsto (fun t : ℝ => ∫ k, cis (t * a k) * f k) (cocompact ℝ)
      (𝓝 (∫ k in {k | a k = 0}, f k)) := by
  cases n with
  | zero =>
    have hz (k : Shell 0) : a k = 0 := by
      have h : (2 : ℝ) • k = k := by
        funext i
        exact i.elim0
      have ht := hscale 2 (by norm_num) k
      rw [h] at ht
      linarith
    simp [hz, cis]
  | succ n =>
    let Z := {k : Shell (n+1) | a k = 0}
    -- Use a nonzero homogeneous phase where the oscillatory coefficient vanishes.
    let b (k : Shell (n+1)) := if a k = 0 then ‖k 0‖ else a k
    have hZ : MeasurableSet Z := measurableSet_eq_fun ha measurable_const
    have hb : Measurable b := Measurable.ite hZ (measurable_pi_apply (0 : Fin (n+1))).norm ha
    have hbscale (r : ℝ) (hr : 0 < r) (k : Shell (n+1)) : b (r • k) = r * b k := by
      have he : a (r • k) = 0 ↔ a k = 0 := by rw [hscale r hr, mul_eq_zero]; simp [hr.ne']
      by_cases hk : a k = 0
      · simp only [b, ite_eq_left hk, ite_eq_left (he.mpr hk), Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
      · simp only [b, ite_eq_right hk, ite_eq_right (he.not.mpr hk), hscale r hr]
    have hbescape : ∀ᵐ k ∂volume,
        Tendsto (fun t : ℝ => t * b k) (cocompact ℝ) (cocompact ℝ) := by
      filter_upwards [ae_shell_leg_ne_zero (n+1)] with k hk
      apply tendsto_cocompact_mul_right₀
      by_cases h : a k = 0
      · simpa only [b, ite_eq_left h, norm_ne_zero_iff] using hk 0
      · simpa only [b, ite_eq_right h] using h
    have htail : Integrable (Zᶜ.indicator f) := hf.indicator hZ.compl
    let : (cocompact ℝ).IsCountablyGenerated := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
      infer_instance
    have hlim := field_dilation (fun (t : ℝ) k => t * b k) (fun t => hb.const_mul t)
      (fun t r hr k => by rw [hbscale r hr]; ring) hbescape htail
    have hconst : Tendsto (fun _ : ℝ => ∫ k in Z, f k) (cocompact ℝ) (𝓝 (∫ k in Z, f k)) :=
      tendsto_const_nhds
    have hsum := hconst.add hlim
    rw [add_zero] at hsum
    refine hsum.congr fun t => ?_
    rw [← integral_indicator hZ,
      ← integral_add (hf.indicator hZ) (split_phase_integrable (hb.const_mul t) htail)]
    apply integral_congr_ae
    refine Eventually.of_forall fun k => ?_
    by_cases h : a k = 0 <;> simp [Z, b, h, cis]

private theorem fieldFamily_sector_limit (c : Constants) {n : ℕ}
    {f g : SignedPhasePartition n → Sector n}
    (hf : ∀ p i, MemLp (fun k => f p k i) 2 volume)
    (hg : ∀ p i, MemLp (fun k => g p k i) 2 volume) :
    ∃ z : ℂ, Tendsto (fun t => sectorInner (signedPhaseSector c t f) (signedPhaseSector c t g))
      (cocompact ℝ) (𝓝 z) := by
  let a (p q : SignedPhasePartition n) (k : Shell n) :=
    (signedPhaseEnergy c p k - signedPhaseEnergy c q k) / c.hbar
  let A (i : Spins n) (p q : SignedPhasePartition n) (k : Shell n) := conj (f p k i) * g q k i
  let F (i : Spins n) (p q : SignedPhasePartition n) (t : ℝ) (k : Shell n) :=
    cis (t * a p q k) * A i p q k
  have ha (p q : SignedPhasePartition n) : Measurable (a p q) :=
    ((signedPhaseEnergy_continuous c p).measurable.sub
      (signedPhaseEnergy_continuous c q).measurable).div_const _
  have hA (i p q) : Integrable (A i p q) := (hf p i).star.integrable_mul (hg q i)
  have hF (t : ℝ) (i p q) : Integrable (F i p q t) :=
    split_phase_integrable ((ha p q).const_mul t) (hA i p q)
  have hterm (i p q) := fieldFamily_phase_limit (ha p q)
    (fun r hr k => by
      dsimp only [a]
      rw [fieldFamily_energy_smul c p hr, fieldFamily_energy_smul c q hr, ← mul_sub, mul_div_assoc])
    (hA i p q)
  refine ⟨_, (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun p _ =>
      hterm i p q).congr fun t => ?_⟩
  have hpoint (k : Shell n) (i : Spins n) (p q : SignedPhasePartition n) :
      conj (signedPhaseFactor c p t k * f p k i) * (signedPhaseFactor c q t k * g q k i) =
        F i p q t k := by
    rw [map_mul]
    calc
      _ = (conj (signedPhaseFactor c p t k) * signedPhaseFactor c q t k) * A i p q k := by
        unfold A
        ring
      _ = _ := by
        simp only [signedPhaseFactor, split_conj_phase, F, a]
        congr 2
        ring
  simp only [sectorInner, signedPhaseSector, map_sum, Finset.sum_mul, Finset.mul_sum, hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun q _ =>
    integrable_finsetSum _ (fun p _ => hF t i p q)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun p _ => hF t i p q))]
  exact Finset.sum_congr rfl fun q _ => (integral_finsetSum _ (fun p _ => hF t i p q)).symm

/-- Both late ends give the same limit of the pairing of two field families. -/
theorem fieldFamilies_inner {c : Constants} {x : Realized c} {u v : ℝ → x.H.E}
    (hu : u ∈ fieldFamilies x) (hv : v ∈ fieldFamilies x) :
    ∃ a : ℂ, Tendsto (fun t => ⟪u t,v t⟫_ℂ) (cocompact ℝ) (𝓝 a) := by
  obtain ⟨_, hU⟩ := fieldFamilies_wave hu
  obtain ⟨⟨N, hN⟩, hV⟩ := fieldFamilies_wave hv
  have hsector (n : ℕ) : ∃ a : ℂ,
      Tendsto (fun t => sectorInner (x.F.wave n (u t)) (x.F.wave n (v t))) (cocompact ℝ) (𝓝 a) := by
    obtain ⟨f, hf, _, hfu⟩ := hU n
    obtain ⟨g, hg, _, hgv⟩ := hV n
    obtain ⟨a, ha⟩ := fieldFamily_sector_limit c hf hg
    exact ⟨a, ha.congr fun t => (Boson.sectorInner_congr (hfu t) (hgv t)).symm⟩
  choose a ha using hsector
  refine ⟨∑ n ∈ Finset.range (N+1), a n,
    (tendsto_finsetSum (Finset.range (N+1)) (fun n _ => ha n)).congr fun t => ?_⟩
  exact (split_inner_sum (u t) (v t) (fun n hn => hN n hn t)).symm

/-- The norm of a field family converges to the same value at both late ends. -/
theorem fieldFamilies_norm {c : Constants} {x : Realized c} {u : ℝ → x.H.E}
    (hu : u ∈ fieldFamilies x) :
    ∃ R : ℝ, Tendsto (fun t => ‖u t‖) (cocompact ℝ) (𝓝 R) := by
  obtain ⟨a, ha⟩ := fieldFamilies_inner hu hu
  refine ⟨Real.sqrt a.re, (((Real.continuous_sqrt.comp Complex.continuous_re).tendsto a).comp ha).congr
    fun t => ?_⟩
  change Real.sqrt (⟪u t,u t⟫_ℂ).re = ‖u t‖
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end QG.Scalar.Scattering

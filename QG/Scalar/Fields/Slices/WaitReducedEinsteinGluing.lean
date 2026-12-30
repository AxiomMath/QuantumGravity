import QG.Scalar.Fields.Slices.ADMCompactReducedEinsteinSolve
import QG.Scalar.Fields.Slices.WaitGreenSource

/-! Exhaustion and gluing of signed reduced Einstein–scalar solutions on an open wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)
open private metricSecond connectionNumeratorSecond inverseDerivativeVariation
  connectionDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

private theorem variationGerm_d4 {f f' : Function4} {p : Four} (h : f =ᶠ[𝓝 p] f') (k : Index) :
    d4 f k p = d4 f' k p := by
  unfold d4
  rw [h.fderiv_eq]

private theorem variationGerm_matrixD {m m' : Metric4} {p : Four}
    (h : m =ᶠ[𝓝 p] m') (k : Index) : matrixD m k p = matrixD m' k p := by
  ext a b
  simp only [matrixD_apply]
  exact variationGerm_d4 (h.fun_comp fun M => M a b) k

private theorem variationGerm_connectionVariation {g m m' : Metric4} {p : Four}
    (hm : m =ᶠ[𝓝 p] m') (a i j : Index) :
    connectionVariation g m p a i j = connectionVariation g m' p a i j := by
  simp only [connectionVariation, connectionNumerator, variationGerm_matrixD hm, hm.self_of_nhds]

private theorem variationGerm_ricciVariation {g m m' : Metric4} {p : Four}
    (hm : m =ᶠ[𝓝 p] m') : ricciVariation g m p = ricciVariation g m' p := by
  have hsecond (k l a b : Index) : metricSecond m p k l a b = metricSecond m' p k l a b :=
    variationGerm_d4 (hm.eventually_nhds.mono fun q hq => by
      change m =ᶠ[𝓝 q] m' at hq
      exact variationGerm_d4 (hq.fun_comp fun M => M a b) l) k
  simp only [ricciVariation, ricciVariationQuadratic, variationGerm_connectionVariation hm,
    connectionDerivativeVariation, connectionDerivativeVariationLower, inverseDerivativeVariation,
    connectionNumeratorSecond, connectionNumerator, hsecond, variationGerm_matrixD hm,
    hm.self_of_nhds]

/-- The lowered wave gauge only depends on the germs of the perturbations. -/
theorem loweredWaveGauge_congr_variation {γ : ℝ} {g m m' : Metric4} {φ ψ ψ' : Function4}
    {p : Four} (hm : m =ᶠ[𝓝 p] m') (hψ : ψ =ᶠ[𝓝 p] ψ') :
    loweredWaveGauge γ g m φ ψ p = loweredWaveGauge γ g m' φ ψ' p := by
  have hW : scalarWaveGauge γ g m φ ψ p = scalarWaveGauge γ g m' φ ψ' p := by
    funext a
    simp only [scalarWaveGauge, contractedConnectionVariation,
      variationGerm_connectionVariation hm, hψ.self_of_nhds]
  simp only [loweredWaveGauge, hW]

/-- Both reduced equations transfer to perturbations agreeing in a neighborhood. -/
theorem ReducedEinsteinScalarEquations.congr_variation {γ : ℝ} {g m m' : Metric4}
    {φ ψ ψ' : Function4} {p : Four} {J : Tensor} {F : ℝ}
    (h : ReducedEinsteinScalarEquations γ g m φ ψ p J F)
    (hm : m =ᶠ[𝓝 p] m') (hψ : ψ =ᶠ[𝓝 p] ψ') :
    ReducedEinsteinScalarEquations γ g m' φ ψ' p J F := by
  have hW : loweredWaveGauge γ g m φ ψ =ᶠ[𝓝 p] loweredWaveGauge γ g m' φ ψ' := by
    filter_upwards [hm.eventually_nhds, hψ.eventually_nhds] with q hmq hψq
    exact loweredWaveGauge_congr_variation hmq hψq
  have hD (k i : Index) : waveGaugeCovariantDerivative γ g m φ ψ p k i =
      waveGaugeCovariantDerivative γ g m' φ ψ' p k i := by
    have hWi : (fun q => loweredWaveGauge γ g m φ ψ q i) =ᶠ[𝓝 p]
        (fun q => loweredWaveGauge γ g m' φ ψ' q i) := hW.fun_comp fun W => W i
    simp only [waveGaugeCovariantDerivative, variationGerm_d4 hWi, hW.self_of_nhds]
  constructor
  · intro i j
    simpa only [metricScalarRicciVariation, variationGerm_ricciVariation hm,
      variationGerm_d4 hψ, hD] using h.metric i j
  · simpa only [scalarWaveVariation_add_gauge, reducedGerm_box (EventuallyEq.refl _ g) hψ,
      hm.self_of_nhds, hψ.self_of_nhds] using h.scalar

/-- Nested closed slabs contained in the wait, whose open interiors cover the wait.
The two fixed dates bound the time projection of the source strictly. -/
structure WaitSlabExhaustion (d : History) (i : ℕ) (K : Set Four) where
  before : ℝ
  after : ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  ordered : before < after
  lo_before : ∀ n, lo n < before
  after_hi : ∀ n, after < hi n
  source_dates : Prod.fst '' K ⊆ Ioo before after
  inside : ∀ n, Icc (lo n) (hi n) ⊆ interior d i
  nested : ∀ ⦃n k⦄, n ≤ k → Ioo (lo n) (hi n) ⊆ Ioo (lo k) (hi k)
  cofinal : ∀ t ∈ interior d i, ∃ n, t ∈ Ioo (lo n) (hi n)

/-- A compact source locus in a nonempty wait admits a cofinal slab exhaustion. -/
theorem exists_waitSlabExhaustion {d : History} {i : ℕ} {K : Set Four}
    (hI : (interior d i).Nonempty) (hK : IsCompact K)
    (hKI : Prod.fst '' K ⊆ interior d i) : Nonempty (WaitSlabExhaustion d i K) := by
  let l := min 0 (waitTime d i)
  let r := max 0 (waitTime d i)
  change (Ioo l r).Nonempty at hI
  change Prod.fst '' K ⊆ Ioo l r at hKI
  obtain ⟨t₀, h₀, h₁⟩ := hI
  have hdates : ∃ a b : ℝ, l < a ∧ a < b ∧ b < r ∧ Prod.fst '' K ⊆ Ioo a b := by
    by_cases hn : (Prod.fst '' K).Nonempty
    · have hT := hK.image continuous_fst
      obtain ⟨s, hs, hsmin⟩ := hT.exists_isLeast hn
      obtain ⟨t, ht, htmax⟩ := hT.exists_isGreatest hn
      obtain ⟨a, ha₀, ha₁⟩ := exists_between (hKI hs).1
      obtain ⟨b, hb₀, hb₁⟩ := exists_between (hKI ht).2
      exact ⟨a, b, ha₀, ha₁.trans_le ((hsmin ht).trans hb₀.le), hb₁,
        fun _ h => ⟨ha₁.trans_le (hsmin h), (htmax h).trans_lt hb₀⟩⟩
    · obtain ⟨a, ha₀, ha₁⟩ := exists_between h₀
      obtain ⟨b, hb₀, hb₁⟩ := exists_between h₁
      exact ⟨a, b, ha₀, ha₁.trans hb₀, hb₁, fun t ht => (hn ⟨t, ht⟩).elim⟩
  obtain ⟨a, b, ha, hab, hb, hKdates⟩ := hdates
  let L (n : ℕ) := l + (a - l) / ((n : ℝ) + 2)
  let R (n : ℕ) := r - (r - b) / ((n : ℝ) + 2)
  have hpos (n : ℕ) : 0 < (n : ℝ) + 2 := by positivity
  have hgt (n : ℕ) : 1 < (n : ℝ) + 2 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hleft (n : ℕ) : l < L n := lt_add_of_pos_right _ (div_pos (sub_pos.mpr ha) (hpos n))
  have hright (n : ℕ) : R n < r := sub_lt_self _ (div_pos (sub_pos.mpr hb) (hpos n))
  have hlo (n : ℕ) : L n < a := by
    unfold L
    have h := div_lt_self (sub_pos.mpr ha) (hgt n)
    linarith
  have hhi (n : ℕ) : b < R n := by
    unfold R
    have h := div_lt_self (sub_pos.mpr hb) (hgt n)
    linarith
  have hmono ⦃n k : ℕ⦄ (hnk : n ≤ k) : Ioo (L n) (R n) ⊆ Ioo (L k) (R k) := by
    have hc : (n : ℝ) + 2 ≤ (k : ℝ) + 2 := add_le_add_left (show (n : ℝ) ≤ k by exact_mod_cast hnk) 2
    have hL := div_le_div_of_nonneg_left (sub_nonneg.mpr ha.le) (hpos n) hc
    have hR := div_le_div_of_nonneg_left (sub_nonneg.mpr hb.le) (hpos n) hc
    exact Ioo_subset_Ioo (add_le_add_right hL _) (sub_le_sub_left hR _)
  refine ⟨⟨a, b, L, R, hab, hlo, hhi, hKdates, ?_, hmono, ?_⟩⟩
  · intro n t ht
    change t ∈ Ioo l r
    exact ⟨(hleft n).trans_le ht.1, ht.2.trans_lt (hright n)⟩
  · intro t ht
    change t ∈ Ioo l r at ht
    obtain ⟨n, hn⟩ := exists_nat_gt ((a - l) / (t - l))
    obtain ⟨k, hk⟩ := exists_nat_gt ((r - b) / (r - t))
    have hnl : (a - l) / ((n : ℝ) + 2) < t - l := by
      apply (div_lt_iff₀ (hpos n)).2
      rw [mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr ht.1)).1 (hn.trans (lt_add_of_pos_right _ (by norm_num)))
    have hkr : (r - b) / ((k : ℝ) + 2) < r - t := by
      apply (div_lt_iff₀ (hpos k)).2
      rw [mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr ht.2)).1 (hk.trans (lt_add_of_pos_right _ (by norm_num)))
    have hnmax : (n : ℝ) + 2 ≤ (↑(max n k) : ℝ) + 2 :=
      add_le_add_left (show (n : ℝ) ≤ ↑(max n k) by exact_mod_cast le_max_left n k) 2
    have hkmax : (k : ℝ) + 2 ≤ (↑(max n k) : ℝ) + 2 :=
      add_le_add_left (show (k : ℝ) ≤ ↑(max n k) by exact_mod_cast le_max_right n k) 2
    have hL := (div_le_div_of_nonneg_left (sub_nonneg.mpr ha.le) (hpos n) hnmax).trans_lt hnl
    have hR := (div_le_div_of_nonneg_left (sub_nonneg.mpr hb.le) (hpos k) hkmax).trans_lt hkr
    refine ⟨max n k, ?_, ?_⟩
    · unfold L
      linarith
    · unfold R
      linarith

/-- Use the compact locus and time containment carried by the source. -/
theorem exists_waitSlabExhaustion_of_completeSource {d : History} {i : ℕ}
    {g : Metric4} {φ : Function4} {J : Source}
    (hI : (interior d i).Nonempty) (hJ : CompleteSource g φ (interior d i) J) :
    Nonempty (WaitSlabExhaustion d i (locus J)) :=
  exists_waitSlabExhaustion hI (completeSource_locus_compact hJ) hJ.2.2.2.1

namespace WaitSlabExhaustion

variable {d : History} {i : ℕ} {K : Set Four}

/-- A force supported on the enclosed locus vanishes on the selected closed collar. -/
theorem source_zero (E : WaitSlabExhaustion d i K) {J : Metric4} {F : Function4}
    (hs : ∀ p ∉ K, J p = 0 ∧ F p = 0) (forward : Bool) (n : ℕ) :
    ∀ t ∈ (if forward then Icc (E.lo n) E.before else Icc E.after (E.hi n)),
      ∀ x : Space3, J (t,x) = 0 ∧ F (t,x) = 0 := by
  intro t ht x
  apply hs
  intro hp
  have htime := E.source_dates (mem_image_of_mem Prod.fst hp)
  change t ∈ Ioo E.before E.after at htime
  cases forward
  · exact (not_lt_of_ge ht.1) htime.2
  · exact (not_lt_of_ge ht.2) htime.1

end WaitSlabExhaustion

private theorem reaches_mono_interval {g : Metric4} {I I' : Set ℝ} {p q : Four}
    (hI : I ⊆ I') (h : Reaches g I p q) : Reaches g I' p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hpq ih =>
    obtain ⟨f, h₀, h₁, hs, hc⟩ := hpq
    exact ih.tail ⟨f, h₀, h₁, hs, fun t ht => ⟨hI (hc t ht).1, (hc t ht).2⟩⟩

/-- Compatible signed slab solutions glue with their exact reduced equations and causal support. -/
theorem WaitSlabExhaustion.glue {d : History} {i : ℕ} {K : Set Four}
    (E : WaitSlabExhaustion d i K) (forward : Bool) (γ : ℝ) (g : Metric4) (φ : Function4)
    (J : Metric4) (F : Function4) (m : ℕ → Metric4) (ψ : ℕ → Function4)
    (hm : ∀ n a b, ContDiffOn ℝ ∞ (fun p => m n p a b) (Ioo (E.lo n) (E.hi n) ×ˢ univ))
    (hψ : ∀ n, ContDiffOn ℝ ∞ (ψ n) (Ioo (E.lo n) (E.hi n) ×ˢ univ))
    (hsymm : ∀ n p, p.1 ∈ Ioo (E.lo n) (E.hi n) → (m n p).IsSymm)
    (hzero : ∀ n t, t ∈ Ioo (E.lo n) (E.hi n) →
      t ∈ (if forward then Iic E.before else Ici E.after) →
        ∀ x : Space3, (m n (t,x), ψ n (t,x)) = 0)
    (heq : ∀ n p, p.1 ∈ Ioo (E.lo n) (E.hi n) →
      ReducedEinsteinScalarEquations γ g (m n) φ (ψ n) p (J p) (F p))
    (hsupp : ∀ n p, p.1 ∈ Ioo (E.lo n) (E.hi n) → (m n p, ψ n p) ≠ 0 →
      ∃ q ∈ K, if forward then Reaches g (Icc (E.lo n) (E.hi n)) q p
        else Reaches g (Icc (E.lo n) (E.hi n)) p q)
    (hagree : ∀ n k, n ≤ k → ∀ p, p.1 ∈ Ioo (E.lo n) (E.hi n) →
      (m n p, ψ n p) = (m k p, ψ k p)) :
    ∃ (M : Metric4) (Ψ : Function4),
      ContDiffOn ℝ ∞ M (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ ∞ Ψ (Prod.fst ⁻¹' interior d i) ∧
      (∀ p, (M p).IsSymm) ∧
      (∀ n p, p.1 ∈ Ioo (E.lo n) (E.hi n) → (M p, Ψ p) = (m n p, ψ n p)) ∧
      (∀ t ∈ interior d i, t ∈ (if forward then Iic E.before else Ici E.after) →
        ∀ x : Space3, (M (t,x), Ψ (t,x)) = 0) ∧
      ∀ p, p.1 ∈ interior d i →
        ReducedEinsteinScalarEquations γ g M φ Ψ p (J p) (F p) ∧
        ((M p, Ψ p) ≠ 0 → ∃ q ∈ K, if forward then Reaches g (interior d i) q p
          else Reaches g (interior d i) p q) := by
  classical
  let U (p : Four) : Tensor × ℝ := if ht : p.1 ∈ interior d i then
    (m (E.cofinal p.1 ht).choose p, ψ (E.cofinal p.1 ht).choose p) else 0
  let M : Metric4 := fun p => (U p).1
  let Ψ : Function4 := fun p => (U p).2
  have hlocal (n : ℕ) (p : Four) (hp : p.1 ∈ Ioo (E.lo n) (E.hi n)) :
      U p = (m n p, ψ n p) := by
    have ht := E.inside n (Ioo_subset_Icc_self hp)
    have hchoose := (E.cofinal p.1 ht).choose_spec
    simp only [U, dite_eq_left ht]
    rcases le_total (E.cofinal p.1 ht).choose n with h | h
    · exact hagree _ _ h p hchoose
    · exact (hagree _ _ h p hp).symm
  have hgerm (n : ℕ) (p : Four) (hp : p.1 ∈ Ioo (E.lo n) (E.hi n)) :
      U =ᶠ[𝓝 p] fun q => (m n q, ψ n q) := by
    have hN : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ Ioo (E.lo n) (E.hi n) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
    exact hN.mono fun q hq => hlocal n q hq
  have hMs (a b : Index) : ContDiffOn ℝ ∞ (fun p => M p a b) (Prod.fst ⁻¹' interior d i) := by
    intro p hp
    obtain ⟨n, hn⟩ := E.cofinal p.1 hp
    have hO : IsOpen (Ioo (E.lo n) (E.hi n) ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
    exact (((hm n a b).contDiffAt (hO.mem_nhds ⟨hn, mem_univ _⟩)).congr_of_eventuallyEq
      ((hgerm n p hn).fun_comp fun v => v.1 a b)).contDiffWithinAt
  have hM : ContDiffOn ℝ ∞ M (Prod.fst ⁻¹' interior d i) := by
    let e : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have hEntries : ContDiffOn ℝ ∞ (fun p a b => M p a b) (Prod.fst ⁻¹' interior d i) :=
      contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => hMs a b
    exact e.contDiff.comp_contDiffOn hEntries
  refine ⟨M, Ψ, hM, ?_, ?_, hlocal, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := E.cofinal p.1 hp
    have hO : IsOpen (Ioo (E.lo n) (E.hi n) ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
    exact (((hψ n).contDiffAt (hO.mem_nhds ⟨hn, mem_univ _⟩)).congr_of_eventuallyEq
      ((hgerm n p hn).fun_comp Prod.snd)).contDiffWithinAt
  · intro p
    by_cases hp : p.1 ∈ interior d i
    · obtain ⟨n, hn⟩ := E.cofinal p.1 hp
      change (U p).1.IsSymm
      rw [hlocal n p hn]
      exact hsymm n p hn
    · simp [M, U, hp, Matrix.IsSymm]
  · intro t ht hside x
    obtain ⟨n, hn⟩ := E.cofinal t ht
    change U (t,x) = 0
    rw [hlocal n (t,x) hn]
    exact hzero n t hn hside x
  · intro p hp
    obtain ⟨n, hn⟩ := E.cofinal p.1 hp
    have hG := (hgerm n p hn).symm
    refine ⟨(heq n p hn).congr_variation (hG.fun_comp Prod.fst) (hG.fun_comp Prod.snd), ?_⟩
    intro h
    change U p ≠ 0 at h
    rw [hlocal n p hn] at h
    obtain ⟨q, hq, hr⟩ := hsupp n p hn h
    exact ⟨q, hq, by cases forward <;> exact reaches_mono_interval (E.inside n) hr⟩

end QG.Scalar.Fields

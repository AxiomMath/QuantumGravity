import QG.Scalar.Laboratory.Paths.PathPeak
import QG.Scalar.Laboratory.Paths.PathWitness
import QG.Scalar.BlackHoles.Records.Memory.Stability

/-! The native path limit on one charged reset family. -/

noncomputable section
open Filter
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.PathTrials
open QG.ScalarModel QG.Canonical QG.Canonical.PathAccess
open QG.ScalarModel.Paths hiding flight readingCost
open QG.Canonical.Paths (flight readingCost)
open QG.Recognition QG.Witness

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L} {Y : Hilbert}

/-- The actual channel through the signed wait, including the erasure flags
and the retained reset system. -/
def FlightLaw (ports : Split Out s.H Y) (actual : Pull Input Y)
    (h : Path → Test) (wait : ℝ) : Prop :=
  ∀ A C i j, ⟪ket i, actual (ports.left.pull A * ports.right.pull C) (ket j)⟫_ℂ =
    ∑ a, ∑ d, ⟪ket a, A (ket d)⟫_ℂ *
      s.blank.read ((flight s h wait i a).adjoint * C * flight s h wait j d)

/-- The phase comparison keeps the same retained blank. -/
def TargetLaw (ports : Split Out s.H Y) (ideal : Pull Input Y) (τ : ℝ) : Prop :=
  ∀ A C i j, ⟪ket i, ideal (ports.left.pull A * ports.right.pull C) (ket j)⟫_ℂ =
    ⟪target x l r τ i, A (target x l r τ j)⟫_ℂ * s.blank.read C

/-- Admission for the actual channel and exact bill on its reduced states. -/
def Grants (rule : Admission.Rule x) (stock : State x.H) (ports : Split Out s.H Y)
    (actual : Pull Input Y) (h : Path → Test) (wait : ℝ) : Prop :=
  ∀ (ρ : State Input) σ field, Reduced actual ρ σ →
    Reduced (ports.right.pull ∘ s.J.left.pull) σ field →
    rule.external (pathCommand R L h wait) stock ρ actual
      (pathPeak s h wait stock field ρ).toReal
      (stateMean field x.D.energy - stateMean stock x.D.energy)

private theorem ket_left {ι : Type} [Fintype ι] (i : ι) (v : (Register ι).E) :
    ⟪ket i, v⟫_ℂ = v i := by
  simp only [ket, EuclideanSpace.basisFun_inner]

private theorem path_matrix_ext {A B : Op Input}
    (h : ∀ i j : Path, ⟪ket i, A (ket j)⟫_ℂ = ⟪ket i, B (ket j)⟫_ℂ) : A = B := by
  have hk (j : Path) : A (ket j) = B (ket j) := by
    apply WithLp.ofLp_injective 2
    funext i
    simpa only [ket, EuclideanSpace.basisFun_inner] using h i j
  apply ContinuousLinearMap.ext
  intro v
  have hv : (∑ i : Path, v i • ket i) = v := by
    simpa only [ket, EuclideanSpace.basisFun_inner] using
      (EuclideanSpace.basisFun Path ℂ).sum_repr' v
  calc
    A v = A (∑ i, v i • ket i) := congrArg A hv.symm
    _ = B (∑ i, v i • ket i) := by simp only [map_sum, map_smul, hk]
    _ = B v := congrArg B hv

/-- The physical endpoint marginal is the all-flag coherent field reading. -/
theorem flight_field {ports : Split Out s.H Y} {actual : Pull Input Y}
    {h : Path → Test} {wait : ℝ} (physical : FlightLaw ports actual h wait) (T : Op x.H) :
    actual (ports.right.pull (s.J.left.pull T)) = coherentField s (flight s h wait) T := by
  apply path_matrix_ext
  intro i j
  have hp := physical 1 (s.J.left.pull T) i j
  simp only [ports.left.total, one_mul, one_apply_eq_self, ket, EuclideanSpace.basisFun_inner] at hp
  simp only [coherentField, sum_apply, smul_apply, inner_sum, inner_smul_right, mu, outer,
    InnerProductSpace.rankOne_apply, ket, EuclideanSpace.basisFun_inner]
  rw [hp]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul, mul_ite]

/-- Normality supplies the actual output states. Their terminal field
price follows from the physical endpoint and complete export-prefix price. -/
theorem reached_field {ports : Split Out s.H Y} {actual : Pull Input Y}
    {h : Path → Test} {wait B : ℝ} (ha : IsChannel actual)
    (physical : FlightLaw ports actual h wait) (cost : readingCost s h wait B)
    (hB : 0 ≤ B*L) (ρ : State Input) :
    ∃ σ field, Reduced actual ρ σ ∧ Reduced (ports.right.pull ∘ s.J.left.pull) σ field ∧
      MeanBound field x.D.energy (B*L) := by
  obtain ⟨V, hV⟩ := ha
  obtain ⟨σ, hσ⟩ := channelState V ρ
  obtain ⟨mid, hmid⟩ := channelState ports.right σ
  obtain ⟨field, hfield⟩ := channelState s.J.left mid
  have reduced : Reduced actual ρ σ := fun T => ((congrArg ρ.read (hV T)).trans (hσ T)).symm
  have marginal : Reduced (ports.right.pull ∘ s.J.left.pull) σ field :=
    fun T => ((hmid (s.J.left.pull T)).trans (hfield T)).symm
  refine ⟨σ, field, reduced, marginal, ?_, hB⟩
  have hf : Reduced (coherentField s (flight s h wait)) ρ field := fun T =>
    (marginal T).trans ((reduced _).trans (congrArg ρ.read (flight_field physical T)))
  have hOne : fractions (1 : Bool → ℝ) := fun _ => Set.right_mem_Icc.mpr zero_le_one
  exact (fieldMean_eq hf).symm.trans_le (PathPeak.reading_mean cost ρ hOne hOne)

private theorem mean_mono {H : Hilbert} {ρ : State H} {A : Spectrum H} {B C : ℝ}
    (h : MeanBound ρ A B) (hc : B ≤ C) : MeanBound ρ A C :=
  ⟨h.1.trans (ENNReal.ofReal_le_ofReal hc), h.2.trans hc⟩

private theorem memory_mono {B C : ℝ} (h : Gate.MemoryReset s B)
    (hc : B ≤ C) (hL : 0 < L) : Gate.MemoryReset s C := by
  obtain ⟨regular, fresh, start, U, packet, product, continuous, zero, commutant, weyl,
    endpoint, angles⟩ := h
  refine ⟨regular, fresh, start, U, packet, product, continuous, zero, commutant, weyl,
    endpoint, fun θ hθ => ?_⟩
  obtain ⟨ρ, law, price⟩ := angles θ hθ
  exact ⟨ρ, law, mean_mono price (div_le_div_of_nonneg_right hc hL.le)⟩

/-- Enlarge the prefix budget while retaining the supplied reset's rotations. -/
theorem prefix_cost {rule : Admission.Rule x} {h : Path → Test} {B₀ B C : ℝ}
    (reset : ResetAt rule s B₀) (paid : Gate.PrefixCost s h B)
    (hL : 0 < L) (h₀ : B₀ ≤ C) (hC : B ≤ C) : Gate.PrefixCost s h C := by
  obtain ⟨_, ⟨gates, full, encoding⟩, ⟨stock, stocklaw, stockprice⟩, loads⟩ := paid
  have henergy := mul_le_mul_of_nonneg_right hC hL.le
  have hnumber := mul_le_mul_of_nonneg_right hC (sq_nonneg L)
  refine ⟨memory_mono reset.toMemoryReset h₀ hL,
    ⟨gates, full, fun t ht v hv k hk => ?_⟩,
    ⟨stock, stocklaw, mean_mono stockprice (div_le_div_of_nonneg_right hC hL.le)⟩, ?_⟩
  · exact ⟨(encoding t ht v hv k hk).1.trans henergy,
      (encoding t ht v hv k hk).2.trans hnumber⟩
  · intro i t ht e he
    obtain ⟨ρ, law, energy, ρ₀, law₀, number⟩ := loads i t ht e he
    exact ⟨ρ, law, mean_mono energy henergy, ρ₀, law₀, mean_mono number hnumber⟩

private theorem reading_cost_mono {h : Path → Test} {wait B C : ℝ}
    (paid : readingCost s h wait B) (hL : 0 ≤ L) (hC : B ≤ C) :
    readingCost s h wait C := by
  intro a b ha hb v hv k hk
  exact (paid a b ha hb v hv k hk).trans (mul_le_mul_of_nonneg_right hC hL)

private theorem plus_norm : ‖(plus : Input.E)‖ = 1 := by
  have h (i : Path) : plus i = (1/2 : ℂ) := by
    rw [← ket_left, plus, ← Complex.coe_smul, inner_smul_right, inner_sum]
    simp only [ket, EuclideanSpace.basisFun_inner]
    norm_num [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  rw [EuclideanSpace.norm_eq]
  simp only [h, norm_div, norm_one, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem ideal_on_plus {ports : Split Out s.H Y} {ideal : Pull Input Y} {τ : ℝ}
    (compare : TargetLaw ports ideal τ) (A : Op Out) :
    ev plus (ideal (ports.left.pull A)) =
      ev ((1/2 : ℝ) • ∑ i : Path, target x l r τ i) A := by
  have he (i j : Path) : ⟪ket i, ideal (ports.left.pull A) (ket j)⟫_ℂ =
      ⟪target x l r τ i, A (target x l r τ j)⟫_ℂ := by
    simpa only [ports.right.total, mul_one, readOne] using compare A 1 i j
  let q : ℂ := ((1/2 : ℝ) : ℂ)
  change ev (q • ∑ i, ket i) (ideal (ports.left.pull A)) =
    ev (q • ∑ i, target x l r τ i) A
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, map_sum, inner_sum, sum_inner, he]

private theorem err_channel {H K : Hilbert} {Φ Ψ : Pull H K} {δ : ℝ}
    (h : ErrorLE Φ Ψ δ) : IsChannel Φ :=
  let ⟨V, _, hV, _⟩ := h
  ⟨V, fun T => (hV T).1⟩

private theorem err_mono {H K : Hilbert} {Φ Ψ : Pull H K} {δ ε : ℝ}
    (h : ErrorLE Φ Ψ δ) (hδε : δ ≤ ε) : ErrorLE Φ Ψ ε := by
  obtain ⟨V, W, hvw, error⟩ := h
  exact ⟨V, W, hvw, error.trans hδε⟩

/-- Read the finite Bell score from a complete comparison, by testing the
normalized logical plus state and the actual left-port witness. -/
theorem score_of_comparison {ports : Split Out s.H Y} {actual ideal : Pull Input Y}
    {δ : ℝ} (hδ : delta x l r ≠ 0) (hδ₀ : 0 ≤ δ)
    (compare : TargetLaw ports ideal (Real.pi*c.hbar/|delta x l r|))
    (complete : ErrorLE actual ideal δ) :
    let τ := Real.pi*c.hbar/|delta x l r|
    |(ev plus (actual (ports.left.pull (witness x l r τ)))).re + 1| ≤
      ‖witness x l r τ‖ * δ := by
  let τ := Real.pi*c.hbar/|delta x l r|
  let ρ : State Input := Density.pure plus plus_norm
  have hc := complete
  obtain ⟨V, W, hvw, _⟩ := complete
  obtain ⟨σ, hσ⟩ := channelState V ρ
  obtain ⟨ω, hω⟩ := channelState W ρ
  have hactual : Reduced actual ρ σ := fun T => ((congrArg ρ.read (hvw T).1).trans (hσ T)).symm
  have hideal : Reduced ideal ρ ω := fun T => ((congrArg ρ.read (hvw T).2).trans (hω T)).symm
  have hdist := QG.Scalar.Records.predual_of_error hc (Set.mem_univ ρ) hactual hideal
  let A := ports.left.pull (witness x l r τ)
  have hb := predualBound (ρ := σ) (σ := ω) (T := A) (M := ‖A‖)
  have hn : ‖σ.read A - ω.read A‖ ≤ ‖witness x l r τ‖ * δ := by
    by_cases ha : ‖A‖ = 0
    · have hz := norm_eq_zero.mp ha
      simpa [hz, Density.read] using mul_nonneg (norm_nonneg (witness x l r τ)) hδ₀
    · exact ((hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)) le_rfl).trans
        (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (pullNorm ports.left.toOperation _) hδ₀)
  have hi : (ev plus (ideal A)).re = -1 := by
    rw [show A = ports.left.pull (witness x l r τ) from rfl, ideal_on_plus compare]
    exact path_ideal_score x l r hδ
  have hr := (Complex.abs_re_le_norm (σ.read A - ω.read A)).trans hn
  have hpure (T : Op Input) : ρ.read T = ev plus T := pureRead _ _ _
  rw [Complex.sub_re, hactual A, hideal A, hpure, hpure, hi, sub_neg_eq_add] at hr
  exact hr

/-- The signed comparison and exact grant construct the charged trial.
The two reduced output states are supplied by channel normality. -/
theorem trial_of_comparison_and_grant {rule : Admission.Rule x}
    {h : Path → Test} {B₀ B C b τ δ ε : ℝ}
    (reset : ResetAt rule s B₀) (cost : Gate.PrefixCost s h B)
    (ports : Split Out s.H Y) (actual ideal : Pull Input Y)
    (physical : FlightLaw ports actual h (τ/L+b)) (compare : TargetLaw ports ideal τ)
    (complete : ErrorLE actual ideal δ) (reading : readingCost s h (τ/L+b) B)
    (grant : Grants rule reset.stock ports actual h (τ/L+b))
    (hphase : delta x l r ≠ 0) (hL : 1 ≤ L) (hB : 0 ≤ B) (hC : 4*B ≤ C)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hscore : ‖witness x l r (Real.pi*c.hbar/|delta x l r|)‖ * δ ≤ ε) :
    Nonempty (Trial rule s reset.stock h b τ C ε) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hBC : B ≤ C := (by linarith : B ≤ 4*B).trans hC
  refine ⟨⟨Y, ports, actual, ideal, physical, compare, err_mono complete hδε,
    reading_cost_mono reading hL₀ hBC, ?_, ?_⟩⟩
  · intro hτ
    subst τ
    exact (score_of_comparison hphase hδ compare complete).trans hscore
  · intro ρ
    have reached := reached_field (err_channel complete) physical reading (mul_nonneg hB hL₀)
    obtain ⟨σ, field, actualLaw, fieldLaw, energy, peak, admission⟩ :=
      PathPeak.supplied_of_grant ports actual reset cost reading hL reached grant ρ
    have hbudget := mul_le_mul_of_nonneg_right hC hL₀
    exact ⟨σ, field, actualLaw, fieldLaw, mean_mono energy hbudget,
      peak.trans (ENNReal.ofReal_le_ofReal hbudget), admission⟩

/-- Use one stored and charged reset family, a budget independent of
accuracy and wait, and the uniform full comparison on each bounded signed
wait window. The terminal field and score follow from the supplied maps. -/
theorem limit_of_comparisons_and_grants {rule : Admission.Rule x}
    (S : ∀ L > (8 : ℝ), Canonical.Paths.Stored w R L) {Λ B₀ : ℝ} (hΛ : (8 : ℝ) < Λ)
    (hB₀ : 0 < B₀) (reset : ∀ L p, Λ ≤ L → ResetAt rule (S L p) B₀)
    (hphase : delta x l r ≠ 0)
    (supply : ∀ L h b, Paths.ErrorClass L h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
        let s := S (L n) p
        ∃ large : Λ ≤ L n, Gate.PrefixCost s (h n) B ∧
          ∀ τ : ℝ, |τ| ≤ T →
            ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Pull Input Y),
              FlightLaw ports actual (h n) (τ / L n + b n) ∧ TargetLaw ports ideal τ ∧
              ErrorLE actual ideal δ ∧ readingCost s (h n) (τ / L n + b n) B ∧
              Grants rule (reset (L n) p large).stock ports actual (h n) (τ / L n + b n)) :
    PathAccess.Limit rule w R := by
  refine ⟨S, Λ, hΛ, B₀, hB₀, reset, ?_⟩
  intro sizes h b errors T hT
  obtain ⟨B, hB, paid⟩ := supply sizes h b errors T hT
  refine ⟨max B₀ (4*B), hB₀.trans_le (le_max_left _ _), ?_⟩
  intro ε hε
  let m := ‖witness x l r (Real.pi*c.hbar/|delta x l r|)‖
  let δ := ε / (1 + m)
  have hm : 0 ≤ m := norm_nonneg _
  have hd : 0 < δ := div_pos hε (by positivity)
  have hδε : δ ≤ ε := div_le_self hε.le (by linarith)
  have hscore : m * δ ≤ ε := calc
    m * δ ≤ (1 + m) * δ := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = ε := by dsimp [δ]; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  filter_upwards [paid δ hd] with n hn
  intro p
  obtain ⟨large, prefixes, comparisons⟩ := hn p
  have hL : 1 ≤ sizes n := by linarith
  have hBC : B ≤ max B₀ (4*B) := (by linarith : B ≤ 4*B).trans (le_max_right _ _)
  refine ⟨large, prefix_cost (reset (sizes n) p large) prefixes (by linarith)
    (le_max_left _ _) hBC, ?_⟩
  intro τ hτ
  obtain ⟨Y, ports, actual, ideal, physical, compare, complete, reading, grant⟩ := comparisons τ hτ
  exact trial_of_comparison_and_grant (reset (sizes n) p large) prefixes ports actual ideal
    physical compare complete reading grant hphase hL hB.le (le_max_right _ _) hd.le hδε hscore

end QG.Scalar.Laboratory.PathTrials

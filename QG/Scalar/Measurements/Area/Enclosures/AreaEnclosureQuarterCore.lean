import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter

/-! The coherent weighted graph is a core for the actual quarter power. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral Polynomial
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private norm_square_exp_sum from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterOrbit
open private cut_exponential_graph from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter
open private enclosureExpSymbol_mul enclosureExpSymbol_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
open private screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private screenExp_denseDomain_total from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

variable {H : Hilbert} {hbar : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On a bounded exponential orbit, the span of the sums of each vector
and its next iterate is dense enough to contain the initial vector. -/
private theorem expOrbit_mem_of_steps (V : Submodule ℂ H.E) (hV : IsClosed (V : Set H.E))
    (l : Ω → ℝ) (hl : Measurable l) {B : ℝ} (hB : ∀ᵐ x ∂μ, |l x| ≤ B)
    (u : ℝ → H.E) {d : ℝ} (hd : 0 < d)
    (hStep : ∀ t : ℝ, u t + u (t+1) ∈ V)
    (hGram : ∀ s t : ℝ,
      ⟪u s,u t⟫_ℂ = ((∫ x, Real.exp ((s+t)*l x) ∂μ) : ℂ) / (d : ℂ)) :
    u 0 ∈ V := by
  let : CompleteSpace V := hV.completeSpace_coe
  rw [← V.orthogonal_orthogonal]
  apply (Vᗮ.mem_orthogonal' _).mpr
  intro z hz
  have hrec (n : ℕ) : ⟪z,u n⟫_ℂ = (-1 : ℂ)^n * ⟪z,u 0⟫_ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hzero := (V.mem_orthogonal' _).mp hz _ (hStep n)
      rw [inner_add_right, ih] at hzero
      have he := (eq_neg_of_add_eq_zero_right hzero)
      rw [Nat.cast_succ, pow_succ]
      linear_combination he
  let C := Real.exp B
  have hC : 0 < C := Real.exp_pos _
  let p (k : ℕ) : ℝ[X] := (1 - Polynomial.C C⁻¹ * Polynomial.X)^k
  let W (k : ℕ) := ∑ j ∈ Finset.range ((p k).natDegree+1), ((p k).coeff j : ℂ) • u j
  have hW (k : ℕ) : ‖W k‖ ^ 2 =
      (∫ x, ((p k).eval (Real.exp (l x))) ^ 2 ∂μ) / d := by
    have h := norm_square_exp_sum l hl hB u hGram
      (Finset.range ((p k).natDegree+1)) (fun i : ℕ => (i : ℝ)) (p k).coeff
    simpa only [W, Real.exp_nat_mul, ← eval_eq_sum_range] using h
  have hBound (k : ℕ) : ‖W k‖ ≤ Real.sqrt (μ.real univ / d) := by
    have hea : ∀ᵐ x ∂μ, ((p k).eval (Real.exp (l x))) ^ 2 ≤ 1 := by
      filter_upwards [hB] with x hx
      have hle := Real.exp_le_exp.mpr ((le_abs_self _).trans hx)
      have h1 : 0 ≤ 1 - C⁻¹ * Real.exp (l x) := sub_nonneg.mpr (by
        rw [← inv_mul_cancel₀ hC.ne']
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hC.le))
      have h2 : 1 - C⁻¹ * Real.exp (l x) ≤ 1 := sub_le_self _ (by positivity)
      simp only [p, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      exact pow_le_one₀ (pow_nonneg h1 _) (pow_le_one₀ h1 h2)
    have hi : Integrable (fun x => ((p k).eval (Real.exp (l x))) ^ 2) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (hea.mono fun _ hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hW, Real.sq_sqrt (div_nonneg measureReal_nonneg hd.le)]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [integral_const, smul_eq_mul, mul_one] using integral_mono_ae hi (integrable_const (1 : ℝ)) hea
  have hPair (k : ℕ) : ⟪z,W k⟫_ℂ =
      ((1+C⁻¹ : ℝ) : ℂ)^k * ⟪z,u 0⟫_ℂ := by
    simp only [W, inner_sum, inner_smul_right, hrec]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← eval_eq_sum_range]
    simp [p, sub_eq_add_neg]
  have hR : 0 < 1+C⁻¹ := by positivity
  have hSmall : ‖(1+C⁻¹)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_lt_one₀ hR]
    have := inv_pos.mpr hC
    linarith
  have hL : Tendsto (fun k : ℕ => ‖z‖ * Real.sqrt (μ.real univ / d) * (1+C⁻¹)⁻¹^k)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hSmall).const_mul
      (‖z‖ * Real.sqrt (μ.real univ / d))
  have hb (k : ℕ) : ‖⟪z,u 0⟫_ℂ‖ ≤ ‖z‖ * Real.sqrt (μ.real univ / d) * (1+C⁻¹)⁻¹^k := by
    have hle := (norm_inner_le_norm (𝕜 := ℂ) z (W k)).trans
      (mul_le_mul_of_nonneg_left (hBound k) (norm_nonneg _))
    rw [hPair, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hle
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR _), mul_comm ‖⟪z,u 0⟫_ℂ‖]
    exact hle
  have hzero : ⟪z,u 0⟫_ℂ = 0 :=
    norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hL (Eventually.of_forall hb))
  simpa only [inner_eq_zero_symm] using hzero

private abbrev sumPair : (H.E × H.E) →ₗ[ℂ] H.E := LinearMap.fst ℂ _ _ + LinearMap.snd ℂ _ _

private def weightedPairs (F : Fock H hbar) (A : PartialOp areaEnclosureScreenHilbert) :
    Submodule ℂ (H.E × H.E) :=
  (Submodule.span ℂ {p | ∃ a b, Graph A a b ∧ p = (screenExp F a,screenExp F b)}).topologicalClosure

set_option maxHeartbeats 1000000 in
private theorem quarter_sum_range_dense (F : Fock H hbar) (KR : Spectrum areaEnclosureScreenHilbert) :
    Dense ((weightedPairs F (KR.mult (enclosureExpSymbol (1/4)))).map sumPair : Set H.E) := by
  let A := KR.mult (enclosureExpSymbol (1/4))
  let G := weightedPairs F A
  let V := (G.map sumPair).topologicalClosure
  rw [dense_iff_closure_eq]
  change (V : Set H.E) = univ
  have hV : IsClosed (V : Set H.E) := Submodule.isClosed_topologicalClosure _
  have hCut (m n : ℕ) (a : dialScreen) (ha : ∀ᵐ k ∂KR.law a, k ∈ band freq m) :
      screenExpOccupation F n a ∈ V := by
    choose g hg using cut_exponential_graph KR ha
    let u (t : ℝ) := screenExpOccupation F n (g (t/4))
    have hStep (t : ℝ) : u t + u (t+1) ∈ V := by
      apply Submodule.le_topologicalClosure (G.map sumPair)
      refine ⟨(u t,u (t+1)),?_,rfl⟩
      apply coherentWeightGraph_occupation F A _ n
      apply (graphProduct (enclosureExpSymbol_measurable (t/4))
        (enclosureExpSymbol_measurable (1/4)) (hg (t/4))).mpr
      rw [enclosureExpSymbol_mul, show (1/4 : ℝ) + t/4 = (t+1)/4 by ring]
      exact hg _
    let := KR.finite a
    let μ := Measure.pi (fun _ : Fin n => KR.law a)
    let l (k : Fin n → ℝ) := (∑ j, k j)/4
    have hCoord : ∀ᵐ k ∂μ, ∀ j : Fin n, |k j| ≤ (m : ℝ) :=
      eventually_all.mpr fun j => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => KR.law a) (i := j)).eventually
          (ha.mono fun k hk => by
            simpa only [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using hk)
    have hB : ∀ᵐ k ∂μ, |l k| ≤ (n : ℝ)*m/4 := by
      filter_upwards [hCoord] with k hk
      rw [show |l k| = |∑ j, k j|/4 by simp [l, abs_div]]
      apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
      calc
        |∑ j, k j| ≤ ∑ j, |k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, (m : ℝ) := Finset.sum_le_sum fun j _ => hk j
        _ = _ := by simp
    have h := expOrbit_mem_of_steps V hV l (by dsimp [l]; fun_prop) hB u
      (d := (n.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos n) hStep (fun s t => by
        have hr := occupationExpOrbit_gram F KR n a g hg (s/4) (t/4)
        have hEq (k : Fin n → ℝ) :
            (s+t) * l k = (s/4+t/4) * ∑ j, k j := by
          dsimp [l]
          ring
        simpa only [u, μ, ← integral_complex_ofReal, Complex.ofReal_natCast, ← hEq] using hr)
    have hZero : g 0 = a := graphUnique (hg 0) (by rw [enclosureExpSymbol_zero]; exact graphOne KR a)
    simpa only [u, zero_div, hZero] using h
  have hExp : ∀ a : dialScreen, screenExp F a ∈ V := by
    intro a
    have hO : ∀ n, screenExpOccupation F n a ∈ V := by
      intro n
      apply hV.mem_of_tendsto
        (((F.number.P ({(n : ℝ)} : Set ℝ)).continuous.comp (screenExp_continuous F)).tendsto a
          |>.comp (bandLimit KR freqMeas a))
      exact Eventually.of_forall fun m => hCut m n _ (by
        rw [projLaw KR (bandMeas freqMeas m)]
        exact ae_restrict_mem (bandMeas freqMeas m))
    exact hV.mem_of_tendsto (fockOccupation_hasSum F (screenExp F a))
      (Eventually.of_forall fun I => V.sum_mem (fun n _ => hO n))
  let : CompleteSpace areaEnclosureScreenHilbert.E := areaEnclosureScreenHilbert.complete
  have hTot := (totalSpan _).mp (screenExp_denseDomain_total F A
    (KR.real (fun x => Real.exp ((1/4 : ℝ)*x)) (by fun_prop)).dense_domain)
  exact eq_univ_of_forall fun v => closure_minimal (Submodule.span_le.mpr
    (by rintro _ ⟨a,rfl⟩; exact hExp a)) hV (hTot v)

private theorem quarter_graph_norm_le (D : Spectrum H) {x y : H.E}
    (h : Graph (D.mult commutantQuarterSymbol) x y) : ‖x‖ ≤ ‖x+y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 ≤ (⟪x,y⟫_ℂ).re := by
    rw [graphDiag D commutantQuarterSymbol_measurable h]
    unfold commutantQuarterSymbol
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  have hs : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖x+y‖ := calc
    _ = (⟪x,x⟫_ℂ).re := by rw [← pow_two, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
    _ ≤ (⟪x,x+y⟫_ℂ).re := by rw [inner_add_right, Complex.add_re]; linarith
    _ ≤ ‖⟪x,x+y⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_left hs (norm_pos_iff.mpr hx)

/-- Equality of the closed coherent weight graph with the actual full
vacuum modular quarter graph on the original Hilbert carrier. -/
theorem commutantModular_quarter_graph_eq (F : Fock H hbar)
    (S : ClosedSubmodule ℝ dialScreen) (D : Spectrum H) (hPos : D.nonnegative)
    (hD : ∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S → ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a)) :
    coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) =
      ((D.mult commutantQuarterSymbol).graph : Set (H.E × H.E)) := by
  have hG := commutantModular_quarter_of_spectrum F S D hPos hD KR J hPolar
  refine le_antisymm hG ?_
  rintro ⟨x,y⟩ hxy
  let G := weightedPairs F (KR.mult (enclosureExpSymbol (1/4)))
  change (x,y) ∈ G
  have hClosed : IsClosed (G : Set (H.E × H.E)) := Submodule.isClosed_topologicalClosure _
  have hDense := quarter_sum_range_dense F KR
  obtain ⟨w,hw,hT⟩ := mem_closure_iff_seq_limit.mp (hDense (x+y))
  choose p hp hEq using hw
  have hSum : Tendsto (fun n => (p n).1 + (p n).2) atTop (𝓝 (x+y)) := by
    apply hT.congr
    intro n
    exact (hEq n).symm
  have hX : Tendsto (fun n => (p n).1) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := (hSum.sub (tendsto_const_nhds (x := x+y))).norm
    simp only [sub_self, norm_zero] at hs
    apply squeeze_zero (fun _ => dist_nonneg) _ hs
    intro n
    rw [dist_eq_norm, add_sub_add_comm]
    exact quarter_graph_norm_le D
      (graphSub (graphMem.mpr (hG (hp n))) (graphMem.mpr hxy))
  have hY : Tendsto (fun n => (p n).2) atTop (𝓝 y) := by
    have hy := hSum.sub hX
    rw [add_sub_cancel_left] at hy
    exact hy.congr fun n => add_sub_cancel_left (p n).1 (p n).2
  exact hClosed.mem_of_tendsto (hX.prodMk_nhds hY) (Eventually.of_forall hp)

/-- On the nonnegative spectral axis the quarter symbol is the real
one-fourth power. -/
theorem commutantQuarterSymbol_eq_rpow (k : ℝ) (hk : 0 ≤ k) :
    commutantQuarterSymbol k = ((k ^ (1/4 : ℝ) : ℝ) : ℂ) := by
  unfold commutantQuarterSymbol
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hk]
  norm_num

/-- The actual vacuum form and the full closed coherent quarter graph
share the same positive commutant spectrum. -/
theorem commutantModular_exact_quarter (F : Fock H hbar) (S : StandardSubspace dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toClosedSubmodule.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a)) :
    ∃ D : Spectrum H, D.nonnegative ∧ (∀ v : H.E, ∀ᵐ k ∂D.law v, 0 < k) ∧
      (∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S.toClosedSubmodule ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S.toClosedSubmodule →
            ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) =
        ((D.mult commutantQuarterSymbol).graph : Set (H.E × H.E)) := by
  obtain ⟨D,hP,hStrict,hD⟩ := commutantVacuum_spectrum F S
  exact ⟨D,hP,hStrict,hD,commutantModular_quarter_graph_eq F S.toClosedSubmodule D hP hD KR J hPolar⟩

end QG.Scalar.Laboratory.Enlargement

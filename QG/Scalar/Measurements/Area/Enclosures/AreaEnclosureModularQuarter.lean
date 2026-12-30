import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterOrbit

/-! The ordinary full-commutant quarter graph on the actual Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.ScalarModel.Null QG.Canonical.Null
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private enclosureExpSymbol_mul enclosureExpSymbol_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody

variable {H : Hilbert} {hbar : ℝ}

private theorem cut_exponential_graph (KR : Spectrum areaEnclosureScreenHilbert)
    {a : dialScreen} {m : ℕ} (ha : ∀ᵐ k ∂KR.law a, k ∈ band freq m) (t : ℝ) :
    ∃ b : dialScreen, Graph (KR.mult (enclosureExpSymbol t)) a b := by
  apply (graphExists (T := KR.mult (enclosureExpSymbol t))).mp
  rw [KR.domain _ (enclosureExpSymbol_measurable t)]
  let := KR.finite a
  refine (integrable_const (Real.exp (|t| * (m : ℝ)) ^ 2)).mono'
    ((enclosureExpSymbol_measurable t).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ha] with k hk
  have hk' : |k| ≤ (m : ℝ) := by simpa only [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [enclosureExpSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr _) 2
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk' (abs_nonneg _))

/-- The positive modular operator defined by the actual closed vacuum
graph has the exact coherent quarter action on the original carrier. -/
theorem commutantModular_quarter_of_spectrum (F : Fock H hbar)
    (S : ClosedSubmodule ℝ dialScreen) (D : Spectrum H) (hPos : D.nonnegative)
    (hD : ∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S → ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a)) :
    coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) ⊆
      ((D.mult commutantQuarterSymbol).graph : Set (H.E × H.E)) := by
  apply commutantQuarter_of_cut_occupations F D KR
  intro m n a b hBand hb
  choose g hg using cut_exponential_graph KR hBand
  let u (t : ℝ) := screenExpOccupation F n (g t)
  have hStep (t : ℝ) : Graph D.operator (u t) (u (t+1)) := by
    apply commutantModular_occupation F S D hD KR J hPolar n
    apply (graphProduct (enclosureExpSymbol_measurable t) (enclosureExpSymbol_measurable 1)
      (hg t)).mpr
    rw [enclosureExpSymbol_mul, add_comm 1 t]
    exact hg _
  let := KR.finite a
  let μ := Measure.pi (fun _ : Fin n => KR.law a)
  let l (k : Fin n → ℝ) := ∑ j, k j
  have hCoord : ∀ᵐ k ∂μ, ∀ j : Fin n, |k j| ≤ (m : ℝ) :=
    eventually_all.mpr fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => KR.law a) (i := j)).eventually
      (hBand.mono fun k hk => by simpa only [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs]
        using hk)
  have hB : ∀ᵐ k ∂μ, |l k| ≤ (n : ℝ) * m := by
    filter_upwards [hCoord] with k hk
    calc
      |l k| ≤ ∑ j, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (m : ℝ) := Finset.sum_le_sum fun j _ => hk j
      _ = _ := by simp
  have hq := quarter_of_bounded_exp_orbit (μ := μ) D hPos l (by dsimp [l]; fun_prop)
    hB u (d := (n.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos n)
    hStep (by simpa only [u,l,μ,integral_complex_ofReal,Complex.ofReal_natCast] using
      occupationExpOrbit_gram F KR n a g hg)
  have hZero : g 0 = a := graphUnique (hg 0) (by rw [enclosureExpSymbol_zero]; exact graphOne KR a)
  have hQuarter : g (1 / 4) = b := graphUnique (hg _) hb
  simpa only [u, hZero, hQuarter] using hq

/-- Existence of the exact vacuum-positive commutant modular spectrum with
the coherent weighted graph on the original Fock carrier. -/
theorem commutantModular_quarter (F : Fock H hbar) (S : StandardSubspace dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toClosedSubmodule.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a)) :
    ∃ D : Spectrum H, D.nonnegative ∧ (∀ v : H.E, ∀ᵐ k ∂D.law v, 0 < k) ∧
      (∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S.toClosedSubmodule ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S.toClosedSubmodule →
            ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) ⊆
        ((D.mult commutantQuarterSymbol).graph : Set (H.E × H.E)) := by
  obtain ⟨D,hP,hStrict,hD⟩ := commutantVacuum_spectrum F S
  exact ⟨D,hP,hStrict,hD,commutantModular_quarter_of_spectrum F S.toClosedSubmodule D hP hD KR J hPolar⟩

/-- The finite ordinary Weyl product on the exact enlarged physical
commutant has the actual modular fourth-root column. -/
theorem physical_enlarged_commutant_quarter_column {c₀ : Constants} {x : Realized c₀}
    {e : QG.Canonical.Background x} {I : Band} {L : Harmonics}
    (B : FlatInverse e L I) (t R : ℝ) (hR : 1 ≤ R)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i ∈ s, a i ∈ (physical_enlargedStandard B t R hR).toClosedSubmodule.symplComp) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let T := ∑ i ∈ s, c i • screenCoherentWeyl x.F (a i)
    ∃ (D : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert) (q : ι → dialScreen),
      D.nonnegative ∧
      (∀ v w : x.H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph x.F S ∧
          ∀ y y' : x.H.E, (y,y') ∈ commutantVacuumGraph x.F S →
            ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      (∀ i ∈ s, Graph (KR.mult (enclosureExpSymbol (1 / 4))) (a i) (q i)) ∧
      Graph (D.mult commutantQuarterSymbol) (T.adjoint (T x.F.o))
        (∑ i ∈ s, ∑ j ∈ s,
          (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) • screenExp x.F (-q i + q j)) := by
  classical
  intro S T
  obtain ⟨KR,J,hOrig,_,hQuarter⟩ := physical_enlarged_complementary_half_quarter B t R hR
  obtain ⟨D,hPos,_,hD,hG⟩ := commutantModular_quarter x.F
    (physical_enlargedStandard B t R hR) KR J hOrig
  choose q hq _ using fun (i : ι) (hi : i ∈ s) => hQuarter (a i) (ha i hi)
  let Q (i : ι) := if hi : i ∈ s then q i hi else 0
  have hQ : ∀ i ∈ s, Graph (KR.mult (enclosureExpSymbol (1 / 4))) (a i) (Q i) := by
    intro i hi
    simpa only [Q, dite_eq_left hi] using hq i hi
  exact ⟨D,KR,Q,hPos,hD,hQ,graphMem.mpr
    (hG (coherentWeyl_adjoint_mul_quarter x.F KR s c a Q hQ))⟩

end QG.Scalar.Laboratory.Enlargement

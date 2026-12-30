import QG.Oscillator.Sections
import QG.Oscillator.FormPassage
import QG.Oscillator.ScaleSteps

/-! Positive form realization on a Hilbert basis. Translate the origin
back after realizing 1+T. Uniform comparisons refer to the raw matrix
and the scale (1+T)^p. -/
noncomputable section
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel Spectral Recognition

variable {H : Hilbert} {n r w h : ℕ} {c B L G a b₀ p : ℝ} {σ : Fin n → ℂ}
  {T V K : Entries n} {d : Occupation n → ℝ}
  {b : HilbertBasis (Occupation n) ℂ H.E} {A : Spectrum H}

structure MatrixLaw (b : HilbertBasis (Occupation n) ℂ H.E) (T : Entries n)
    (A : Spectrum H) : Prop where
  form : MatrixRealization A b T
  core : IsGraphCore A.operator (Submodule.span ℂ (Set.range b) : Set H.E)
  compact : IsCompactOperator (A.bounded (inverseShift id))
  lifted : ∃ S, MatrixRealization S b (translateEntries T 1) ∧ A = operatorScale S

theorem SectionControl.realize (hs : SectionControl r w h c B L T (reference b₀ K) d)
    (hb : BandBounds σ r c B b₀ K) (hd : WeightControl r a L G d) (hh : 1 ≤ h)
    (b : HilbertBasis (Occupation n) ℂ H.E) :
    ∃ A : Spectrum H, MatrixLaw b T A := by
  obtain ⟨S,hS,hcompact,_,_⟩ := hs.coercive.realize b hd.cofinite
  have hpos : (operatorScale S).nonnegative := by
    apply hS.scaleNonnegative
    intro s u
    rw [finiteMatrixForm_translateEntries_re,one_mul]
    exact le_add_of_nonneg_left ((Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hs.coercive.pos.le.trans hb.slope) (Nat.cast_nonneg _))
        (sq_nonneg _)).trans ((hb.floor s u).trans (hs.dominates s u)))
  have hcore := (hs.coercive.comparePowers hS hpos hs.regular zero_le_one
    (show (1 : ℝ) ≤ h by exact_mod_cast hh)).2.2.2
  rw [operatorScale_one] at hcore
  have hcore' := addSpectrum_core (-1) hcore
  have hcol := translateEntries_columns (-1) hS.columns
  rw [translateEntries_cancel] at hcol
  have hi : InverseAt (operatorScale S).operator (Complex.I - 1)
      (S.bounded (inverseShift id)) := by
    intro x y
    rw [← powerOne,operatorScale_one,inverseAtI S,sub_smul,one_smul]
    rw [show y + x - Complex.I • x = y - (Complex.I • x - x) by abel]
  exact ⟨_,MatrixRealization.ofOperatorCore hpos hcol hcore',hcore',
    hi.compact (inverseAtI _) hcompact,S,hS,rfl⟩

def lowerGraphConstant (n r w h : ℕ) (c B L : ℝ) :=
  max 1 (lowerPowerConstant ((2*w+1)^n) c (B+3) (Real.exp (2*w*L)) (1+r) h)

def upperGraphConstant (n w h : ℕ) (B L : ℝ) :=
  max 1 (upperPowerConstant ((2*w+1)^n) (B+3) (Real.exp (2*w*L)) 1 h)

/-- Two estimates on maximal domains, with constants independent of
the guard truncation. The finite basis span is a core in each graph. -/
theorem SectionControl.powers (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw b T A) (hp : 0 ≤ p) (hph : p ≤ h) :
    PowerEstimate A (weightSpectrum b d) p p (lowerGraphConstant n r w h c B L) ∧
    PowerEstimate (weightSpectrum b d) A p p (upperGraphConstant n w h B L) ∧
    (A.power p).domain = ((weightSpectrum b d).power p).domain ∧
    IsGraphCore (A.power p) (Submodule.span ℂ (Set.range b) : Set H.E) := by
  obtain ⟨S,hS,rfl⟩ := hA.lifted
  exact hs.coercive.comparePowers hS hA.form.nonnegative hs.regular hp hph

theorem SectionControl.form_domain (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw b T A) (hh : 1 ≤ h) :
    A.root.domain = ((weightSpectrum b d).power (1/2)).domain := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  rw [← halfPowerDomain hA.form.nonnegative]
  exact (hs.powers hA (by norm_num) (by linarith)).2.2.1

theorem SectionControl.domain (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw b T A) (hh : 1 ≤ h) :
    A.operator.domain = ((weightSpectrum b d).power 1).domain := by
  rw [← powerOneDomain]
  exact (hs.powers hA zero_le_one (by exact_mod_cast hh)).2.2.1

theorem SectionControl.flight (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw b T A) (hp : 0 ≤ p) (hph : p ≤ h)
    (κ : ℝ) (ζ : {z : ℂ // 0 ≤ z.re}) (x y : H.E)
    (hxy : Graph ((weightSpectrum b d).power p) x y) :
    (weightSpectrum b d).graphBound p (flight (addSpectrum A (-κ)) ζ x)
      (lowerGraphConstant n r w h c B L * upperGraphConstant n w h B L * ‖y‖) := by
  obtain ⟨hl,hu,_⟩ := hs.powers hA hp hph
  exact shifted_flight_graph_bound A _ κ hp (zero_le_one.trans (le_max_left _ _))
    (zero_le_one.trans (le_max_left _ _)) hl hu ζ hxy

theorem SectionControl.form_floor (hs : SectionControl r w h c B L T (reference b₀ K) d)
    (hA : MatrixLaw b T A) (hb : BandBounds σ r c B b₀ K)
    {x y : H.E} (hg : Graph A.root x y) :
    ∃ z, Graph (basisSpectrum b (fun j => (level j : ℝ))).root x z ∧
      b₀ * ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 :=
  numberRootOfFormFloor hA.form (hs.coercive.pos.trans_le hb.slope)
    (fun s u => (hb.floor s u).trans (hs.dominates s u)) hg

end QG.Oscillator

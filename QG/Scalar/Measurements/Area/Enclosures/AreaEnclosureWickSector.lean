import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickCoefficients

/-! Occupation-by-occupation and full Fock bounds for a supplied readback
of the fourth-root column. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.Removal Recognition

variable {ι : Type*} {H : Hilbert} {hbar : ℝ}

def enclosureWickWeight (u v r : ℕ) : ℝ :=
  Real.sqrt ((u+v).choose u : ℝ) *
    (Real.sqrt ((u+r).choose r : ℝ) * Real.sqrt ((v+r).choose r : ℝ))

theorem enclosureWickFactorial (u v r : ℕ) :
    enclosureWickWeight u v r =
      Real.sqrt (((u+v).factorial : ℝ) * (u+r).factorial * (v+r).factorial) /
        ((u.factorial : ℝ) * v.factorial * r.factorial) :=
  areaEnclosureWickCoefficient_factorial u v r

/-- A mixed contraction, with its exact coefficient, interpreted in the
actual output-sector (L^2) space. -/
def enclosureWickTerm (s : Finset ι) (c : ι → ℂ) (l q f : ι → Amp)
    (u v r : ℕ) : Lp ℂ 2 (dm (u+v)) :=
  (enclosureWickWeight u v r : ℂ) •
    sqRep (dm (u+v)) (fun p =>
      symmetrize (enclosureWickPair (enclosureWickMixed u r s c l f)
        (enclosureWickMixed v r s c q f)) p.1 p.2)

theorem enclosureWickTerm_bound (s : Finset ι) (c : ι → ℂ) {l q f : ι → Amp}
    (hl : ∀ i ∈ s, Amplitude (l i)) (hq : ∀ i ∈ s, Amplitude (q i))
    (hf : ∀ i ∈ s, Amplitude (f i)) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (u v r : ℕ)
    (hleft : enclosureModeNorm (enclosureWickMixed u r s c l f) ≤ b (u+r))
    (hright : enclosureModeNorm (enclosureWickMixed v r s c q f) ≤ b (v+r)) :
    ‖enclosureWickTerm s c l q f u v r‖ ≤ Real.sqrt ((u+v).choose u : ℝ) *
      ((Real.sqrt ((u+r).choose r : ℝ) * b (u+r)) *
        (Real.sqrt ((v+r).choose r : ℝ) * b (v+r))) := by
  let U := enclosureWickMixed u r s c l f
  let V := enclosureWickMixed v r s c q f
  have hp := enclosureWickPair_bound (enclosureWickMixed_memLp u r s c hl hf)
    (enclosureWickMixed_memLp v r s c hq hf)
  have hs := enclosureSymmetrize_bound hp.1
  have hprod : enclosureModeNorm (symmetrize (enclosureWickPair U V)) ≤ b (u+r) * b (v+r) :=
    hs.2.trans (hp.2.trans (mul_le_mul hleft hright (Real.sqrt_nonneg _) (hb _)))
  have hw : 0 ≤ enclosureWickWeight u v r := by unfold enclosureWickWeight; positivity
  rw [enclosureWickTerm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw,
    ← enclosureModeNorm_eq_sqRep hs.1]
  exact (mul_le_mul_of_nonneg_left hprod hw).trans_eq (by unfold enclosureWickWeight; ring)

theorem enclosureWickTerm_absSummable (s : Finset ι) (c : ι → ℂ) {l q f : ι → Amp}
    (hl : ∀ i ∈ s, Amplitude (l i)) (hq : ∀ i ∈ s, Amplitude (q i))
    (hf : ∀ i ∈ s, Amplitude (f i)) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hBudget : Summable fun n => (3 : ℝ)^n * b n^2)
    (hleft : ∀ u r, enclosureModeNorm (enclosureWickMixed u r s c l f) ≤ b (u+r))
    (hright : ∀ v r, enclosureModeNorm (enclosureWickMixed v r s c q f) ≤ b (v+r))
    (u v : ℕ) :
    Summable (fun r => ‖enclosureWickTerm s c l q f u v r‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => enclosureWickTerm_bound s c hl hq hf b hb u v r (hleft u r) (hright v r))
  exact (areaEnclosureWickContraction_summable hb hBudget u v).mul_left _

private def wickTransport {k : ℕ} (p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k})
    (X : Lp ℂ 2 (dm (p.val.1+p.val.2))) : Lp ℂ 2 (dm k) :=
  cast (congrArg (fun n : ℕ => ↥(Lp ℂ 2 (dm n))) (Finset.HasAntidiagonal.mem_antidiagonal.mp p.property)) X

private theorem wickTransport_norm {k : ℕ} (p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k})
    (X : Lp ℂ 2 (dm (p.val.1+p.val.2))) : ‖wickTransport p X‖ = ‖X‖ := by
  obtain ⟨⟨u,v⟩,hp⟩ := p
  have h : u+v = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  subst k
  rfl

/-- The sector series formed from the paired ordered occupations. -/
def enclosureWickSectorColumn (s : Finset ι) (c : ι → ℂ) (l q f : ι → Amp) (k : ℕ) :
    Lp ℂ 2 (dm k) :=
  ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).attach,
    wickTransport p (∑' r, enclosureWickTerm s c l q f p.val.1 p.val.2 r)

theorem enclosureWickSectorColumn_bound (s : Finset ι) (c : ι → ℂ) {l q f : ι → Amp}
    (hl : ∀ i ∈ s, Amplitude (l i)) (hq : ∀ i ∈ s, Amplitude (q i))
    (hf : ∀ i ∈ s, Amplitude (f i)) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hBudget : Summable fun n => (3 : ℝ)^n * b n^2)
    (hleft : ∀ u r, enclosureModeNorm (enclosureWickMixed u r s c l f) ≤ b (u+r))
    (hright : ∀ v r, enclosureModeNorm (enclosureWickMixed v r s c q f) ≤ b (v+r))
    (k : ℕ) :
    ‖enclosureWickSectorColumn s c l q f k‖ ≤ areaEnclosureWickSectorBound b k := by
  unfold enclosureWickSectorColumn areaEnclosureWickSectorBound
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal k) (fun p =>
    Real.sqrt (k.choose p.1 : ℝ) * ∑' r, (Real.sqrt ((p.1+r).choose r : ℝ) * b (p.1+r)) *
      (Real.sqrt ((p.2+r).choose r : ℝ) * b (p.2+r)))]
  apply Finset.sum_le_sum
  intro p _
  rw [wickTransport_norm]
  have hp : p.val.1 + p.val.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
  have hs := (areaEnclosureWickContraction_summable hb hBudget p.val.1 p.val.2).hasSum.mul_left
    (Real.sqrt ((p.val.1 + p.val.2).choose p.val.1 : ℝ))
  have hchoose : k.choose p.val.1 = (p.val.1 + p.val.2).choose p.val.1 :=
    congrArg (fun n => n.choose p.val.1) hp.symm
  rw [hchoose]
  exact tsum_of_norm_bounded hs fun r =>
    enclosureWickTerm_bound s c hl hq hf b hb _ _ r (hleft _ _) (hright _ _)

/-- The full-sector conclusion when the physical fourth-root column is
identified with the Wick column and the weighted-input split reads hold. -/
theorem enclosureWickFourth_of_sector_readback (F : Fock H hbar) (y : H.E)
    (s : Finset ι) (c : ι → ℂ) {l q f : ι → Amp}
    (hl : ∀ i ∈ s, Amplitude (l i)) (hq : ∀ i ∈ s, Amplitude (q i))
    (hf : ∀ i ∈ s, Amplitude (f i)) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hBudget : Summable fun n => (3 : ℝ)^n * b n^2)
    (hleft : ∀ u r, enclosureModeNorm (enclosureWickMixed u r s c l f) ≤ b (u+r))
    (hright : ∀ v r, enclosureModeNorm (enclosureWickMixed v r s c q f) ≤ b (v+r))
    (hread : ∀ k, sqRep (dm k) (fun p => F.wave k y p.1 p.2) =
      enclosureWickSectorColumn s c l q f k) :
    ‖y‖ ≤ ∑' n, (3 : ℝ)^n * b n^2 := by
  let d (k : ℕ) := normSector (F.wave k y)
  have hd (k : ℕ) : 0 ≤ d k := Real.sqrt_nonneg _
  have hNorm (k : ℕ) : d k ^ 2 = (sectorInner (F.wave k y) (F.wave k y)).re := by
    apply Real.sq_sqrt
    rw [← sector_integral_sq (F.valid k y)]
    exact integral_nonneg fun _ => sq_nonneg _
  have hSum : HasSum (fun k => d k^2) (‖y‖^2) := by
    simp_rw [hNorm]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] using Complex.hasSum_re (F.inner y y)
  have hSector (k : ℕ) : d k ≤ areaEnclosureWickSectorBound b k := by
    rw [show d k = enclosureModeNorm (F.wave k y) from (enclosureModeNorm_sector (F.valid k y)).symm,
      enclosureModeNorm_eq_sqRep (sector_memLp (F.valid k y)), hread k]
    exact enclosureWickSectorColumn_bound s c hl hq hf b hb hBudget hleft hright k
  have h := (areaEnclosureWickFourthCount hb hd hBudget hSector).2
  rw [hSum.tsum_eq, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end QG.Scalar.Laboratory

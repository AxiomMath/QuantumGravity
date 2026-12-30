import QG.Scalar.Scattering.LateTime.Waves.LateOpeningTest
import QG.Scalar.Scattering.Products.SingleOperator

/-! A regular approximate inverse on a fixed annulus. At each step
apply the single-particle return only to the residual leg. Its norm
contracts while its support stays on the original annulus. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Boson

theorem LateLeg.mono {g : Amp} {δ D E : ℝ} (h : LateLeg g δ D) (hle : D ≤ E) :
    LateLeg g δ E :=
  ⟨h.valid,fun i => ⟨fun q => ((h.regular i).1 q).trans hle,
    fun q r => ((h.regular i).2.1 q r).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),(h.regular i).2.2⟩⟩

private theorem lateInverse_add {g h : Amp} {δ D E : ℝ} (hg : LateLeg g δ D)
    (hh : LateLeg h δ E) : LateLeg (g+h) δ (D+E) := by
  refine ⟨amplitude_add hg.valid hh.valid, fun i =>
    ⟨fun q => (norm_add_le _ _).trans (add_le_add ((hg.regular i).1 q) ((hh.regular i).1 q)),
      fun q r => ?_, fun q hq => ?_⟩⟩
  · simp only [Pi.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hg.regular i).2.1 q r)
      ((hh.regular i).2.1 q r))
  · simp only [Pi.add_apply,(hg.regular i).2.2 q hq,(hh.regular i).2.2 q hq,add_zero]

private theorem lateInverse_sub {g h : Amp} {δ D E : ℝ} (hg : LateLeg g δ D)
    (hh : LateLeg h δ E) : LateLeg (g-h) δ (D+E) := by
  refine ⟨amplitude_sub hg.valid hh.valid, fun i =>
    ⟨fun q => (norm_sub_le _ _).trans (add_le_add ((hg.regular i).1 q) ((hh.regular i).1 q)),
      fun q r => ?_, fun q hq => ?_⟩⟩
  · simp only [Pi.sub_apply,sub_sub_sub_comm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((hg.regular i).2.1 q r)
      ((hh.regular i).2.1 q r))
  · simp only [Pi.sub_apply,(hg.regular i).2.2 q hq,(hh.regular i).2.2 q hq,sub_zero]

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

private theorem lateInverse_linear (z : Residues p f w) (j : MarkKind) {g u : Amp}
    (hg : Amplitude g) (hu : Amplitude u) :
    p.single (z.z j (g+u)) = p.single (z.z j g) + p.single (z.z j u) := by
  have h := (z.positive j g hg).1
  have h' := (z.positive j u hu).1
  have hsum : p.single (z.z j g + z.z j u) = p.single (z.z j g) + p.single (z.z j u) := by
    simpa only [one_smul] using single_linear p h h' 1
  rw [← hsum]
  exact (single_eq_iff p (z.positive j _ (amplitude_add hg hu)).1 (amplitude_add h h')).mpr
    (by simpa only [one_smul] using z.linear j g u hg hu 1)

/-- Given a regular approximate return and a contraction of the defect,
d corrections give a geometric error plus the sum of the return errors.
Only the residue itself is used linearly. -/
theorem late_inverse_iteration (z : Residues p f w) (j : MarkKind)
    {δ b A τ σ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hσ : σ ∈ Icc (0 : ℝ) (1/2))
    (hstep : ∀ {D : ℝ}, 0 ≤ D → ∀ {g : Amp}, LateLeg g δ D →
      (∀ q, g q ≠ 0 → ‖q‖ ∈ Icc δ b) →
      ∃ y : Amp, LateLeg y δ (A*D) ∧ (∀ q, y q ≠ 0 → ‖q‖ ∈ Icc δ b) ∧
        normAmp (g-y) ≤ σ*normAmp g ∧ ‖p.single (z.z j g) - p.single y‖ ≤ τ*normAmp g)
    (d : ℕ) {D : ℝ} (hD : 0 ≤ D) {a : Amp} (ha : LateLeg a δ D)
    (hb : ∀ q, a q ≠ 0 → ‖q‖ ∈ Icc δ b) :
    ∃ g : Amp, LateLeg g δ ((A+2)^(d+1)*D) ∧
      (∀ q, g q ≠ 0 → ‖q‖ ∈ Icc δ b) ∧ normAmp g ≤ 2*normAmp a ∧
      normAmp (a - z.z j g) ≤ (σ^(d+1) + (d+1:ℝ)*τ)*normAmp a := by
  have ha₀ : 0 ≤ normAmp a := Real.sqrt_nonneg _
  have hσ₀ := hσ.1
  induction d generalizing D a with
  | zero =>
    obtain ⟨y,hy,_,hdef,he⟩ := hstep hD ha hb
    refine ⟨a,ha.mono (by rw [pow_one]; nlinarith only [hD,mul_nonneg hA hD]),
      hb,by linarith,?_⟩
    rw [← single_norm p (amplitude_sub ha.valid hy.valid),single_sub p ha.valid hy.valid] at hdef
    have hz := (z.positive j a ha.valid).1
    rw [← single_norm p (amplitude_sub ha.valid hz),single_sub p ha.valid hz]
    rw [norm_sub_rev] at he
    exact (norm_sub_le_norm_sub_add_norm_sub _ (p.single y) _).trans
      ((add_le_add hdef he).trans_eq (by push_cast; ring))
  | succ d ih =>
    obtain ⟨y,hy,hyb,hdef,he⟩ := hstep hD ha hb
    have hsub := lateInverse_sub ha hy
    have hsb (q) (hq : (a-y) q ≠ 0) : ‖q‖ ∈ Icc δ b := by
      by_contra hout
      exact hq (by rw [Pi.sub_apply,not_ne_iff.mp (mt (hb q) hout),
        not_ne_iff.mp (mt (hyb q) hout),sub_zero])
    obtain ⟨u,hu,hub,huN,huE⟩ := ih (add_nonneg hD (mul_nonneg hA hD)) hsub hsb
      (Real.sqrt_nonneg _)
    have hp : 1 ≤ (A+2)^(d+1) := one_le_pow₀ (by linarith)
    refine ⟨a+u,(lateInverse_add ha hu).mono ?_,?_,?_,?_⟩
    · rw [pow_succ _ (d+1)]
      nlinarith only [mul_le_mul_of_nonneg_right hp hD]
    · intro q hq
      by_contra hout
      exact hq (by rw [Pi.add_apply,not_ne_iff.mp (mt (hb q) hout),
        not_ne_iff.mp (mt (hub q) hout),add_zero])
    · have hhalf := mul_le_mul_of_nonneg_right hσ.2 ha₀
      rw [← single_norm p (amplitude_add ha.valid hu.valid)]
      have hadd : p.single (a+u) = p.single a + p.single u := by
        simpa only [one_smul] using single_linear p ha.valid hu.valid 1
      rw [hadd]
      refine (norm_add_le _ _).trans ?_
      rw [single_norm p ha.valid,single_norm p hu.valid]
      linarith only [hhalf,huN,hdef]
    · have hz := (z.positive j _ (amplitude_add ha.valid hu.valid)).1
      have hzu := (z.positive j u hu.valid).1
      rw [← single_norm p (amplitude_sub ha.valid hz),single_sub p ha.valid hz,
        lateInverse_linear z j ha.valid hu.valid]
      rw [← single_norm p (amplitude_sub hsub.valid hzu),single_sub p hsub.valid hzu,
        single_sub p ha.valid hy.valid] at huE
      rw [show p.single a - (p.single (z.z j a) + p.single (z.z j u)) =
        (p.single a - p.single y - p.single (z.z j u)) +
          (p.single y - p.single (z.z j a)) by abel]
      rw [norm_sub_rev] at he
      refine (norm_add_le _ _).trans ((add_le_add huE he).trans ?_)
      have hsq : σ^(d+1)*normAmp (a-y) ≤ σ^(d+1)*(σ*normAmp a) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      have hsmall : normAmp (a-y) ≤ normAmp a :=
        hdef.trans (mul_le_of_le_one_left ha₀ (by linarith only [hσ.2]))
      have ht := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (d+1:ℝ)*τ)
      push_cast
      rw [pow_succ _ (d+1)]
      linarith only [hsq,ht]

end QG.Scalar.Scattering

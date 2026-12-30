import QG.Boson.WhiteSymbol.Scaling
import QG.Boson.WhiteSymbol.Symmetry

/-! A symmetric, component-resolved white symbol for the cutoff primitive. -/

noncomputable section
open MeasureTheory

namespace QG.Boson
open ScalarModel WhiteSymbol

private theorem spinTriple_average_apply (G : Shell 3 → Spins 3 → ℂ) (f : Amp)
    (a : Spins 3) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2) (fun k => average G k a) f f f p =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3),
        spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f p := by
  rw [spinTriple_diagonal (WhiteSymbol.average G) f a p]
  simp only [spinTriple_diagonal, WhiteSymbol.average, mul_assoc, Finset.sum_mul]

private theorem integral_diagonal_average (G : Shell 3 → Spins 3 → ℂ) (f : Amp)
    (hI : ∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f))
    (hR : ∀ (σ : Equiv.Perm (Fin 3)) (a : Spins 3),
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f)) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => average G k a) f f f p) =
      ∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p := by
  let I (G₀ : Shell 3 → Spins 3 → ℂ) (a : Spins 3) :=
    ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => G₀ k a) f f f p
  have h (a : Spins 3) : I (average G) a =
      (1 / 6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), I (rotate G σ) a := by
    unfold I
    simp_rw [spinTriple_average_apply]
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hR σ a]
  have hσ (σ : Equiv.Perm (Fin 3)) : (∑ a : Spins 3, I (rotate G σ) a) =
      ∑ a : Spins 3, I G a :=
    integral_spinSum_rotate G (fun _ => f) hI σ
  change ∑ a : Spins 3, I (average G) a = ∑ a : Spins 3, I G a
  simp_rw [h, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hσ]
  norm_num [Fintype.card_perm]
  ring

/-- The cutoff white cubic has measurable, simultaneously permutation-invariant
spin coefficients, bounded by the radial majorant on each leg. -/
theorem white_symbol (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ cut : ShearCut, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ a, Measurable (fun k => K k a)) ∧
      (∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a) ∧
      (∀ k a i, ‖K k a‖ ≤ C * shellMajorant cut.first (k i)) ∧
      ∀ f : Amp, Amplitude f → Integrable (cutDensity c cut (white c.hbar f)) ∧
        (∫ p, cutDensity c cut (white c.hbar f) p) = ∑ a : Spins 3,
          ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f f f p := by
  obtain ⟨T, C, hC, hMeas, hT⟩ := cubic_symbol c
  obtain ⟨D, hD, hdyadic⟩ := dyadic_bound
  obtain ⟨B, hB, hbound⟩ := scaledSymbol_bound c hC hD (fun k hk => (hT k hk).2) hdyadic
  refine ⟨B, hB, fun cut => ?_⟩
  let G := scaledSymbol c cut T
  let M := fun k => B * shellMajorant cut.first k
  have hG : ∀ a, Measurable (fun k => G k a) := measurable_scaledSymbol c cut hMeas
  have hGM : ∀ k a i, ‖G k a‖ ≤ M (k i) := hbound cut
  have hM : MemLp M 2 volume := (shellMajorant_mem cut.first).const_mul B
  refine ⟨average G, measurable_average hG, average_invariant G, average_bound hGM, fun f hf => ?_⟩
  have hI (a : Spins 3) :
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hM (fun k => hGM k a 1) hf hf hf
  have hR (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f) :=
    spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hM
      (fun k => rotate_bound hGM σ k a 1) hf hf hf
  have heq : cutDensity c cut (white c.hbar f) = fun p => ∑ a : Spins 3,
      spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p :=
    funext (cutDensity_scaledSymbol c cut (fun k hk => (hT k hk).1) f)
  rw [heq]
  refine ⟨integrable_finsetSum _ fun a _ => hI a, ?_⟩
  rw [integral_finsetSum _ fun a _ => hI a]
  exact (integral_diagonal_average G f hI hR).symm

/-- For an invariant symbol, simultaneously relabeling the three inputs
preserves the sum over spin integrals. -/
theorem sum_integral_spinTriple_permute (K : Shell 3 → Spins 3 → ℂ) (F : Fin 3 → Amp)
    (hK : ∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a)
    (hI : ∀ a : Spins 3, Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2)))
    (σ : Equiv.Perm (Fin 3)) :
    (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (F (σ 0)) (F (σ 1)) (F (σ 2)) p) =
      ∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2) p := by
  simpa only [Equiv.symm_symm, rotate, hK] using integral_spinSum_rotate K F hI σ.symm

end QG.Boson

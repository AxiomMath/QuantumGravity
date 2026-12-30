import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-! The fixed-block Fock normalization in the canonical moving frequency regions. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.ReserveFibre
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.MovingBlockSymmetrization

variable {n h l : ℕ}

/-- The travelling band, hard band outside the travelling band, and the
complement containing the filling and marker legs. -/
def movingBands (c : Constants) (a : ℝ) : Block → Set Space3
  | .travel => frequency c ⁻¹' Body.low a
  | .hard => frequency c ⁻¹' (Body.hardBand a \ Body.low a)
  | .filling => frequency c ⁻¹' (Body.low a ∪ Body.hardBand a)ᶜ

theorem movingBands_disjoint (c : Constants) (a : ℝ) :
    Pairwise fun i j => Disjoint (movingBands c a i) (movingBands c a j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro q hi hj
  cases i <;> cases j
  · exact hij rfl
  · exact hj.2 hi
  · exact hj (Or.inl hi)
  · exact hi.2 hj
  · exact hij rfl
  · exact hj (Or.inr hi.1)
  · exact hi (Or.inl hj)
  · exact hi (Or.inr hj.1)
  · exact hij rfl

/-- The canonical ordered read used by moving rows, in physical momentum
coordinates and restricted to the scalar hard string. -/
theorem assemble_moving_append {c : Constants} {a : ℝ}
    {g : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ}
    (hg : OrderedBlocks (movingBands c a) (orderedCoefficient g)) :
    ∀ᵐ p : Shell n × Shell h × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      (∀ i, frequency c (p.1 i) ∈ Body.low a) →
      (∀ i, frequency c (p.2.1 i) ∈ Body.hardBand a ∧
        frequency c (p.2.1 i) ∉ Body.low a) →
      (∀ i, frequency c (p.2.2 i) ∉ Body.low a ∪ Body.hardBand a) →
      ∀ t : Spins n, ∀ f : Spins l,
        (symmetrization n h l : ℂ) * assemble (orderedCoefficient g)
          (Fin.append p.1 (Fin.append p.2.1 p.2.2))
          (Fin.append t (Fin.append (fun _ => sc) f)) = g p t f := by
  filter_upwards [assemble_append (movingBands_disjoint c a) hg]
    with p hp ht hh hf t f
  exact (hp ht hh hf (t, (fun _ => sc), f)).trans (orderedCoefficient_append g p t f)

/-- The fixed-block wave is realized on the original Fock space, and its
ambient Hilbert norm is the ordered product norm. -/
theorem exists_moving_sector {c : Constants} (x : Realized c) {a : ℝ}
    {g : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ}
    (hg : OrderedBlocks (movingBands c a) (orderedCoefficient g)) :
    ∃ v : x.H.E,
      x.F.wave (n + (h + l)) v =ᵐ[volume] assemble (orderedCoefficient g) ∧
      (∀ m, m ≠ n + (h + l) → x.F.wave m v =ᵐ[volume] 0) ∧
      ‖v‖ ^ 2 = ∫ p : Shell n × Shell h × Shell l, ∑ t : Spins n, ∑ f : Spins l, ‖g p t f‖ ^ 2
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) := by
  obtain ⟨v, hv, hv₀⟩ := vacancyFock_singleSector x.F (assemble_valid hg)
  refine ⟨v, hv, hv₀, ?_⟩
  have hn := congrArg Complex.re (vacancyFock_pairing x.F hv hv hv₀)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hn
  simpa only [orderedCoefficient_append] using hn.trans
    (assemble_product_mass (movingBands_disjoint c a) hg)

end QG.Scalar.Binding.MovingBlockSymmetrization

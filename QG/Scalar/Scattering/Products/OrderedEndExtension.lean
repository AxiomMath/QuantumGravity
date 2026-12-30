import QG.Scalar.Scattering.Products.OrderedBound
import QG.Scalar.Scattering.Products.OrderedExtension
import QG.ScalarModel.Particle

/-! Extension of the divided ordered product columns to the canonical ends. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

/-- Uniform Gram bounds extend the normalized divided columns with a bound
independent of time for each occupation and sequence of marks. -/
theorem orderedEnds {c : Constants} {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} (z : Residues p f w)
    (d : ∀ n : ℕ, (Fin n → MarkKind) → ℝ → (Fin n → Amp) → x.H.E)
    (hb : ∀ n j, OrderedBound Finset.univ (d n j))
    (hd : ∀ n j t g, (∀ i, Amplitude (g i)) →
      Divided z j (fun i => freeFlight t (z.undo (j i) (g i))) (d n j t g)) :
    ∃ M : Ends z,
      (∀ n j t g, (∀ i, Amplitude (g i)) →
        M.C n j t (invariant c (productLabel g)) = d n j t g) ∧
      ∀ n j, ∃ B : ℝ, 0 ≤ B ∧
        ∀ t u, Ordered (cartesian c u) → ‖M.C n j t u‖ ≤ B * normSector (cartesian c u) := by
  classical
  choose B hB hGram using hb
  have hExtension (n : ℕ) (j : Fin n → MarkKind) (t : ℝ) :=
    orderedExtension (H := x.H) c (d n j t) (hB n j) fun k g a hg =>
      hGram n j t k g a hg
  choose C hProduct hBound using hExtension
  let M : Ends z :=
    { C := C
      normalized := fun n j t g hg => by
        rw [hProduct n j t g (fun i => (hg i).1)]
        exact hd n j t g (fun i => (hg i).1)
      extendsBy := fun n j t => ⟨B n j, hBound n j t⟩ }
  exact ⟨M, hProduct, fun n j => ⟨B n j, hB n j, fun t u hu => (hBound n j t u hu).1⟩⟩

/-- Transport the subset division along the field identification and apply
the canonical real factorial normalization. -/
theorem orderedDivided {c : Constants} {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} (z : Residues p f w)
    {n : ℕ} (j : Fin n → MarkKind) (g : Fin n → Amp)
    (a b : Finset (Fin n) → x.H.E) (o : x.H.E) (ho : x.J o = x.o)
    (ha : ∀ A, QG.Targets.Evaluates (markList z j g A) (x.J o) (x.J (a A)))
    (hb : ∀ A, ∑ U ∈ A.powerset, ⟪o, a U⟫_ℂ • b (A \ U) = a A) :
    Divided z j g ((Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b Finset.univ)) := by
  have hInner (U : Finset (Fin n)) : ⟪x.o, x.J (a U)⟫_ℂ = ⟪o, a U⟫_ℂ := by
    rw [← ho, x.J.inner_map_map]
  refine ⟨fun A => x.J (a A), fun A => x.J (b A), fun A => ⟨?_, ?_⟩, ?_⟩
  · rw [← ho]
    exact ha A
  · simpa only [map_sum, map_smul, hInner] using congrArg (fun v => x.J v) (hb A)
  · exact smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr (by positivity)) _

end QG.Scalar.Scattering

import QG.Scalar.Scattering.LateTime.Waves.LateOpeningTest
import QG.Scalar.Scattering.LateTime.Angles.LateCutProduct
import QG.Scalar.Scattering.Products.ResidueUndo

/-! A quantitative form of the independent-field approximation at both
ends. Put the regular amplitude inside the physical residue so the
inverse cancels before estimating any kernel. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {T : Op x.H} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}

/-- On regular incident legs the terms joining different labels in the
ordered Wick recursion are small at a fixed polynomial time threshold. -/
theorem OrderedColumns.late_wick_product (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {δ D ε t : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * ε^24 →
      ∀ (j : Fin n → MarkKind) (g : Fin n → Amp),
      (∀ i, LateLeg (g i) δ D) → (∀ i, normAmp (g i) ≤ K) →
      ‖x.J.symm (M.C n j t (invariant c (productLabel (fun i => z.z (j i) (g i))))) -
        fieldNormalized (x := x) S 2 (fun i => cutMark (lateShear c) S B (j i) (g i)) t‖ ≤
          C/δ^15*D*ε := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  obtain ⟨P,hP,hCut⟩ := hm.late_cut_product hT B hx n K hK
  obtain ⟨L,hL,hTest⟩ := late_opening_test p hT hF (lateShear_spec c).2.1
  refine ⟨P*L,by positivity,?_⟩
  intro δ D ε t hδ hD hε ht j g hg hNorm
  let a := fun i => z.z (j i) (g i)
  let b := fun i => z.undo (j i) (a i)
  have ha (i) : Amplitude (a i) := (z.positive _ _ (hg i).valid).1
  have hb (i) : Amplitude (b i) := (z.positive _ _ (ha i)).2.1
  have he (i) : b i =ᵐ[volume] g i := undo_left z _ (hg i).valid
  have hs (i) : p.single (b i) = p.single (g i) :=
    (single_eq_iff p (hb i) (hg i).valid).mpr (he i)
  have hN (i) : normAmp (b i) ≤ K := by
    rw [← single_norm p (hb i), hs i, single_norm p (hg i).valid]
    exact hNorm i
  have hMark (i) : markComplex (j i) (orderedShift S) (b i) =
      markComplex (j i) (orderedShift S) (g i) := by
    obtain ⟨U,_,hU,_⟩ := exists_orderedShift p S hF (j i)
    rw [← hU _ (hb i), ← hU _ (hg i).valid, hs i]
  have hInput : fieldInput z S B j a = fun i => cutMark (lateShear c) S B (j i) (g i) := by
    funext i
    exact cutMark_congr _ _ _ _ _ _ (hb i) (hg i).valid (he i)
  have hε' := hε.1
  have hδ' := hδ.1
  rw [← x.J.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, ← hInput]
  refine (hCut j a ha hN t (L/δ^15*D*ε) (by positivity) ?_).trans_eq (by ring)
  intro i u v hu hv
  dsimp only [b] at hMark
  rw [hMark i]
  exact hTest hδ hD hε ht (j i) (hg i) u v hu hv

end QG.Scalar.Scattering

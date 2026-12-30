import QG.Approximation.Regulators.BandPowers

/-! Volume I, finite matrices. Realize given orthonormal lines on the full space. The complement carries energy zero and the identity flight. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral Recognition

variable {H : Hilbert} {ι : Type} [Fintype ι] {v : ι → H.E} {d : ι → ℝ}

def lineSum (v : ι → H.E) (a : ι → ℂ) (x : H.E) := ∑ i, (a i * ⟪v i,x⟫_ℂ) • v i

theorem lineSum_apply (hv : Orthonormal ℂ v) (a : ι → ℂ) (j : ι) :
    lineSum v a (v j) = a j • v j := by
  classical
  simp [lineSum,orthonormal_iff_ite.mp hv]

theorem lineSum_coeff (hv : Orthonormal ℂ v) (a : ι → ℂ) (x : H.E) (j : ι) :
    ⟪v j,lineSum v a x⟫_ℂ = a j * ⟪v j,x⟫_ℂ := by
  classical
  simp [lineSum,orthonormal_iff_ite.mp hv]

theorem lineSum_perp (a : ι → ℂ) (x : H.E) {y : H.E} (h : ∀ i, ⟪v i,y⟫_ℂ = 0) :
    ⟪y,lineSum v a x⟫_ℂ = 0 := by
  simp [lineSum,fun i => inner_eq_zero_symm.mp (h i)]

structure LineLaw (v : ι → H.E) (d : ι → ℝ) (E : Spectrum H) : Prop where
  positive : E.nonnegative
  energy : ∀ x, Graph E.operator x (lineSum v (fun i => d i) x)
  time : ∀ ζ x, flight E ζ x = x + lineSum v (fun i => heatFactor ζ (d i) - 1) x

theorem line_law (hv : Orthonormal ℂ v) (hd : ∀ i, 0 ≤ d i) :
    ∃ E : Spectrum H, LineLaw v d E := by
  let X := {y : H.E // ∀ i, ⟪v i,y⟫_ℂ = 0}
  let u : ι ⊕ X → H.E := Sum.elim v Subtype.val
  let a : ι ⊕ X → ℝ := Sum.elim d (fun _ => 0)
  have ht : Total u := by
    rw [totalSpan]
    intro x
    apply subset_closure
    have h : x - lineSum v 1 x ∈ Submodule.span ℂ (Set.range u) := by
      apply Submodule.subset_span
      refine ⟨.inr ⟨_,fun i => ?_⟩,rfl⟩
      rw [inner_sub_right,lineSum_coeff hv,Pi.one_apply,one_mul,sub_self]
    exact (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (f := u) (.inl i)))))).mp h
  have ho : ∀ i j, a i ≠ a j → ⟪u i,u j⟫_ℂ = 0 := by
    rintro (i|x) (j|y) h
    · exact hv.2 (ne_of_apply_ne d h)
    · exact y.property i
    · exact inner_eq_zero_symm.mp (x.property j)
    exact (h rfl).elim
  obtain ⟨E,hE⟩ := diagonalSpectral u a ht ho
  have he : Diagonal E u a := hE
  have hpos : ∀ i, 0 ≤ a i := by rintro (i|x); exact hd i; exact le_rfl
  refine ⟨E,he.nonnegative ht hpos,fun x => ?_,fun ζ x => ?_⟩
  · apply (he.graph ht freqMeas _ _).mpr
    rintro (i|y)
    · exact lineSum_coeff hv _ x i
    change ⟪y.val,_⟫_ℂ = (↑(0:ℝ) : ℂ) * _
    rw [lineSum_perp _ _ y.property,Complex.ofReal_zero,zero_mul]
  apply eqByTotal ht
  change ∀ i, ⟪u i,E.bounded (heatFactor ζ) x⟫_ℂ = _
  intro i
  rw [he.boundedCoeff (heat_borel ζ),inner_add_right]
  cases i with
  | inl i =>
    change heatFactor ζ (d i) * ⟪v i,x⟫_ℂ = ⟪v i,x⟫_ℂ + ⟪v i,lineSum v _ x⟫_ℂ
    rw [lineSum_coeff hv]
    ring
  | inr y =>
    change heatFactor ζ 0 * ⟪y.val,x⟫_ℂ = ⟪y.val,x⟫_ℂ + ⟪y.val,lineSum v _ x⟫_ℂ
    rw [lineSum_perp _ _ y.property]
    simp [heatFactor]

end QG.Approximation

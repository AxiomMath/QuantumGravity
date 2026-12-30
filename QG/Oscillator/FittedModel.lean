import QG.Oscillator.MatrixFit

/-! Realize both sides of the comparison as oscillators on the prescribed resolution. The
same energy origins and true vacuum occur in the product estimates. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {g s r w h J : ℕ} {hbar c B L a G κ δ R ε b₀ : ℝ}
    {d : Occupation (g+s) → ℝ} {T V K : Entries (g+s)}
    {v : H.E} {A F : Spectrum H} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}

theorem SectionControl.displacement
    (hs : SectionControl r w h c B L T V d) (hA : MatrixLaw (occupationBasis hh U) T A)
    (hd : WeightControl r a L G d) (hl : 0 ≤ L) (h₁ : 1 ≤ h) (D : Resolution g s)
    (z : Label) (x : H.E) (hx : x ∈ A.operator.domain) : disp hh D U z x ∈ A.operator.domain := by
  rw [hs.domain hA h₁] at hx ⊢
  obtain ⟨y,hy⟩ := graphExists.mp hx
  obtain ⟨_,_,hdp⟩ := field_displacement_bound hh U
    (‖D.project z.1‖ + ‖D.project z.2‖) L 1 (by positivity) hl zero_le_one
  obtain ⟨_,hg,_⟩ := hdp D d hd.one hd.steps hd.cofinite z le_rfl x y hy
  exact hg.choose

structure MatrixModel (hh : 0 < hbar) (D : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (A : Spectrum H) (κ : ℝ) (v : H.E) (O : ScalarModel.Oscillator H hbar g s) : Prop where
  axes : O.B = D
  coord : O.coord = U
  raw : O.raw = A.operator
  energy : O.dyn.energy = addSpectrum A (-κ)
  bottom : O.bottom = κ
  vacuum : O.dyn.S.vacuum = v
  simple : O.dyn.simple
  displacement : ∀ z, O.dyn.S.act (.disp z) = disp hh D U z
  field : O.dyn.field = fields hh D U
  compact : IsCompactOperator (resolvent O)

theorem SectionControl.model (hs : SectionControl r w h c B L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hg : TrueGround A v κ δ)
    (hd : WeightControl r a L G d) (hl : 0 ≤ L) (h₁ : 1 ≤ h) (D : Resolution g s) :
    ∃ O, MatrixModel hh D U A κ v O := by
  let O := install hh D U (addSpectrum A (-κ)) hg.minimum.positive v hg.unit A.operator κ
    (A.real id measurable_id) hg.minimum.lower hg.eigen hg.minimum.shifted
    (fun z => hs.displacement hA hd hl h₁ D z v hg.eigen.choose)
  exact ⟨O,rfl,rfl,rfl,rfl,rfl,rfl,fun x hx => ⟨_,hg.simple hx⟩,
    fun _ => rfl,rfl,oscillatorCompact O (inverseAtI A) hA.compact⟩

variable {σ : Fin (g+s) → ℂ} {C : GraphConstants r} {f : Occupation (g+s) → ℂ}
    {P M : PhasePoly (g+s)}

theorem MatrixFit.models (hm : MatrixFit hh U σ J r h a R ε C d b₀ κ K f P M F A)
    (h₁ : 1 ≤ h) (D : Resolution g s) :
    ∃ W O, MatrixModel hh D U F κ (bandVector (occupationBasis hh U) r f) W ∧
      MatrixModel hh D U A κ (bandVector (occupationBasis hh U) r f) O := by
  obtain ⟨W,hW⟩ := hm.referenceSections.model hm.referenceLaw hm.referenceGround
    (hm.weight.base hm.baseSteps) C.steps.le h₁ D
  obtain ⟨O,hO⟩ := hm.sections.model hm.law hm.ground hm.weight C.steps.le h₁ D
  exact ⟨W,O,hW,hO⟩

end QG.Oscillator

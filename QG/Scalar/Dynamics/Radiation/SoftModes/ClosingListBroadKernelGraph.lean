import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtract

/-! The translated quadratic kernel on the full laboratory energy domain. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private idealColour_overlap_ne from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslate

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem broad_kernel_conjugate_symbol {H : Hilbert} (S : Sectors H) {E : PartialOp H}
    {Q : E.domain →ₗ[ℂ] H.E} {F : Amp → Amp → ℂ}
    (hSym : ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ hd : S.expVec b ∈ E.domain,
      ⟪S.expVec a, Q ⟨S.expVec b, hd⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ = F a b)
    {U a b : Amp} (hU : Amplitude U) (ha : Amplitude a) (hb : Amplitude b)
    (hd : S.displacement U (S.expVec b) ∈ E.domain) :
    ⟪S.expVec a, (S.displacement U).symm (Q ⟨S.displacement U (S.expVec b), hd⟩)⟫_ℂ =
      F (a + U) (b + U) * ⟪S.expVec a, S.expVec b⟫_ℂ := by
  let D := S.displacement U
  let p (f : Amp) := shiftCoeff U f
  have hp : p b ≠ 0 := Complex.exp_ne_zero _
  have hD (f : Amp) (hf : Amplitude f) : D (S.expVec f) = p f • S.expVec (f + U) := by
    simpa only [D, p, add_comm U f] using S.ordinary hU hf
  have hShift : S.expVec (b + U) ∈ E.domain := by
    have h := E.domain.smul_mem (p b)⁻¹ hd
    change (p b)⁻¹ • D (S.expVec b) ∈ E.domain at h
    rwa [hD b hb, smul_smul, inv_mul_cancel₀ hp, one_smul] at h
  have hKet : (⟨D (S.expVec b), hd⟩ : E.domain) =
      p b • (⟨S.expVec (b + U), hShift⟩ : E.domain) :=
    Subtype.ext (hD b hb)
  have hOverlap : (conj (p a) * p b) * ⟪S.expVec (a + U), S.expVec (b + U)⟫_ℂ =
      ⟪S.expVec a, S.expVec b⟫_ℂ := by
    have h := D.inner_map_map (S.expVec a) (S.expVec b)
    rwa [hD a ha, hD b hb, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have haU := amplitude_add ha hU
  have hbU := amplitude_add hb hU
  have hMat := (div_eq_iff (idealColour_overlap_ne S haU hbU)).mp (hSym haU hbU hShift)
  change ⟪S.expVec a, D.symm (Q ⟨D (S.expVec b), hd⟩)⟫_ℂ = _
  rw [← D.inner_map_map, D.apply_symm_apply, hD a ha, hKet, map_smul,
    inner_smul_left, inner_smul_right, hMat, ← hOverlap]
  ring

/-- An affine change of the coherent symbol gives the Stone graph and
its scalar shift on the laboratory energy domain. -/
theorem broad_kernel_graph {H : Hilbert} (S : Sectors H) (c : Constants)
    {Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} (hQ : IdealColourGraphBound S c Q)
    {F : Amp → Amp → ℂ}
    (hSym : ∀ {a b : Amp}, Amplitude a → Amplitude b →
      ∀ hd : S.expVec b ∈ (idealColourEnergyPower S c).domain,
      ⟪S.expVec a, Q ⟨S.expVec b, hd⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ = F a b)
    {U g : Amp} (hU : Amplitude U) (hw : Amplitude (weightAmp (softConcentrationWeight c 255) U))
    (hg : Amplitude g)
    (hF : ∀ {a b : Amp}, Amplitude a → Amplitude b →
      F (a + U) (b + U) - F a b =
        (-Complex.I) * (pairAmp a g - pairAmp g b) + ((pairAmp U g).im : ℂ))
    {A : Spectrum H} (hA : Stone A (fun t => S.displacement (t • g)))
    (v z : (idealColourEnergyPower S c).domain) (hz : z.1 = S.displacement U v.1) :
    ∃ y, Graph A.operator v.1 y ∧
      Q z = S.displacement U (Q v + y + (pairAmp U g).im • v.1) := by
  let P := idealColourEnergyPower S c
  let T := idealColourConjugated S c Q hU hw 1
  let r := (pairAmp U g).im
  let Y := T - Q - (r : ℂ) • P.domain.subtype
  have hId : IdealColourGraphBound S c P.domain.subtype :=
    ⟨1, zero_le_one, fun w => by simpa only [Submodule.subtype_apply, one_mul] using
      (le_add_of_nonneg_right (norm_nonneg (P w)) : ‖(w : H.E)‖ ≤ _)⟩
  have hY : IdealColourGraphBound S c Y :=
    ((idealColourConjugated_graphBound S c hQ hU hw 1).sub hQ).sub (hId.smul _)
  have hClosed : IsClosed (A.operator.graph : Set (H.E × H.E)) :=
    (show IsSelfAdjoint A.operator from A.real id measurable_id).isClosed
  have hy : Graph A.operator v.1 (Y v) := by
    apply graphMem.mpr (idealColour_mem_closed_graph S c hY A.operator.graph hClosed ?_ v)
    intro b₀ _ hd
    let b := amplitude c.hbar b₀
    let w : P.domain := ⟨S.expVec b, hd⟩
    have hb := amplitude_valid c.quantum b₀
    obtain ⟨y, hy, _⟩ := ordinary_graph S hg hb hA
    have hMatch : Y w = y := by
      apply idealColour_eq_of_coherent_matrix S
      intro a ha
      have hOverlap := idealColour_overlap_ne S ha hb
      have hDisp := ((idealColourDisplacement_graph S c hU hw 1).choose_spec.2 w).choose
      have hConj : ⟪S.expVec a, T w⟫_ℂ = F (a + U) (b + U) * ⟪S.expVec a, S.expVec b⟫_ℂ := by
        have h := broad_kernel_conjugate_symbol S hSym (line_valid hU 1) ha hb hDisp
        rw [← idealColourConjugated_apply S c Q hU hw 1 w hDisp] at h
        simpa only [T, one_smul] using h
      have hMat := (div_eq_iff hOverlap).mp (hSym ha hb hd)
      have hStone := idealColourStone_symbol S c hg ha hb hA hy
      have hScale : (((-1 / c.hbar : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (div_ne_zero (by norm_num) c.quantum.ne'))
      rw [idealColourStoneSymbol, ← Complex.coe_smul, inner_smul_right, mul_div_assoc,
        mul_assoc] at hStone
      have hStoneMat := (div_eq_iff hOverlap).mp (mul_left_cancel₀ hScale hStone)
      change ⟪S.expVec a, T w - Q w - (r : ℂ) • S.expVec b⟫_ℂ = _
      rw [inner_sub_right, inner_sub_right, inner_smul_right, hConj, hMat, hStoneMat,
        ← sub_mul, ← sub_mul, hF ha hb, add_sub_cancel_right]
    rw [← hMatch] at hy
    exact graphMem.mp hy
  refine ⟨Y v, hy, ?_⟩
  have hvShift : S.displacement ((1 : ℝ) • U) v.1 ∈ P.domain := by
    simpa only [one_smul, ← hz] using z.property
  have hConj := idealColourConjugated_apply S c Q hU hw 1 v hvShift
  have hZ : (⟨_, hvShift⟩ : P.domain) = z :=
    Subtype.ext (by simpa only [one_smul] using hz.symm)
  rw [hZ] at hConj
  have hRecover : Q v + Y v + r • v.1 = T v := by
    rw [← Complex.coe_smul]
    change Q v + (T v - Q v - (r : ℂ) • v.1) + (r : ℂ) • v.1 = T v
    abel
  rw [hRecover, hConj, one_smul, LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Dynamics.Radiation

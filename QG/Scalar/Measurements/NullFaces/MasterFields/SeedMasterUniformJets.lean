import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential

/-! Uniform areal derivatives of the signed high polar coefficients. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem seedMasterUniformJets_slice {Ω : Set (ℝ × QuotientPoint)} (hΩ : IsOpen Ω)
    {F : (ℝ × QuotientPoint) → Block2} (hF : ContDiffOn ℝ ∞ F Ω) (n : ℕ)
    {t : ℝ} {p : QuotientPoint} (hp : (t,p) ∈ Ω) :
    iteratedFDeriv ℝ n (fun q => F (t,q)) p =
      (iteratedFDeriv ℝ n F (t,p)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ QuotientPoint) := by
  let v : ℝ × QuotientPoint := (t,0)
  let L := ContinuousLinearMap.inr ℝ ℝ QuotientPoint
  let U := (fun q => v + q) ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage (continuous_const.add continuous_id)
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hLp : L p ∈ U := by simpa [L, U, v] using hp
  have hTrans : ContDiffOn ℝ ∞ (fun q => F (v + q)) U :=
    hF.comp (contDiffOn_const.add contDiffOn_id) (fun _ hq => hq)
  have hEq : (fun q => F (t,q)) = (fun q => F (v + q)) ∘ L := by
    funext q
    simp [L, v]
  rw [hEq, ← iteratedFDerivWithin_of_isOpen n hV (show p ∈ L ⁻¹' U from hLp),
    L.iteratedFDerivWithin_comp_right hTrans hU.uniqueDiffOn hV.uniqueDiffOn hLp (by simp),
    iteratedFDerivWithin_of_isOpen n hU hLp, iteratedFDeriv_comp_add_left]
  simp [L, v]

private theorem seedMasterUniformJets_slice_bound {Ω K : Set (ℝ × QuotientPoint)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hSub : K ⊆ Ω)
    {F : (ℝ × QuotientPoint) → Block2} (hF : ContDiffOn ℝ ∞ F Ω) (n : ℕ) :
    ∃ C : ℝ, ∀ q ∈ K, ‖(iteratedFDeriv ℝ n F q).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ QuotientPoint)‖ ≤ C := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Block2)
    (fun _ : Fin n => ContinuousLinearMap.inr ℝ ℝ QuotientPoint)
  have hDeriv : ContinuousOn (iteratedFDeriv ℝ n F) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv hF hΩ (by simp)
  exact hK.exists_bound_of_continuousOn ((L.continuous.comp_continuousOn hDeriv).mono hSub)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- On any compact subset of the nonnegative-radius chart, the fixed-order areal
derivatives have the uniform bounds of `sp:III:char-uniwave`. -/
theorem SeedDiamondRawInputs.seedMaster_uniformJets
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {K : Set QuotientPoint} (hK : IsCompact K) (hSub : K ⊆ P.U ×ˢ (P.S ∩ Ici 0)) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ a ≥ (6 : ℝ), ∀ p ∈ K, 0 < p.2 →
      ‖iteratedFDeriv ℝ n (seedMasterPolarConnection P a) p‖ ≤ C/a ∧
      ‖iteratedFDeriv ℝ n (fun q => seedMasterPolarPotential P a q +
        (a*P.fields.k q/q.2^2) • (1 : Block2)) p‖ ≤ C := by
  obtain ⟨Ω,hΩ,hΩSub,A,Z,hA,hZ,hEq⟩ := P.seedMaster_highPotentials hχ hz
  let J := Icc 0 (1/6 : ℝ) ×ˢ K
  have hJ : IsCompact J := isCompact_Icc.prod hK
  have hJSub : J ⊆ Ω := fun _ q => hΩSub ⟨q.1, hSub q.2⟩
  obtain ⟨CA,hCA⟩ := seedMasterUniformJets_slice_bound hΩ hJ hJSub hA n
  obtain ⟨CZ,hCZ⟩ := seedMasterUniformJets_slice_bound hΩ hJ hJSub hZ n
  let C := max 1 (max CA CZ)
  have hCAle : CA ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCZle : CZ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro a ha p hp hr
  have ha₀ : 0 < a := by linarith
  have hInv : a⁻¹ ∈ Icc 0 (1/6 : ℝ) := by
    refine ⟨inv_nonneg.mpr ha₀.le,?_⟩
    simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha
  have hIn : (a⁻¹,p) ∈ J := ⟨hInv,hp⟩
  have hInΩ := hJSub hIn
  have hpChart := hSub hp
  have hpPatch : p ∈ (P.realize hχ hz).patch := ⟨hpChart.1,hpChart.2.1,hr⟩
  have hPatchOpen : IsOpen (P.realize hχ hz).patch := P.open_u.prod (P.open_s.inter isOpen_Ioi)
  have hNear := hPatchOpen.eventually_mem hpPatch
  have hAEq : seedMasterPolarConnection P a =ᶠ[𝓝 p] fun q => a⁻¹ • A (a⁻¹,q) :=
    hNear.mono fun q hq => (hEq a ha q hq).1
  have hZEq : (fun q => seedMasterPolarPotential P a q + (a*P.fields.k q/q.2^2) • (1 : Block2))
      =ᶠ[𝓝 p] fun q => Z (a⁻¹,q) := hNear.mono fun q hq => (hEq a ha q hq).2
  have hASlice : ContDiffAt ℝ n (fun q => A (a⁻¹,q)) p :=
    ((hA.contDiffAt (hΩ.mem_nhds hInΩ)).of_le (by simp)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  constructor
  · rw [(hAEq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' hASlice,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha₀.le), div_eq_inv_mul,
      seedMasterUniformJets_slice hΩ hA n hInΩ]
    exact mul_le_mul_of_nonneg_left ((hCA (a⁻¹,p) hIn).trans hCAle) (inv_nonneg.mpr ha₀.le)
  · rw [(hZEq.iteratedFDeriv ℝ n).eq_of_nhds, seedMasterUniformJets_slice hΩ hZ n hInΩ]
    exact (hCZ (a⁻¹,p) hIn).trans hCZle

end QG.Scalar.Laboratory

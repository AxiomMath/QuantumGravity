import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellAverage

/-! Finite sums of normalized uncut contacts on the two colour lists. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

open private countAverage_integrable countConjugation from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

set_option maxHeartbeats 1000000 in
/-- The normalized uncut upward block determined by the original Fock
contact. The translation integral is divided by the complete `(2π)^3`. -/
theorem relativeEntry_wickShellContact_exists {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m : ℕ) {d : ℕ} (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hMeas : ∀ i a, Measurable fun q => e i q a) {M : ℝ} (hSup : ∀ i q a, ‖e i q a‖ ≤ M)
    (i j k : Fin d) : ∃ B, RelativeEntryWickShellRealizes S m (e i) (e j) (e k) B := by
  let T := relativeEntry_wickOccupationColumns S e he ho
  obtain ⟨B, _, hB⟩ := relativeEntry_countPhysical_block S hh T m j (fun _ => 1)
    (fun _ => by norm_num) (m+1) m (he i) (he k)
    (fun a => ae_of_all _ fun q => hSup i q a) (fun a => ae_of_all _ fun q => hSup k q a)
  let C : ℂ := ((2 * Real.pi)^3 : ℝ)
  refine ⟨C⁻¹ • B, fun u v => ?_⟩
  rw [smul_apply, inner_smul_right, ← div_eq_inv_mul, hB u v]
  simp_rw [ContinuousLinearMap.adjoint_inner_right]
  rw [relativeEntry_wickOccupation_physicalPlane S hh e he ho hMeas hSup m m le_rfl i j k u v]
  exact (integral_prod _ (relativeEntry_wickShellKernel_integrable S m (he i) (he j) (he k)
    (hMeas i) (hMeas j) (hSup i) (hSup k) u v)).symm

private theorem wickShell_average_linear {H : Hilbert} (A : Spectrum H) (w : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) : ∃ L : Op H →ₗ[ℂ] Op H,
    ∀ B, L B = relativeEntry_countAverage A w B hψ := by
  refine ⟨{toFun := fun B => relativeEntry_countAverage A w B hψ, map_add' := ?_, map_smul' := ?_},
    fun _ => rfl⟩
  · intro B D
    ext v
    simp only [relativeEntry_countAverage_apply, add_apply, map_add, smul_add]
    exact integral_add (countAverage_integrable A w B hψ v) (countAverage_integrable A w D hψ v)
  · intro c B
    ext v
    simp only [relativeEntry_countAverage_apply, smul_apply, map_smul,
      RingHom.id_apply, smul_comm (ψ _) c, integral_smul]

private theorem wickShell_average_adjoint {H : Hilbert} (A : Spectrum H) (w : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hReal : ∀ᵐ t, conj (ψ t) = ψ t) (B : Op H) :
    relativeEntry_countAverage A w B.adjoint hψ = (relativeEntry_countAverage A w B hψ).adjoint := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (relativeEntry_countAverage A w B hψ u) v,
    relativeEntry_countAverage_apply, relativeEntry_countAverage_apply]
  change ⟪u, ∫ t, ψ t • countConjugation A w B.adjoint v t⟫_ℂ =
    conj ⟪v, ∫ t, ψ t • countConjugation A w B u t⟫_ℂ
  rw [← integral_inner (countAverage_integrable A w B.adjoint hψ v),
    ← integral_inner (countAverage_integrable A w B hψ u), ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hReal] with t ht
  simp only [countConjugation, inner_smul_right, map_mul, ht]
  congr 1
  change ⟪u, A.bounded (wave (t/w)) (B.adjoint (A.bounded (wave (-t/w)) v))⟫_ℂ =
    conj ⟪v, A.bounded (wave (t/w)) (B (A.bounded (wave (-t/w)) u))⟫_ℂ
  have hAdj : (A.bounded (wave (t/w))).adjoint = A.bounded (wave (-t/w)) := by
    rw [boundedAdj A (waveBB (t/w)), ← waveNeg, neg_div]
  rw [← ContinuousLinearMap.adjoint_inner_left (A.bounded _), hAdj,
    ← ContinuousLinearMap.adjoint_inner_left (A.bounded (wave (t/w)))
      (B (A.bounded (wave (-t/w)) u)) v, hAdj,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- The finite sum on a prescribed shell uses the physical adjoint for
each reversed term. Its matrix element is the finite sum of the exact
plane contacts and their conjugate reversals. -/
theorem relativeEntry_wickShell_finiteSum {H : Hilbert} (S : Sectors H) (m : ℕ)
    {τ : Type*} (indices : Finset τ) (f g h : τ → Amp) (B : τ → Op H) (c : τ → ℂ)
    (hB : ∀ i ∈ indices, RelativeEntryWickShellRealizes S m (f i) (g i) (h i) (B i))
    (u v : H.E) :
    let K (i : τ) (x y : H.E) := ∫ p,
      relativeEntry_wickShellKernel (f i) (g i) (h i) (S.wave (2+m) x) (S.wave (1+m) y) p
        ∂relativeEntry_wickShellMeasure m
    ⟪u, (∑ i ∈ indices, (c i • B i + (c i • B i).adjoint)) v⟫_ℂ =
      ∑ i ∈ indices, (c i * K i u v + conj (c i * K i v u)) := by
  intro K
  simp only [sum_apply, inner_sum, add_apply, inner_add_right, smul_apply,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← inner_conj_symm (c i • B i u) v, inner_smul_right,
    hB i hi u v, hB i hi v u]

/-- A real averaging weight fixes the finite sum of upward terms and
adjoints whenever each individual upward term is fixed. -/
theorem relativeEntry_wickShell_finiteAverage_fixed {H : Hilbert} (A : Spectrum H) (w : ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hReal : ∀ᵐ t, conj (ψ t) = ψ t)
    {ι : Type*} (indices : Finset ι) (B : ι → Op H) (c : ι → ℂ)
    (hB : ∀ i ∈ indices, relativeEntry_countAverage A w (B i) hψ = B i) :
    let T := ∑ i ∈ indices, (c i • B i + (c i • B i).adjoint)
    relativeEntry_countAverage A w T hψ = T := by
  intro T
  obtain ⟨L, hL⟩ := wickShell_average_linear A w hψ
  rw [← hL, show T = ∑ i ∈ indices, (c i • B i + (c i • B i).adjoint) from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add, map_smul, hL, hB i hi, hL, wickShell_average_adjoint A w hψ hReal,
    ← hL, map_smul, hL, hB i hi]

/-- Shellwise average first by physical energy and then by the physical
sum of squared one-leg energies. The colour filter leaves that order
unchanged and allows different widths for different shells. -/
theorem relativeEntry_wickShell_twoColours_fixed {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    {σ : Type*} (shells : Finset σ) (colour : σ → Fin 2) (c : Fin 2)
    (wE wSq : σ → ℝ) (B : σ → Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hE : ∀ r ∈ shells, relativeEntry_countAverage (S.fock hbar).energy (wE r) (B r) hψ = B r)
    (hSq : ∀ r ∈ shells, relativeEntry_countAverage ((relativeEntry_countSquareEnergy hbar).spectral S)
      (wSq r) (B r) hψ = B r) :
    (∑ r ∈ shells.filter (fun r => colour r = c),
      relativeEntry_countOrderedAverages (S.fock hbar).energy
        ((relativeEntry_countSquareEnergy hbar).spectral S) (wE r) (wSq r) (B r) hψ) =
      ∑ r ∈ shells.filter (fun r => colour r = c), B r := by
  apply Finset.sum_congr rfl
  intro r hr
  have h := (Finset.mem_filter.mp hr).1
  rw [relativeEntry_countOrderedAverages, hE r h, hSq r h]

end QG.Scalar.Fields

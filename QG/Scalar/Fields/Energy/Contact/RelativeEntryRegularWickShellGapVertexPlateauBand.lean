import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauCoefficient
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationContact

/-! The active cube modes stay in a fixed enlargement of the physical shell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

open private wickVertexCubeFamily_cell_subset
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation
open private wickVertex_maxNorm_compare
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeList
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem wickVertexRing_norm {t : ℝ} (ht : 0 ≤ t) {k : Space3}
    (hk : k ∈ wickVertexHalfOpenRing t) : t ≤ ‖k‖ ∧ ‖k‖ ≤ 6*t := by
  obtain ⟨a, ha⟩ := hk.2
  constructor
  · apply le_trans _ (PiLp.norm_apply_le k a)
    rw [Real.norm_eq_abs]
    rcases ha with ha | ha
    · exact (le_neg.mpr ha.le).trans (neg_le_abs _)
    · exact ha.trans (le_abs_self _)
  · have hi : ‖k.ofLp‖ ≤ 2*t := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(hk.1 a).1, (hk.1 a).2.le⟩
    linarith [(wickVertex_maxNorm_compare k).2]

/-- Any cube meeting the true shell is contained in one enlarged annulus
with fixed constants, independently of the subdivision and shell radius. -/
theorem wickVertexPlateauPhysical_enlargedBand {N : ℕ} (hN : 0 < N)
    {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (d : ℤ) (i : {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    {p : Space3} (hp : p ∈ wickVertexHalfOpenCube ((2 : ℝ)^d * (1 / (N : ℝ))) i.val)
    (hAnn : ‖p‖ ∈ Icc (1 / (4*s*ℓ)) s⁻¹) :
    wickVertexHalfOpenCube ((2 : ℝ)^d * (1 / (N : ℝ))) i.val ⊆
      {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)} := by
  intro k hk
  have hpRing := wickVertexRing_norm (by positivity) (wickVertexCubeFamily_cell_subset hN d i hp)
  have hkRing := wickVertexRing_norm (by positivity) (wickVertexCubeFamily_cell_subset hN d i hk)
  have h₀ : 1 / (24*s*ℓ) = (1 / (4*s*ℓ))/6 := by field_simp [hs.ne', hℓ.ne']; ring
  have h₁ : 6/s = 6 * s⁻¹ := div_eq_mul_inv _ _
  show ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)
  rw [h₀, h₁]
  exact ⟨(div_le_iff₀ (by norm_num)).2 (by linarith [hAnn.1, hpRing.2, hkRing.1]),
    by linarith [hAnn.2, hpRing.1, hkRing.2]⟩

/-- All physical modes in a cube have exactly the cube's zero extension. -/
theorem wickVertexCubeMode_zero_off {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) {k : Space3}
    (hk : k ∉ wickVertexHalfOpenCube ((2 : ℝ)^l.ring * (1 / (N : ℝ))) l.cell.val) :
    C.mode l k = 0 := by
  rw [WickVertexCubeFamily.mode, wickVertexCubeMode, indicator_of_notMem hk]

/-- The translated trilinear form has the physical Fourier normalization. -/
def wickVertexCubeTranslatedForm {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    (ħ : ℝ) (m cap : ℕ) (F : ℕ → ℝ) (u v : H.E) : ℂ :=
  (∫ b, ⟪relativeEntry_countAnnihilation S (m+1)
      (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b) u,
    countMiddleTranslate S ħ (relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap
      (wickVertexCubeSlot l 1) F) b
      (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b) v)⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ)

/-- Two translated profiles with the same low-count value have the same
signed contact on either low-band projection, regardless of total Fock
occupation. -/
theorem wickVertexCubeTranslated_sub_lowBand {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap : ℕ) {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val ⊆ ann)
    {F G : ℕ → ℝ} {threshold : ℝ} (hFG : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a)
    (B : (ℕ → ℝ) → Op H) (hB : ∀ J ∈ ({F, G} : Set (ℕ → ℝ)), ∀ u v,
      ⟪u, B J v⟫_ℂ = wickVertexCubeTranslatedForm C l S ħ m cap J u v) (z : ℂ) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Iio (threshold + 1))
    let D := z • (B F - B G) + (z • (B F - B G)).adjoint
    D.comp P = 0 ∧ P.comp D = 0 := by
  intro P D
  let e := wickVertexCubeModes C l
  have he (j : Fin (wickVertexCubeDimension l)) : Amplitude (e j) := C.amplitude _
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∉ ann → C.mode (l j) k = 0 :=
    ae_of_all _ fun k hk => wickVertexCubeMode_zero_off C (l j) (fun h => hk (hAnn j h))
  have heAnn (a : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, k ∉ ann → e a k = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l a
    simpa only [e, wickVertexCubeModes_slot] using hMode j
  let κ : ℂ := ((2 * Real.pi)^3 : ℝ)
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < (2 * Real.pi)^3 by positivity).ne'
  have hB' (J : ℕ → ℝ) (hJ : J ∈ ({F,G} : Set (ℕ → ℝ))) (u v : H.E) :
      ⟪u, (κ • B J) v⟫_ℂ = ∫ b,
        ⟪relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp (C.amplitude (l 0)) b) u,
          countMiddleTranslate S ħ (relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap
            (wickVertexCubeSlot l 1) J) b
            (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b) v)⟫_ℂ := by
    rw [smul_apply, inner_smul_right, hB J hJ u v]
    unfold wickVertexCubeTranslatedForm
    change κ * (_ / κ) = _
    rw [mul_div_cancel₀ _ hκ]
  have hh := relativeEntry_countPhysical_sub_lowBand S hħ ha (wickVertexCubeColumns C l S)
    (relativeEntry_wickOccupation_band_support S e he (wickVertexCubeModes_pair C l) ha heAnn)
    cap (wickVertexCubeSlot l 1) hFG (m+1) m (C.amplitude (l 0)) (C.amplitude (l 2))
    (hMode 0) (hMode 2) (fun J => κ • B J) hB'
  change (κ • B F - κ • B G).comp P = 0 ∧ P.comp (κ • B F - κ • B G) = 0 at hh
  rw [← smul_sub, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hh
  have hR : (B F - B G).comp P = 0 := (smul_eq_zero.mp hh.1).resolve_left hκ
  have hL : P.comp (B F - B G) = 0 := (smul_eq_zero.mp hh.2).resolve_left hκ
  have hP : P.adjoint = P :=
    (((relativeEntry_countBandNumber ann ha).spectral S).symm _ measurableSet_Iio).adjoint_eq
  have hRs : (z • (B F - B G)).comp P = 0 := by rw [ContinuousLinearMap.smul_comp, hR, smul_zero]
  have hLs : P.comp (z • (B F - B G)) = 0 := by rw [ContinuousLinearMap.comp_smul, hL, smul_zero]
  have hRa := congrArg ContinuousLinearMap.adjoint hLs
  have hLa := congrArg ContinuousLinearMap.adjoint hRs
  rw [ContinuousLinearMap.adjoint_comp, hP, map_zero] at hRa hLa
  constructor
  · change ((z • (B F - B G)) + (z • (B F - B G)).adjoint).comp P = 0
    rw [ContinuousLinearMap.add_comp, hRs, hRa, add_zero]
  · change P.comp ((z • (B F - B G)) + (z • (B F - B G)).adjoint) = 0
    rw [ContinuousLinearMap.comp_add, hLs, hLa, add_zero]

end QG.Scalar.Fields

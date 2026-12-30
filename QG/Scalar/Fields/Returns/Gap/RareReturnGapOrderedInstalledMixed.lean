import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledShear
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledTensor

/-! The first scalar daughter splits again, while the first tensor
daughter carries its original momentum into the three-particle output. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private incidentMeasure splitMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_fst_preserving attachUnit attachUnit_preserving
  attachUnit_apply tensorScalarDescendantFactor from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private nextIncident_preserving nextIncidentLp
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSecondInsertion
open private ordered_spectator_support from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledShear
open private ordered_sqrt_fourth_div from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledTensor

/-- The scalar-daughter path with the same Lebesgue input and shell
measures as the tensor-daughter paths. The norm bound is for one
ordered spin component and the support includes the tensor spectator. -/
theorem rareReturn_ordered_mixedShell_component (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
      (i j l m : Axis) {L R : ℝ}, 0 < L → 0 < R →
      ∀ f : Lp ℂ 2 (volume : Measure Space3),
      (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
      let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
      let P := rareReturn_gapMixedTwoBlock spectator c cut D a b i j l m g
      let F := Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving P
      let w := gapStageWidth D (cutDyad D.first a)
      let v := gapStageWidth D (cutDyad D.first b)
      (F =ᵐ[volume] fun k =>
        rareReturn_gapMixedCoefficient c cut D b l m (k 0,k 1) *
          (rareReturn_gapMixedCoefficient c cut D a i j (k 2,k 0+k 1) * f (k 2+(k 0+k 1)))) ∧
      ‖F‖ ≤ (Real.sqrt (C*R^4*w^9*v^7) * ‖f‖)/L^2 ∧
      ∀ᵐ k ∂volume, F k ≠ 0 → (∑ j, ‖k j‖) ≤ (4*R*w*(1+8*v))/L := by
  obtain ⟨C, hC, hBound⟩ := rareReturn_gapMixedTwoBlock_annular c
  refine ⟨C, hC, ?_⟩
  intro cut D a b i j l m L R hL hR f hf g P F w v
  have hg : ∀ᵐ x ∂incidentMeasure spectator, g x ≠ 0 → ‖x.1‖ ≤ R/L := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving,
      unitIncident_fst_preserving.quasiMeasurePreserving.ae hf] with x hx hs
    change g x = f x.1 at hx
    rwa [hx]
  have hgN : ‖g‖ = ‖f‖ := LinearIsometry.norm_map _ _
  have hFN : ‖F‖ = ‖P‖ := LinearIsometry.norm_map _ _
  have h₁ := (attachUnit_preserving.quasiMeasurePreserving.ae
    (rareReturn_gapMixedTwoBlock_ae spectator c cut D a b i j l m g))
  have hMap := (splitIncident_quasiPreserving spectator).comp
    ((nextIncident_preserving spectator).quasiMeasurePreserving.comp
      ((splitIncident_quasiPreserving (incidentMeasure spectator)).comp
        attachUnit_preserving.quasiMeasurePreserving))
  have hInput := hMap.ae_eq_comp (Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving)
  have hOut : F =ᵐ[volume] fun k => P (attachUnit k) :=
    Lp.coeFn_compMeasurePreserving P attachUnit_preserving
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hOut,h₁,hInput] with k hk hP hI
    rw [hk]
    change P (attachUnit k) = _ at hP
    rw [hP, attachUnit_apply]
    dsimp only
    change g (k 2+(k 0+k 1), ()) = f (k 2+(k 0+k 1)) at hI
    rw [hI]
  · have hw : 0 < w := gapWidth_pos _ _
    have hv : 0 < v := gapWidth_pos _ _
    have h := hBound spectator cut D a b i j l m hL hR g hg
    change ‖P‖^2 ≤ C*R^4*w^9*v^7/L^4 * ‖g‖^2 at h
    rw [hgN, ← Real.sq_sqrt (by positivity : 0 ≤ C*R^4*w^9*v^7/L^4),
      ← mul_pow, ordered_sqrt_fourth_div _ hL] at h
    rw [hFN, ← div_mul_eq_mul_div]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h
  · let T := rareReturn_gapMixedBlock spectator c cut D a i j
    let G := nextIncidentLp spectator (T g)
    obtain ⟨_, _, hUp₀⟩ := rareReturn_ordered_mixed_on_radius spectator cut D c
    obtain ⟨_, _, hUp₁⟩ := rareReturn_ordered_mixed_on_radius (incidentMeasure spectator) cut D c
    have hTS := ((hUp₀ a i j (div_nonneg hR.le hL.le)).1 g hg).2
    have hNext : ∀ᵐ x ∂incidentMeasure (incidentMeasure spectator), G x ≠ 0 →
        ‖x.1‖ ≤ 4*w*(R/L) ∧ ‖x.2.1‖ ≤ 4*w*(R/L) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving (T g) (nextIncident_preserving spectator),
        (nextIncident_preserving spectator).quasiMeasurePreserving.ae hTS] with x hx h hG
      change G x = T g _ at hx
      rw [hx] at hG
      exact ⟨(h hG).2, (h hG).1⟩
    have hPS := ((hUp₁ b l m (by positivity [gapWidth_pos D (cutDyad D.first a)])).1 G
      (hNext.mono fun _ h hn => (h hn).1)).2
    have hSpec := ordered_spectator_support (incidentMeasure spectator) (P := fun x => ‖x.1‖ ≤ 4*w*(R/L))
      (rareReturn_gapMixedBlock_ae (incidentMeasure spectator) c cut D b l m G)
      (hNext.mono fun _ h hn => (h hn).2)
    let mp := attachUnit_preserving.quasiMeasurePreserving
    filter_upwards [hOut, mp.ae hPS, mp.ae hSpec] with k hk ha hs hn
    rw [hk] at hn
    obtain ⟨hk₀, hk₁⟩ := ha hn
    have hk₂ := hs hn
    rw [Fin.sum_univ_three]
    change ‖k 0‖ ≤ 4*v*(4*w*(R/L)) at hk₀
    change ‖k 1‖ ≤ 4*v*(4*w*(R/L)) at hk₁
    change ‖k 2‖ ≤ 4*w*(R/L) at hk₂
    linarith only [hk₀, hk₁, hk₂,
      show (4*R*w*(1+8*v))/L = 4*v*(4*w*(R/L))+4*v*(4*w*(R/L))+4*w*(R/L) by ring]

private def ordered_mixedShellCoord (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (i j l m : Axis) (f : Lp ℂ 2 (volume : Measure Space3))
    (s : Spins 3) : SpinWave 3 :=
  if s 0 = tt l m ∧ s 1 = sc ∧ s 2 = tt i j then
    tensorScalarDescendantFactor •
      Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving
        (rareReturn_gapMixedTwoBlock spectator c cut D a b i j l m
          (Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f))
  else 0

private abbrev orderedMixedIndices := (ℕ × ℕ) × ((Axis × Axis) × (Axis × Axis))

private def ordered_mixedPrefix (A B : Finset ℕ) : Finset orderedMixedIndices :=
  (A ×ˢ B) ×ˢ Finset.univ

def rareReturn_ordered_mixedPrefixWave (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (A B : Finset ℕ) (f : Lp ℂ 2 (volume : Measure Space3)) : Sector 3 :=
  symmetrize (fun k s =>
    (∑ a ∈ ordered_mixedPrefix A B,
      ordered_mixedShellCoord c cut D a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 f s) k)

/-- Match all four spin indices across the scalar-daughter split,
including the original tensor spectator. The finite colour price is
uniform for a common width bound throughout both prefixes. -/
theorem rareReturn_ordered_mixedPrefix_price (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (S : Sectors H) (cut : ShearCut) (D : RareGapCut)
        (A B : Finset ℕ) {L R W p : ℝ}, 0 < L → 0 < R → 0 ≤ W → 0 ≤ p →
        (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        ∀ {v : H.E},
        (S.wave 3 v =ᵐ[volume] rareReturn_ordered_mixedPrefixWave c cut D A B f) →
        (∀ m, m ≠ 3 → S.wave m v =ᵐ[volume] 0) →
        let Renergy := 4*R*W*(1+8*W)
        let K := (1+c.hbar*Renergy)^p * Real.sqrt (Fintype.card (Spins 3)) *
          ((A.card*B.card : ℝ) * 81 * ‖tensorScalarDescendantFactor‖ *
            Real.sqrt (C*R^4*W^16) * ‖f‖)
        (S.fock (L*c.hbar)).energy.graphBound p v (K/L^2) := by
  obtain ⟨C, hC, h⟩ := rareReturn_ordered_mixedShell_component c
  refine ⟨C, hC, ?_⟩
  intro H S cut D A B L R W p hL hR hW hp hwidth f hf v hv hv₀ Renergy K
  let I := ordered_mixedPrefix A B
  let g (a : orderedMixedIndices) :=
    ordered_mixedShellCoord c cut D a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 f
  let M := ‖tensorScalarDescendantFactor‖ * Real.sqrt (C*R^4*W^16) * ‖f‖
  have hCoord (a : orderedMixedIndices) (ha : a ∈ I) (s : Spins 3) :
      ‖g a s‖ ≤ M/L^2 ∧
      ∀ᵐ k ∂volume, g a s k ≠ 0 → (∑ j, ‖k j‖) ≤ Renergy/L := by
    obtain ⟨hab,_⟩ := Finset.mem_product.mp ha
    obtain ⟨ha₀,ha₁⟩ := Finset.mem_product.mp hab
    let w := gapStageWidth D (cutDyad D.first a.1.1)
    let z := gapStageWidth D (cutDyad D.first a.1.2)
    have hw : 0 < w := gapWidth_pos _ _
    have hz : 0 < z := gapWidth_pos _ _
    have hwW : w ≤ W := hwidth _ (Finset.mem_union_left _ ha₀)
    have hzW : z ≤ W := hwidth _ (Finset.mem_union_right _ ha₁)
    let F := Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving
      (rareReturn_gapMixedTwoBlock spectator c cut D a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2
        (Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f))
    obtain ⟨_, hN, hS⟩ := h cut D a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 hL hR f hf
    by_cases hs : s 0 = tt a.2.2.1 a.2.2.2 ∧ s 1 = sc ∧ s 2 = tt a.2.1.1 a.2.1.2
    · have hEq : g a s = tensorScalarDescendantFactor • F := by simp only [g, ordered_mixedShellCoord, ite_eq_left hs]; rfl
      constructor
      · have hpows : w^9*z^7 ≤ W^16 := by
          rw [show (16 : ℕ) = 9+7 by decide, pow_add]
          gcongr
        have hroot : Real.sqrt (C*R^4*w^9*z^7) ≤ Real.sqrt (C*R^4*W^16) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc (C*R^4)]
          exact mul_le_mul_of_nonneg_left hpows (by positivity)
        rw [hEq, norm_smul]
        change ‖F‖ ≤ Real.sqrt (C*R^4*w^9*z^7)*‖f‖/L^2 at hN
        refine (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans ?_
        dsimp only [M]
        rw [← mul_div_assoc, ← mul_assoc]
        gcongr
      · rw [hEq]
        filter_upwards [Lp.coeFn_smul tensorScalarDescendantFactor F, hS] with k hk hk' hne
        rw [hk, Pi.smul_apply, smul_eq_mul] at hne
        refine (hk' (mul_ne_zero_iff.mp hne).2).trans (div_le_div_of_nonneg_right ?_ hL.le)
        dsimp only [Renergy]
        gcongr
    · have hEq : g a s = 0 := by simp only [g, ordered_mixedShellCoord, ite_eq_right hs]
      constructor
      · rw [hEq, norm_zero]
        dsimp only [M]
        positivity
      · rw [hEq]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk hne
        exact (hne (by simpa only [Pi.zero_apply] using hk)).elim
  obtain ⟨y, hy, hN⟩ := rareReturn_ordered_occupationSum_price S c I hL
    (by dsimp only [Renergy]; positivity) hp g (fun _ => M/L^2) hv hv₀
    (fun a ha s => (hCoord a ha s).1) (fun a ha s => (hCoord a ha s).2)
  refine ⟨y, hy, hN.trans_eq ?_⟩
  have hc : (I.card : ℝ) = (A.card*B.card : ℝ) * 81 := by
    simp [I, ordered_mixedPrefix, Fintype.card_fin]
  simp only [Finset.sum_const, nsmul_eq_mul, hc, K, M]
  ring

end QG.Scalar.Fields

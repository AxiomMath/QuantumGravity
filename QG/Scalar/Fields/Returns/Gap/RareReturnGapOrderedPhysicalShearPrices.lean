import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearRows
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalDownPrices

/-! Norm and support estimates on the ordered shear components, followed
by their exact Fock-space graph estimate. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ordered_lp_sum_support from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledReturn
open private scalarTripleSpin pairSpinLp splitToTriple from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalTensorScalarFamily physicalTensorScalarCoord
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private physicalTensorTensorFamily physicalTensorTensorBlock
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private physicalMixedDaughterFamily physicalMixedSpectatorCoord physicalMixedSwap_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private tensorScalarVertexConstant tensorScalarVertexConstant_nonneg tensorScalarVertex_measurable
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

private def shearEnergySupport (E : ℝ) (g : SpinWave 3) : Prop :=
  ∀ᵐ k ∂volume, g k ≠ 0 → (∑ j, ‖k j‖) ≤ E

private theorem shearEnergySupport_zero (E : ℝ) : shearEnergySupport E 0 := by
  unfold shearEnergySupport
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk hne
  exact (hne (by simpa only [Pi.zero_apply] using hk)).elim

private theorem shearEnergySupport_smul {E : ℝ} (z : ℂ) (g : SpinWave 3)
    (h : shearEnergySupport E g) : shearEnergySupport E (z • g) := by
  unfold shearEnergySupport at *
  filter_upwards [Lp.coeFn_smul z g,h] with k hk hs hn
  rw [hk, Pi.smul_apply, smul_eq_mul] at hn
  exact hs (mul_ne_zero_iff.mp hn).2

private theorem shearEnergySupport_add {E : ℝ} {g h : SpinWave 3}
    (hg : shearEnergySupport E g) (hh : shearEnergySupport E h) : shearEnergySupport E (g+h) := by
  unfold shearEnergySupport at *
  filter_upwards [Lp.coeFn_add g h,hg,hh] with k hk hs ht hn
  rw [hk, Pi.add_apply] at hn
  by_cases hG : g k = 0
  · exact ht (by simpa only [hG, zero_add] using hn)
  · exact hs hG

private theorem physicalShear_spinSum_bound {P E : ℝ} (g : Axis → Axis → SpinWave 3)
    (hN : ∀ i j, ‖g i j‖ ≤ P) (hs : ∀ i j, shearEnergySupport E (g i j)) :
    ‖(2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis, g i j‖ ≤ ‖(2 * Real.sqrt 3 : ℂ)‖ * (9 * P) ∧
    shearEnergySupport E ((2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis, g i j) := by
  constructor
  · rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, P := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hN i j))
      _ = _ := by simp [Fintype.card_fin]; ring
  · apply shearEnergySupport_smul
    unfold shearEnergySupport
    apply ordered_lp_sum_support
    intro i _
    exact ordered_lp_sum_support Finset.univ (g i) (fun j _ => hs i j)

private def vertexShearPrice (C w R M : ℝ) : ℝ :=
  Real.sqrt ((4 * Real.pi / 3) * C^2 * 4^3 * w^3) * (4*w*R) * M

private def mixedShearPrice (C w R M : ℝ) : ℝ :=
  Real.sqrt (C*w^5) * (4*w*R) * M

/-- Component bounds for the exact ordered three-particle shear family.
Both input radii come from the physical shear opening, including the
spectator radius. -/
theorem rareReturn_ordered_physicalShearFamily_bounds (c : Constants) (cut : ShearCut)
    (D : RareGapCut) :
    ∃ Cmix Cten : ℝ, 0 ≤ Cmix ∧ 0 ≤ Cten ∧
      ∀ {H : Hilbert} (S : Sectors H) (n : ℕ) {L r M : ℝ},
        0 < L → 0 < r → 0 ≤ M →
        ∀ (f : Amp), (∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
        ∀ {b : H.E}, (S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f) →
        let R := 2*(1+M)*rareReturn_annularLog r L
        let w := gapStageWidth D (cutDyad D.first n)
        let Q := ‖(2 * Real.sqrt 3 : ℂ)‖ *
          (mixedShearPrice Cmix w R ‖b‖ + 9*vertexShearPrice (tensorScalarVertexConstant c) w R ‖b‖ +
            9*vertexShearPrice Cten w R ‖b‖)
        ∀ s : Spins 3,
          ‖rareReturn_ordered_physicalShearFamily S c cut D n s b‖ ≤ Q/L ∧
          shearEnergySupport ((8*w*R+R)/L) (rareReturn_ordered_physicalShearFamily S c cut D n s b) := by
  obtain ⟨Cmix,hCmix,hM⟩ := rareReturn_ordered_shearUp_mixed c cut D
  let hT := rareReturn_tensorTensorScreened_bound c
  refine ⟨Cmix,hT.choose,hCmix,hT.choose_spec.1,?_⟩
  intro H S n L r M hL hr hM₀ f hf b hb R w Q s
  have hlog : 0 ≤ rareReturn_annularLog r L := zero_le_one.trans (le_max_left _ _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hw : 0 < w := gapWidth_pos _ _
  have hNorm (i j : Axis) := rareReturn_ordered_physicalShearInput_norm S b i j
  have hSupp (i j : Axis) := rareReturn_ordered_physicalShearInput_support S c cut hL hr hM₀ hf hb i j
  let Pm := mixedShearPrice Cmix w R ‖b‖
  let Ps := vertexShearPrice (tensorScalarVertexConstant c) w R ‖b‖
  let Pt := vertexShearPrice hT.choose w R ‖b‖
  have hPm : 0 ≤ Pm := by unfold Pm mixedShearPrice; positivity
  have hPs : 0 ≤ Ps := by unfold Ps vertexShearPrice; positivity
  have hPt : 0 ≤ Pt := by unfold Pt vertexShearPrice; positivity
  let z : ℂ := 2 * Real.sqrt 3
  let E := (8*w*R+R)/L
  have hMixed : ‖physicalMixedDaughterFamily S c cut D n s b‖ ≤ ‖z‖ * (Pm/L) ∧
      shearEnergySupport E (physicalMixedDaughterFamily S c cut D n s b) := by
    rcases hs₀ : s 0 with ⟨l,m⟩ | x <;> rcases hs₁ : s 1 with ⟨a,d⟩ | y <;>
      rcases hs₂ : s 2 with ⟨i,j⟩ | q
    all_goals try
      simp only [physicalMixedDaughterFamily, hs₀, hs₁, hs₂, zero_apply, norm_zero]
      exact ⟨by positivity, shearEnergySupport_zero E⟩
    let g := physicalMixedSpectatorCoord S i j b
    have hgN : ‖g‖ ≤ ‖b‖ := by
      have he : ‖g‖ = ‖pairSpinLp S i j b‖ :=
        (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap physicalMixedSwap_preserving).norm_map _
      exact he.le.trans (hNorm i j)
    have hgS : ∀ᵐ x ∂incidentMeasure (volume : Measure Space3),
        g x ≠ 0 → ‖x.1‖ ≤ R/L ∧ ‖x.2‖ ≤ R/L := by
      let H := physicalMixedSwap_preserving.quasiMeasurePreserving
      filter_upwards [Lp.coeFn_compMeasurePreserving (pairSpinLp S i j b) physicalMixedSwap_preserving,
        H.ae (hSupp i j)] with x hx h hn
      change g x = pairSpinLp S i j b x.swap at hx
      rw [hx] at hn
      exact (h hn).symm
    let U := splitToTriple (rareReturn_gapMixedBlock (volume : Measure Space3) c cut D n l m g)
    obtain ⟨_,hN,hS⟩ := hM n l m hL hR g hgS
    change ‖U‖ ≤ Real.sqrt (Cmix*w^5) * (4*w*R) * ‖g‖ / L at hN
    have hN' : ‖U‖ ≤ Pm/L := hN.trans (by dsimp only [Pm, mixedShearPrice]; gcongr)
    have he : physicalMixedDaughterFamily S c cut D n s b = z • U := by
      simp only [physicalMixedDaughterFamily, hs₀, hs₁, hs₂, smul_apply,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, g, U, z]
    rw [he, norm_smul]
    exact ⟨mul_le_mul_of_nonneg_left hN' (norm_nonneg _), shearEnergySupport_smul z U hS⟩
  have hScalar : ‖physicalTensorScalarFamily S c cut D n s b‖ ≤ ‖z‖ * (9*(Ps/L)) ∧
      shearEnergySupport E (physicalTensorScalarFamily S c cut D n s b) := by
    by_cases hs : s = scalarTripleSpin
    · let g (i j : Axis) := splitToTriple (rareReturn_tensorScalarBlock (volume : Measure Space3)
        c cut D n i j (pairSpinLp S i j b))
      have h (i j : Axis) := rareReturn_ordered_shearUp_component cut D n
        (rareReturn_tensorScalarVertex c i j) (tensorScalarVertex_measurable c i j)
        (tensorScalarVertexConstant c) (tensorScalarVertexConstant_nonneg c)
        (rareReturn_tensorScalarVertex_bound c cut D n i j) hL hR
        (pairSpinLp S i j b) (hSupp i j)
      have hN (i j : Axis) : ‖g i j‖ ≤ Ps/L := (h i j).2.1.trans (by
        dsimp only [Ps, vertexShearPrice]; gcongr; exact hNorm i j)
      have he : physicalTensorScalarFamily S c cut D n s b = z • ∑ i : Axis, ∑ j : Axis, g i j := by
        simp only [physicalTensorScalarFamily, ite_eq_left hs, physicalTensorScalarCoord, smul_apply,
          sum_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, g, z]
      rw [he]
      exact physicalShear_spinSum_bound g hN (fun i j => (h i j).2.2)
    · simp only [physicalTensorScalarFamily, ite_eq_right hs, zero_apply, norm_zero]
      exact ⟨by positivity, shearEnergySupport_zero E⟩
  have hTensor : ‖physicalTensorTensorFamily S c cut D n s b‖ ≤ ‖z‖ * (9*(Pt/L)) ∧
      shearEnergySupport E (physicalTensorTensorFamily S c cut D n s b) := by
    by_cases hs : s 2 = sc
    · let g (i j : Axis) := splitToTriple (physicalTensorTensorBlock c cut D n i j (s 0) (s 1)
        (pairSpinLp S i j b))
      have h (i j : Axis) := rareReturn_ordered_shearUp_component cut D n
        (rareReturn_tensorTensorScreened c i j (s 0) (s 1))
        (rareReturn_tensorTensorScreened_measurable c i j (s 0) (s 1))
        hT.choose hT.choose_spec.1 (hT.choose_spec.2 cut D n i j (s 0) (s 1))
        hL hR (pairSpinLp S i j b) (hSupp i j)
      have hN (i j : Axis) : ‖g i j‖ ≤ Pt/L := (h i j).2.1.trans (by
        dsimp only [Pt, vertexShearPrice]; gcongr; exact hNorm i j)
      have he : physicalTensorTensorFamily S c cut D n s b = z • ∑ i : Axis, ∑ j : Axis, g i j := by
        simp only [physicalTensorTensorFamily, ite_eq_left hs, smul_apply, sum_apply,
          ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, g, z]
      rw [he]
      exact physicalShear_spinSum_bound g hN (fun i j => (h i j).2.2)
    · simp only [physicalTensorTensorFamily, ite_eq_right hs, zero_apply, norm_zero]
      exact ⟨by positivity, shearEnergySupport_zero E⟩
  simp only [rareReturn_ordered_physicalShearFamily, add_apply]
  refine ⟨(norm_add_le _ _).trans ((add_le_add hMixed.1
    ((norm_add_le _ _).trans (add_le_add hScalar.1 hTensor.1))).trans_eq ?_),
    shearEnergySupport_add hMixed.2 (shearEnergySupport_add hScalar.2 hTensor.2)⟩
  change ‖z‖ * (Pm/L) + (‖z‖ * (9*(Ps/L)) + ‖z‖ * (9*(Pt/L))) =
    (‖z‖ * (Pm+9*Ps+9*Pt))/L
  ring

/-- Both prices for the physical first shear-pair column, using its
actual opening wave and both legs of the incident support. -/
theorem rareReturn_ordered_physicalShearRows (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ Cdown Cmix Cten : ℝ, 0 ≤ Cdown ∧ 0 ≤ Cmix ∧ 0 ≤ Cten ∧
      ∀ {H : Hilbert} (S : Sectors H) (A : Fin 2 → Finset ℕ) (i : Fin 2) {L r M W : ℝ},
        0 < L → 0 < r → 0 ≤ M → 0 ≤ W →
        (∀ n ∈ A i, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Amp), (∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) →
        ∀ {b : H.E}, rareReturn_orderedOccupation S 2 b = b →
        (S.wave 2 b =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f) →
        let R := 2*(1+M)*rareReturn_annularLog r L
        let w n := gapStageWidth D (cutDyad D.first n)
        let Q n := ‖(2 * Real.sqrt 3 : ℂ)‖ *
          (mixedShearPrice Cmix (w n) R ‖b‖ +
            9*vertexShearPrice (tensorScalarVertexConstant c) (w n) R ‖b‖ +
            9*vertexShearPrice Cten (w n) R ‖b‖)
        let Kreturn q := (1+c.hbar*(4*W*R))^q * (((A i).card : ℝ)*9) *
          Real.sqrt (Cdown*W^5) * (4*W*R) * (Real.sqrt 2 * ‖b‖)
        let Krise q := (1+c.hbar*(8*W*R+R))^q *
          (Real.sqrt (Fintype.card (Spins 3)) * ∑ n ∈ A i, Q n)
        RareReturnOrderedShearRows (S.fock (L*c.hbar)).energy S
          (fun j => rareReturn_ordered_physicalOpening S c cut D (A j))
          (fun j => rareReturn_ordered_physicalTwoThree S c cut D (A j)) b L i Kreturn Krise := by
  obtain ⟨Cd,hCd,hDown⟩ := rareReturn_ordered_physicalShearDown_price c cut D
  obtain ⟨Cm,Ct,hCm,hCt,hBounds⟩ := rareReturn_ordered_physicalShearFamily_bounds c cut D
  refine ⟨Cd,Cm,Ct,hCd,hCm,hCt,?_⟩
  intro H S A i L r M W hL hr hM hW hwidth f hf b hb hbWave R w Q Kreturn Krise
  have hlog : 0 ≤ rareReturn_annularLog r L := zero_le_one.trans (le_max_left _ _)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let g (n : ℕ) (s : Spins 3) := rareReturn_ordered_physicalShearFamily S c cut D n s b
  have hG (n : ℕ) (s : Spins 3) := hBounds S n hL hr hM f hf hbWave s
  have hSupp (n : ℕ) (hn : n ∈ A i) (s : Spins 3) : ∀ᵐ k ∂volume,
      g n s k ≠ 0 → (∑ j, ‖k j‖) ≤ (8*W*R+R)/L := by
    filter_upwards [(hG n s).2] with k hk hnz
    refine (hk hnz).trans ?_
    have hwW : w n ≤ W := hwidth n hn
    gcongr
  obtain ⟨hWave,h₀⟩ := rareReturn_ordered_physicalShearUp_wave S c cut D (A i) hb
  constructor
  · intro p hp
    exact hDown S (A i) hL hr hM hW hp hwidth f hf hb hbWave
  · intro p hp
    exact rareReturn_ordered_shearUp_price S c (A i) hL hR hR hW hp g Q hWave h₀
      (fun n _ s => (hG n s).1) hSupp

end QG.Scalar.Fields

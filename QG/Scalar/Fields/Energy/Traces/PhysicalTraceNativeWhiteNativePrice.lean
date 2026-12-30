import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteContractedPrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceWhiteProbe
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceSum
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceCutoff

/-! The actual stage probes in the full high-band exterior and the
native collar quotient in its projected argument. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativePairCoherent
open ScalarModel.BH (Schedule units)

variable {s : Schedule} {j : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The original two L² factors and white directions, and the two
deterministic coefficient derivatives, in the installed energy chart. -/
def physicalTraceNativeSummandPriced (S : Stage s j) (B : ℕ → ℝ) (K KH : ℝ)
    (A : PhysicalTraceSummand (volume : Measure Space3) E screenSpace) : Prop :=
  let P := registeredTraceProbePrice S
  let V := Real.sqrt ((2 * Real.pi) ^ (3 : ℕ)) * P
  ‖A.left‖ ≤ V ∧ ‖A.right‖ ≤ V ∧
    A.firstPrice ≤ max KH P ∧ A.secondPrice ≤ max KH P ∧
    ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n A.coefficient z‖ ≤
      (4 * (1 + P) * (1 + ‖z‖)) ^ 2 * ((∑ k ∈ Finset.range 5, |B k|) * (1 + K) ^ 2)

/-- The smooth translated part of the fitted scalar on the screened white chart. -/
def physicalTraceNativeSmoothExterior (S : Stage s j)
    (β : NativeCollarEnergySpace S → ℝ) (w : screenSpace) : ℝ :=
  ∫ y : Space3, (regularEnergyProbePower S.probe (DS.translate y (frameRep w))) ^ 2 *
    β (nativeCollarProjectedLabel S (DS.translate y (frameRep w)))

/-- The actual translated fit with the installed projected quotient
extension. The exterior readouts in both charts use the given full
amplitude representative. The same screened white basis is used in each
quartet and after the finite sum. -/
theorem physicalTrace_priced_native_contracted (S : Stage s j)
    (basis : OrthonormalBasis ι ℝ (NativeCollarEnergySpace S))
    (β : NativeCollarEnergySpace S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (rep : E → Amp) (hRep : ∀ z, Amplitude (rep z))
    (hEnergy : ∀ z, Amplitude (toEnergy units (scalar (rep z))))
    (hNorm : ∀ z, normAmp (toEnergy units (scalar (rep z))) ≤ ‖z‖)
    (hAdd : ∀ u v, rep (u + v) =ᵐ[volume] rep u + rep v)
    (hSmul : ∀ (r : ℝ) u, rep (r • u) =ᵐ[volume] (r : ℂ) • rep u)
    (Q : Space3 → E →L[ℝ] NativeCollarEnergySpace S)
    (hQMeas : AEStronglyMeasurable Q volume)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (QH : Space3 → screenSpace →L[ℝ] NativeCollarEnergySpace S)
    (hQHMeas : AEStronglyMeasurable QH volume)
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (hQHEq : ∀ y w, QH y w = nativeCollarProjectedLabel S (DS.translate y (frameRep w)))
    (U : E →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (white : HilbertBasis ℕ ℝ screenSpace) :
    let F := physicalTraceNativeSmoothExterior S β
    ContDiff ℝ 2 F ∧
      ∃ A : ((Fin S.count × Bool) × (Fin S.count × Bool)) →
          PhysicalTraceIndex ι → PhysicalTraceSummand (volume : Measure Space3) E screenSpace,
      let C (z : E) := ∑ a, ∑ i, (A a i).integral U z
      ContDiff ℝ 2 C ∧ (∀ a i, physicalTraceNativeSummandPriced S B K KH (A a i)) ∧
      (∀ z, ‖C z‖ ≤ ∑ a, ∑ i, (A a i).valuePrice U z) ∧
      (∀ z, ‖fderiv ℝ C z‖ ≤ ∑ a, ∑ i, (A a i).slopePrice U z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 C z‖ ≤ ∑ a, ∑ i, (A a i).secondPriceBound U z) ∧
      ∀ (white : HilbertBasis ℕ ℝ screenSpace) (z : E) (w : screenSpace),
      (∀ y, Q y z = QH y w) → rep z =ᵐ[volume] frameRep w →
      HasSum (fun n => (4 : ℝ)⁻¹ *
        (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
          fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
          fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n)))) (C z) := by
  intro F
  let I := Fin S.count × Bool
  choose L V hLNorm hVNorm hL hV using fun a : I =>
    physicalTrace_probe_energy_profiles S a rep hRep hEnergy hNorm hAdd hSmul
  choose LH VH hLH hVH using fun a : I => physicalTrace_probe_amplitude_profiles S a
  choose p hpPrice hP using fun a : I => physicalTrace_white_probe S a
  let atSlot (a : I × I) : Fin 4 → I := ![a.1, a.1, a.2, a.2]
  let f (a : I × I) (w : screenSpace) := ∫ y : Space3,
    (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w)
  have hEach (a : I × I) := physicalTrace_priced_quartet_contracted basis β hβ B hB Q hQMeas hK hQ
    QH hQHMeas hKH hQH (L ∘ atSlot a) (V ∘ atSlot a)
    (fun i z y => physicalTraceProbe S (atSlot a i) y (rep z))
    (fun i z => hL (atSlot a i) z) (fun i z => hV (atSlot a i) z)
    (p ∘ atSlot a) (fun i => hLNorm (atSlot a i)) (fun i => hVNorm (atSlot a i))
    (fun i => (hpPrice (atSlot a i)).symm ▸ (registeredTraceProbePrice_bound S |>.2 (atSlot a i).1).1)
    (LH ∘ atSlot a) (VH ∘ atSlot a)
    (fun i w => (hLH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    (fun i w => (hVH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    U white
  have hf (a : I × I) : ContDiff ℝ 2 (f a) := (hEach a).1
  choose A hC hPrice hTrace h₀ h₁ h₂ using fun a : I × I => (hEach a).2
  let c (a : I × I) (z : E) := ∑ i, (A a i).integral U z
  have hIntegrable (a : I × I) (w : screenSpace) :
      Integrable (fun y : Space3 => (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w)) := by
    obtain ⟨G, _, hG⟩ := physicalTrace_quartet_lift β (hβ.of_le (by decide)) B
      (fun m hm => hB m (hm.trans (by decide))) QH hQHMeas hKH hQH
      (LH ∘ atSlot a) (VH ∘ atSlot a) (fun i w y => ⟪(p (atSlot a i)).vector y, w⟫_ℝ)
      (fun i w => (hLH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
      (fun i w => (hVH (atSlot a i) w).trans (.of_forall fun y => (hP (atSlot a i) y w).symm))
    exact (L1.integrable_coeFn (G w)).congr (hG w)
  have hF : F = fun w => ∑ a, f a w := by
    funext w
    dsimp only [F, physicalTraceNativeSmoothExterior, f]
    rw [← integral_finsetSum _ (fun a _ => hIntegrable a w)]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    dsimp only
    have hRight := Fintype.sum_prod_type (fun a : I × I =>
      (∏ i, ⟪(p (atSlot a i)).vector y, w⟫_ℝ) * β (QH y w))
    rw [physicalTrace_probeQuartets, hRight]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hQHEq]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hP]
    fin_cases i <;> rfl
  rw [hF]
  refine ⟨ContDiff.sum fun a _ => hf a, A, ContDiff.sum (fun a _ => hC a), hPrice, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₀ a z)
  · intro z
    rw [fderiv_fun_sum (fun a _ => (hC a).differentiable (by decide) z)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₁ a z)
  · intro z
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hC a).contDiffAt)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h₂ a z)
  intro white z w hQw hr
  have hInput (i : I) (y : Space3) :
      physicalTraceProbe S i y (rep z) = physicalTraceProbe S i y (frameRep w) := by
    simp only [physicalTraceProbe, ← pairAmp_translate_probe]
    rw [realFrame_pair_congr EventuallyEq.rfl hr]
  exact (physicalTrace_sum_contracted f c hf hC U white z w (fun a =>
    hTrace a white z w hQw (fun i y => (hInput (atSlot a i) y).trans (hP (atSlot a i) y w).symm))).2.2.1

end QG.Scalar.Fields

import QG.Scalar.Fields.Transfers.MovingHardSpectatorProjection
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinMomentum

/-! Total momentum cuts on the complete hard block before the soft
transfer. The cut acts on every spectator and on the active list. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private permModes_apply from QG.Boson.Removal
open private hardSpectatorAverage_integrable from QG.Scalar.Fields.Transfers.MovingHardSpectatorAverage
open private hardSpectatorAllTransfer_measurable hardSpectatorListDensity_integrable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
open private trialProductMomentum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

variable {B : Set Space3} (hB : MeasurableSet B)

private def hardMomentumEvent (h : ℝ) (j : ℕ) (B : Set Space3) : Set (Modes j) :=
  {p | (freeTotal h p.1).2 ∈ B}

include hB in
private theorem hardMomentumEvent_measurable (h : ℝ) (j : ℕ) :
    MeasurableSet (hardMomentumEvent h j B) :=
  hB.preimage (((ShellObservable.charge h).measurable j).snd.comp measurable_fst)

/-- The original full spatial-charge event on the labelled hard sector. -/
def hardMomentumCut (h : ℝ) (j : ℕ) : Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) :=
  hardModeCut (hardMomentumEvent_measurable hB h j)

private theorem hardMomentumCut_bose (h : ℝ) (j : ℕ) (u : Lp ℂ 2 (dm j)) :
    hardMomentumCut hB h j (hardBoseSymmetrizer j u) =
      hardBoseSymmetrizer j (hardMomentumCut hB h j u) := by
  apply hardModeCut_bose
  intro σ p
  simp only [hardMomentumEvent, mem_ofPred_eq, permModes_apply, freeTotal_space, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => h • p.1 i)]

theorem hardMomentumCut_regionBose (h : ℝ) (j : ℕ) (edge : ℝ) (u : Lp ℂ 2 (dm j)) :
    hardMomentumCut hB h j (hardRegionBose j edge u) =
      hardRegionBose j edge (hardMomentumCut hB h j u) := by
  rw [hardRegionBose, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hardMomentumCut_bose]
  congr 1
  apply Lp.ext
  let D := hardRegion_measurable j edge
  let M := hardMomentumEvent_measurable hB h j
  filter_upwards [hardModeCut_ae M (hardModeCut D u), hardModeCut_ae D u,
    hardModeCut_ae D (hardModeCut M u), hardModeCut_ae M u] with p h₁ h₂ h₃ h₄
  change hardModeCut M (hardModeCut D u) p = hardModeCut D (hardModeCut M u) p
  rw [h₁, h₃]
  by_cases hp : p ∈ hardMomentumEvent h j B <;> by_cases hD : p ∈ hardRegion j edge <;>
    simp only [indicator_of_mem, indicator_of_notMem, hp, hD, h₂, h₄, not_false_eq_true]

private theorem hardMomentumCut_translate (a l : ℕ) (h : ℝ) (q : Shell l)
    (u : HardSpectatorL2 a l) :
    hardMomentumCut hB h ((a+1)+l) (hardSpectatorTranslate a q u) =
    hardSpectatorTranslate a q (hardMomentumCut hB h ((a+1)+l) u) := by
  let M := hardMomentumEvent_measurable hB h ((a+1)+l)
  apply Lp.ext
  filter_upwards [hardModeCut_ae M (hardSpectatorTranslate a q u),
    hardSpectatorTranslate_ae a q u,
    hardSpectatorTranslate_ae a q (hardModeCut M u),
    (hardSpectatorShift_preserving a q).quasiMeasurePreserving.ae (hardModeCut_ae M u)]
    with p h₁ h₂ h₃ h₄
  change hardModeCut M (hardSpectatorTranslate a q u) p =
    hardSpectatorTranslate a q (hardModeCut M u) p
  rw [h₁, h₃, Function.comp_apply, h₄]
  have hmem : hardSpectatorShift a q p ∈ hardMomentumEvent h ((a+1)+l) B ↔
      p ∈ hardMomentumEvent h ((a+1)+l) B := by
    change (freeTotal h (hardSpectatorShift a q p).1).2 ∈ B ↔ (freeTotal h p.1).2 ∈ B
    rw [hardSpectatorShift_momentum]
  by_cases hp : p ∈ hardMomentumEvent h ((a+1)+l) B
  · rw [indicator_of_mem hp, indicator_of_mem (hmem.mpr hp)]
    exact h₂
  · simp only [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mp hp)]

/-- All atoms and all density transfers intertwine the same momentum cut. -/
theorem hardMomentumCut_separatedProduct (a l : ℕ) (h r : ℝ) (u : HardSpectatorL2 a l) :
    hardMomentumCut hB h ((a+1)+l) (hardSpectatorSeparatedProduct a l r u) =
      hardSpectatorSeparatedProduct a l r (hardMomentumCut hB h ((a+1)+l) u) := by
  let M := hardMomentumCut hB h ((a+1)+l)
  simp only [hardSpectatorSeparatedProduct, hardSpectatorAverage_apply]
  rw [← M.integral_comp_comm (hardSpectatorAverage_integrable
    (hardSpectatorAllTransfer_measurable r) (hardSpectatorListDensity_integrable l r) u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by
    dsimp only [M]
    rw [map_smul, hardMomentumCut_translate hB]

private def hardMomentumFibreEvent (h : ℝ) (l : ℕ) (B : Set Space3) :
    Set (Modes l × Space3) :=
  {z | z.2 + (freeTotal h z.1.1).2 ∈ B}

private theorem hardMomentumFibreEvent_append (c : Constants) (j l : ℕ)
    (z : Modes l × Shell j) (d : Spins j) :
    (Fin.append z.2 z.1.1, Fin.append d z.1.2) ∈ hardMomentumEvent c.hbar (j+l) B ↔
      z ∈ trialProductMomentum c j ⁻¹' hardMomentumFibreEvent c.hbar l B := by
  simp only [hardMomentumEvent, hardMomentumFibreEvent, mem_ofPred_eq, mem_preimage,
    trialProductMomentum, freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem hardMomentumCut_carrier_ae (c : Constants) (j l : ℕ)
    (u : Lp ℂ 2 (dm (j+l))) :
    ⇑(hardSpectatorCarrier j l (hardMomentumCut hB c.hbar (j+l) u)) =ᵐ[
      (dm l).prod (volume : Measure (Shell j))]
      (trialProductMomentum c j ⁻¹' hardMomentumFibreEvent c.hbar l B).indicator
        (hardSpectatorCarrier j l u) := by
  let M := hardMomentumEvent_measurable hB c.hbar (j+l)
  filter_upwards [hardSpectatorCarrier_ae j l (hardMomentumCut hB c.hbar (j+l) u),
    hardSpectatorCarrier_ae j l u, hardSpectatorCarrier_ae_pullback j l (hardModeCut_ae M u)]
    with z hz hu hc
  ext d
  rw [hz d]
  change hardModeCut M u (Fin.append z.2 z.1.1, Fin.append d z.1.2) = _
  rw [hc d]
  have h := hardMomentumFibreEvent_append (B := B) c j l z d
  by_cases hzB : z ∈ trialProductMomentum c j ⁻¹' hardMomentumFibreEvent c.hbar l B
  · rw [indicator_of_mem (h.mpr hzB), indicator_of_mem hzB, hu d]
  · rw [indicator_of_notMem (mt h.mp hzB), indicator_of_notMem hzB]
    rfl

variable {m n l : ℕ} {R C : ℝ} {E : Modes l → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (c : Constants) (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- The exact hard middle conserves total hard momentum, with the unchanged
spectators read in their original coordinates on each side. -/
theorem hardMomentumCut_cartesianRow (u : HardSpectatorL2 (n+1) l) :
    hardSpectatorCartesianRow c hE hR hmK hC hK
        (hardMomentumCut hB c.hbar ((n+2)+l) u) =
      hardMomentumCut hB c.hbar ((m+1)+l) (hardSpectatorCartesianRow c hE hR hmK hC hK u) := by
  let O := hardSpectatorCarrier (m+1) l
  let I := hardSpectatorCarrier (n+2) l
  let T := spatialTrialActiveSpinRow c (dm l) hE hR hmK hC hK 0
  apply O.injective
  change O (O.symm (T (I (hardMomentumCut hB c.hbar ((n+2)+l) u)))) =
    O (hardMomentumCut hB c.hbar ((m+1)+l) (O.symm (T (I u))))
  rw [O.apply_symm_apply]
  apply Lp.ext
  have hin := spatialTrialActiveSpinRow_momentumCut_ae c (dm l) hE hR hmK hC hK 0
    (hardMomentumFibreEvent c.hbar l B) (I u) (I (hardMomentumCut hB c.hbar ((n+2)+l) u))
    (hardMomentumCut_carrier_ae hB c (n+2) l u)
  have hout := hardMomentumCut_carrier_ae hB c (m+1) l (O.symm (T (I u)))
  rw [show hardSpectatorCarrier (m+1) l (O.symm (T (I u))) = T (I u) from O.apply_symm_apply _] at hout
  exact hin.trans hout.symm

/-- The Bose-normalized two-sided hard collision keeps the same Borel
spatial projection on the full incoming and outgoing hard sectors. -/
theorem hardMomentumCut_collisionBlock (r edge : ℝ) (u : HardSpectatorL2 (n+1) l) :
    hardSpectatorCollisionBlock r (hardRegionBose ((n+2)+l) edge)
        (hardRegionBose ((m+1)+l) edge) (hardSpectatorCartesianRow c hE hR hmK hC hK)
        (hardMomentumCut hB c.hbar ((n+2)+l) u) =
      hardMomentumCut hB c.hbar ((m+1)+l)
        (hardSpectatorCollisionBlock r (hardRegionBose ((n+2)+l) edge)
          (hardRegionBose ((m+1)+l) edge) (hardSpectatorCartesianRow c hE hR hmK hC hK) u) := by
  simp only [hardSpectatorCollisionBlock, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    ← hardMomentumCut_regionBose, ← hardMomentumCut_separatedProduct, hardMomentumCut_cartesianRow]

end QG.Scalar.Fields

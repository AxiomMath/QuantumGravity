import QG.Scalar.BlackHoles.Records.Release.ReleasedRemovalResidual

/-! Convert an exact pairing at the finite physical train prefix to the
measured coefficient pairing, with its original Fourier kernel. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Canonical.TrainTransfer
open QG.Boson

namespace QG.Scalar.Records

open RetainedTrain

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev PairModes := ↥(joinOnlyPart Q)
private abbrev pairMeasure (I : QG.Canonical.BH.Inputs B) (R : ℝ) : Measure ReleaseIndex :=
  (I.released.placement R).labelMeasure.prod volume

private theorem releasedPair_integrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    {K : Hilbert} (k : Lp K.E 2 μ) {g : α → K.E} (hg : MemLp g 2 μ) :
    Integrable (fun z => ⟪k z, g z⟫_ℂ) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) k (hg.toLp g)).congr
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz]

set_option maxHeartbeats 1700000 in
/-- The pointwise identity uses the actual finite reset column paired with
the original Fourier kernel lifted through the installed read. Integration on
the original release measure supplies the coefficient pairing and preserves
the squared row budget. -/
theorem releasedCappedRemoval_trainPrefix_le_of_pointwise_pairs {ι : Type} [Fintype ι]
    {K : Hilbert} (V : Run Q r)
    (U : Unitary (Register (PairModes (Q := Q))) (Register (PairModes (Q := Q))))
    (S₀ : Op (Register (PairModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    {g model : ReleaseIndex → x.H.E} (hg : MemLp g 2 (pairMeasure I R))
    (hModel : MemLp model 2 (pairMeasure I R))
    (Γ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (reset : Reset x Q.oldTrain.wave) (L : Iso x.H reset.carrier) (n : ℕ)
    (rows : ReleaseIndex → ι → K.E)
    (read : ReleaseIndex → (WithLp 2 (ι → K.E) →L[ℂ] x.H.E))
    (cost : ReleaseIndex → ℝ) {bound budget : ℝ} :
    let T := trainPrefixPullback Γ S β reset L n
    let gₙ := fun z => T (g z)
    let hₙ : MemLp gₙ 2 (pairMeasure I R) := T.comp_memLp' hg
    let residual := fun z => read z (WithLp.toLp 2 (rows z))
    (∀ᵐ z ∂pairMeasure I R, ‖read z‖ ≤ bound) →
    (∀ᵐ z ∂pairMeasure I R, (∑ a, ‖rows z a‖ ^ 2) ≤ cost z) →
    AEStronglyMeasurable residual (pairMeasure I R) →
    (∀ a j, ∀ᵐ z ∂pairMeasure I R,
      ⟪L (releasedCappedKernel V U I a j z), resetFinish_trainPrefix Γ S β reset (g z) n⟫_ℂ -
        ⟪releasedCappedKernel V U I a j z, model z⟫_ℂ =
          ⟪releasedCappedKernel V U I a j z, residual z⟫_ℂ) →
    (∫⁻ z, ENNReal.ofReal (bound ^ 2 * cost z) ∂pairMeasure I R) ≤ ENNReal.ofReal budget →
    0 ≤ budget →
    (∑ a, ‖S₀ (releasedCappedRemoval V U I (I.released.fourier R true (hₙ.toLp gₙ)) a -
      releasedCappedRemoval V U I (I.released.fourier R true (hModel.toLp model)) a)‖ ^ 2) ≤
      (‖S₀‖ ^ 2 * V.oldReceipt.cap) * budget := by
  intro T gₙ hₙ residual hRead hRows hMeas hPoint hCost hBudget
  refine releasedCappedRemoval_le_of_residual_rows V U S₀ I hₙ
    (releasedCappedRemoval V U I (I.released.fourier R true (hModel.toLp model)))
    rows read cost hRead hRows hMeas ?_ hCost hBudget
  intro a j
  let k := releasedCappedKernel V U I a j
  have hp : (fun z => ⟪k z, gₙ z⟫_ℂ - ⟪k z, model z⟫_ℂ) =ᵐ[pairMeasure I R]
      (fun z => ⟪k z, residual z⟫_ℂ) := by
    filter_upwards [hPoint a j] with z hz
    change ⟪k z, L.toContinuousLinearMap.adjoint
      (resetFinish_trainPrefix Γ S β reset (g z) n)⟫_ℂ -
        ⟪k z, model z⟫_ℂ = ⟪k z, residual z⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hz
  have hInt := integral_congr_ae hp
  rw [integral_sub (releasedPair_integrable k hₙ) (releasedPair_integrable k hModel)] at hInt
  rw [releasedCappedRemoval_section_entry V U I hModel a j]
  congr 1
  change (∫ z, ⟪k z, model z⟫_ℂ ∂pairMeasure I R) =
    (∫ z, ⟪k z, gₙ z⟫_ℂ ∂pairMeasure I R) -
      ∫ z, ⟪k z, residual z⟫_ℂ ∂pairMeasure I R
  rw [← hInt, sub_sub_cancel]

end QG.Scalar.Records

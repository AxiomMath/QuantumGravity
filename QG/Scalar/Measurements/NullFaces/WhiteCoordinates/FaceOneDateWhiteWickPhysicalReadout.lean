import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReferenceRow

/-! Identification of the literal uncut readout with the installed shear pair. -/

noncomputable section

open Filter MeasureTheory QG.Recognition QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate InnerProductSpace
open QG.Boson.TensorTests (screenCoordinate screenCoordinate_pair)
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Evaporation.TerminalContractedShellMembership QG.Scalar.Evaporation.TerminalMarkedKernel
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1500000
set_option maxRecDepth 1024

open private screenCoordinate_norm_le physicalKernel_pair from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
open private tensor tensor_mem from QG.Boson.PlaneSquare

/-- Complementary screen readout on the second outgoing momentum. -/
def whiteWickScreenSecond (F : SpinPair → Plane → ℂ) (i : SpinPair) (q : Plane) : ℂ :=
  ∑ b : Component, F (i.1, b) q * screenCoordinate b q.2 i.2

private theorem screenSecond_memLp {F : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 volume) (i : SpinPair) :
    MemLp (whiteWickScreenSecond F i) 2 volume := by
  refine memLp_finsetSum (f := fun b q => F (i.1, b) q * screenCoordinate b q.2 i.2)
    Finset.univ fun b _ => ?_
  refine (hF (i.1, b)).of_le ((hF (i.1, b)).aestronglyMeasurable.mul
    ((QG.Boson.TensorTests.measurable_screenCoordinate b i.2).comp
      measurable_snd).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le b i.2 q.2)

private theorem screenSecond_pair {F : SpinPair → Plane → ℂ} (q : Plane) (i : Component)
    {w : Fibre} (hq : q.2 ≠ 0) (hw : Screen q.2 w) :
    (∑ b, conj (whiteWickScreenSecond F (i, b) q) * w b) =
      ∑ b, conj (F (i, b) q) * w b := by
  simp only [whiteWickScreenSecond, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, screenCoordinate_pair hq hw]

/-- The second screen preserves the physical Hilbert representative as well. -/
theorem whiteWickPhysicalKernel_screenSecond (b : WhiteBasis) (F : SpinPair → Plane → ℂ)
    (hF : ∀ i, MemLp (F i) 2 volume) :
    physicalKernel b (packKernel (whiteWickScreenSecond F)) = physicalKernel b (packKernel F) := by
  refine tensor2_ext (E := realFrameSpace) fun y z => ?_
  have h₁ := physicalKernel_pair b (whiteWickScreenSecond F) (screenSecond_memLp hF) y z
  have h₂ := physicalKernel_pair b F hF y z
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply congrArg Complex.re
  let t (i : SpinPair) := tensor (fun k => frameRep y k i.1) (fun p => frameRep z p i.2)
  have ht (i : SpinPair) : MemLp (t i) 2 volume :=
    tensor_mem ((frameRep_real y).1.1 _) ((frameRep_real z).1.1 _)
  let g (B : SpinPair → Plane → ℂ) (i : SpinPair) (q : Plane) :=
    conj (B i q) * (frameRep y q.1 i.1 * frameRep z q.2 i.2)
  have hInt (B : SpinPair → Plane → ℂ) (hB : ∀ i, MemLp (B i) 2 volume) (i : SpinPair) :
      Integrable (g B i) := (hB i).star.integrable_mul (ht i)
  change (∑ i, ∫ q, g (whiteWickScreenSecond F) i q) = ∑ i, ∫ q, g F i q
  refine (integral_finsetSum Finset.univ (fun i _ => hInt _ (screenSecond_memLp hF) i)).symm.trans
    (Eq.trans (integral_congr_ae ?_) (integral_finsetSum Finset.univ (fun i _ => hInt F hF i)))
  have hSnd : Measure.QuasiMeasurePreserving Prod.snd (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hSnd.ae (frameRep_real z).1.2,
    hSnd.ae (Measure.ae_ne (volume : Measure Space3) (0 : Space3))] with q hq hne
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [g]
  simp_rw [← mul_left_comm (frameRep y q.1 i), ← Finset.mul_sum,
    screenSecond_pair q i hne hq]

private theorem screenCoordinate_conj (a b : Component) (k : Space3) :
    conj (screenCoordinate a k b) = screenCoordinate a k b := by
  rcases a with ⟨a, a'⟩ | a <;> rcases b with ⟨b, b'⟩ | b <;>
    simp [screenCoordinate, apply_ite (starRingEnd ℂ)]

private theorem screened_contractedMomentum {c : Constants} (A : Shear c) (x : realFrameSpace)
    (q : Plane) (i j : Component) :
    whiteWickScreenSecond (screenFirst (contractedMomentum A x)) (i, j) q =
      conj (∑ a : Spins 3, screenCoordinate (a 1) q.1 i * screenCoordinate (a 2) q.2 j *
        firstLeg (a 0) (fun k => A.K k a) (frameRep x) q) := by
  simp only [whiteWickScreenSecond, screenFirst, contractedMomentum, map_sum, map_mul,
    screenCoordinate_conj, Finset.sum_mul]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (a 2)]
  · rw [Finset.sum_eq_single (a 1)]
    · simp only [ite_true]
      ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · simp

private theorem packKernel_ae {F G : SpinPair → Plane → ℂ}
    (hG : ∀ i, MemLp (G i) 2 volume) (hFG : ∀ i, F i =ᵐ[volume] G i) :
    packKernel F = packKernel G := by
  unfold packKernel
  congr 1
  funext i
  have hFi := (hG i).ae_eq (hFG i).symm
  exact Lp.ext ((sqCoe hFi).trans ((hFG i).trans (sqCoe (hG i)).symm))

private theorem fullSymbol_physicalKernel_of_symbol {c : Constants} (B : Shear c)
    (b : WhiteBasis) (cut : ShearCut) (hBK : B.K = actualSymbol c cut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (x : realFrameSpace)
    (hx : frameRep x =ᵐ[volume] gatedCollarMomentum (L/2) (2*u) (L^2/2) K ℓ g) :
    physicalKernel b (packKernel (fun i q => conj
      (whiteWickBilateralReadout c.hbar q (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q)
        i.1 i.2))) = shearKernel B b x := by
  let F := contractedMomentum B x
  have hF : ∀ i, MemLp (F i) 2 volume := contractedMomentum_memLp B x
  have hFst : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_fst
  have hSnd : Measure.QuasiMeasurePreserving Prod.snd (volume : Measure Plane)
      (volume : Measure Space3) := Measure.quasiMeasurePreserving_snd
  have h₁ : ∀ᵐ q : Plane ∂volume, q.1 ≠ 0 := hFst.ae (Measure.ae_ne (volume : Measure Space3) 0)
  have h₂ : ∀ᵐ q : Plane ∂volume, q.2 ≠ 0 := hSnd.ae (Measure.ae_ne (volume : Measure Space3) 0)
  have hIn := plane_leg_congr hx 2
  have hRead (i : SpinPair) : (fun q => conj
      (whiteWickBilateralReadout c.hbar q (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q)
        i.1 i.2)) =ᵐ[volume] whiteWickScreenSecond (screenFirst F) i := by
    filter_upwards [h₁, h₂, hIn] with q hq₁ hq₂ hq
    change conj (whiteWickBilateralReadout c.hbar q
      (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q) i.1 i.2) =
      whiteWickScreenSecond (screenFirst (contractedMomentum B x)) (i.1, i.2) q
    rw [whiteWickCauchyPair_fullSymbol_readout c cut u L K ℓ g hq₁ hq₂,
      screened_contractedMomentum B x q i.1 i.2, hBK]
    simp only [firstLeg]
    change frameRep x (-q.1 - q.2) =
      gatedCollarMomentum (L/2) (2*u) (L^2/2) K ℓ g (-q.1 - q.2) at hq
    rw [hq]
  have hPack := packKernel_ae (screenSecond_memLp (screenFirst_memLp hF)) hRead
  calc
    _ = physicalKernel b (packKernel (whiteWickScreenSecond (screenFirst F))) :=
      congrArg (physicalKernel b) hPack
    _ = physicalKernel b (packKernel (screenFirst F)) :=
      whiteWickPhysicalKernel_screenSecond b _ (screenFirst_memLp hF)
    _ = physicalKernel b (packKernel F) := physicalKernel_screenFirst b F hF
    _ = _ := physicalKernel_contractedMomentum B b x

/-- Conjugating the exact uncut bilateral readout gives the Cartesian
representative for the installed shear contracted against the same lift. -/
theorem whiteWickCauchyPair_fullSymbol_physicalKernel {c : Constants} (A : Shear c) (b : WhiteBasis)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (x : realFrameSpace)
    (hx : frameRep x =ᵐ[volume] gatedCollarMomentum (L/2) (2*u) (L^2/2) K ℓ g) :
    physicalKernel b (packKernel (fun i q => conj
      (whiteWickBilateralReadout c.hbar q (whiteWickCauchyPair_fullSymbol c A.cut u L K ℓ g q)
        i.1 i.2))) = shearKernel A b x := by
  obtain ⟨B, _, hBK, _, hShear⟩ := exists_actualShear A
  exact (fullSymbol_physicalKernel_of_symbol B b A.cut hBK u L K ℓ g x hx).trans (hShear b x)

end QG.Scalar.Laboratory

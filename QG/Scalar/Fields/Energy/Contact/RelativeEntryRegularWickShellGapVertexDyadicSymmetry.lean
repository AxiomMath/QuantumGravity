import QG.Scalar.Fields.Occupation.Frames
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import QG.Boson.Parity

/-! Spatial rotation averaging, scalar parity, and the odd momentum conjugation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private countUnitary_continuous_apply from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

variable {H : Hilbert}

/-- The strong orbit uses a spatial rotation and its inverse on the
original Hilbert space. -/
def wickVertexDyadic_rotationOrbit (V : Rotation → Unitary H H) (T : Op H)
    (v : H.E) (g : Rotation) : H.E :=
  V g (T ((V g).symm v))

private theorem wickVertexDyadic_rotation_integrable (V : Rotation → Unitary H H)
    (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) (v : H.E) :
    Integrable (wickVertexDyadic_rotationOrbit V T v) rotationHaar := by
  have hCont : Continuous (wickVertexDyadic_rotationOrbit V T v) :=
    countUnitary_continuous_apply hV (T.continuous.comp (hInv v))
  refine (integrable_const (‖T‖ * ‖v‖)).mono' hCont.aestronglyMeasurable ?_
  exact ae_of_all _ fun g => by
    unfold wickVertexDyadic_rotationOrbit
    rw [(V g).norm_map]
    simpa only [(V g).symm.norm_map] using T.le_opNorm ((V g).symm v)

private theorem wickVertexDyadic_rotation_bound (V : Rotation → Unitary H H)
    (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) (v : H.E) :
    ‖∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar‖ ≤ ‖T‖ * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := wickVertexDyadic_rotation_integrable V hV hInv T v
  calc
    _ ≤ ∫ _ : Rotation, ‖T‖ * ‖v‖ ∂rotationHaar := by
      apply integral_mono h.norm (integrable_const _)
      intro g
      change ‖wickVertexDyadic_rotationOrbit V T v g‖ ≤ ‖T‖ * ‖v‖
      unfold wickVertexDyadic_rotationOrbit
      rw [(V g).norm_map]
      simpa only [(V g).symm.norm_map] using T.le_opNorm ((V g).symm v)
    _ = _ := by simp

/-- The spatial conjugation average uses the normalized Haar law on the
same `SO(3)` as the frame integrations. The chosen representation enters
through its strongly continuous action and inverse action. -/
def wickVertexDyadic_rotationAverage (V : Rotation → Unitary H H)
    (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) : Op H := by
  let A : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar
      map_add' := fun u v => by
        simp only [wickVertexDyadic_rotationOrbit, map_add]
        exact integral_add (wickVertexDyadic_rotation_integrable V hV hInv T u)
          (wickVertexDyadic_rotation_integrable V hV hInv T v)
      map_smul' := fun z v => by
        simp only [wickVertexDyadic_rotationOrbit, map_smul, RingHom.id_apply]
        exact integral_smul z _ }
  exact A.mkContinuous ‖T‖ (wickVertexDyadic_rotation_bound V hV hInv T)

theorem wickVertexDyadic_rotationAverage_norm (V : Rotation → Unitary H H)
    (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) :
    ‖wickVertexDyadic_rotationAverage V hV hInv T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (wickVertexDyadic_rotation_bound V hV hInv T)

private def wickVertexDyadic_signConjugate (S : Sectors H) (T : Op H) : Op H :=
  S.sign.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp S.sign.toContinuousLinearEquiv.toContinuousLinearMap)

private def wickVertexDyadic_mateConjugate (S : Sectors H) (T : Op H) : Op H := by
  let A : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => S.mate (T (S.mate v))
      map_add' := fun u v => by rw [S.mate_add, map_add, S.mate_add]
      map_smul' := fun z v => by
        simp only [S.mate_smul, map_smul, RingHom.id_apply, starRingEnd_self_apply] }
  exact A.mkContinuous ‖T‖ fun v => by
    change ‖S.mateEquiv (T (S.mateEquiv v))‖ ≤ ‖T‖ * ‖v‖
    rw [S.mateEquiv.norm_map]
    simpa only [S.mateEquiv.norm_map] using T.le_opNorm (S.mateEquiv v)

private theorem wickVertexDyadic_signConjugate_norm (S : Sectors H) (T : Op H) :
    ‖wickVertexDyadic_signConjugate S T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖S.sign (T (S.sign v))‖ ≤ _
  rw [S.sign.norm_map]
  simpa only [S.sign.norm_map] using T.le_opNorm (S.sign v)

private theorem wickVertexDyadic_mateConjugate_norm (S : Sectors H) (T : Op H) :
    ‖wickVertexDyadic_mateConjugate S T‖ ≤ ‖T‖ := by
  unfold wickVertexDyadic_mateConjugate
  apply LinearMap.mkContinuous_norm_le _ (norm_nonneg _)

/-- The prescribed symmetry projection for the translated shell. It uses
scalar-even and momentum-reversing conjugation-odd parts after Haar
averaging and before the ordered spectral cut averages. -/
def wickVertexDyadic_symmetryProjection (S : Sectors H) (V : Rotation → Unitary H H)
    (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) : Op H :=
  let A := wickVertexDyadic_rotationAverage V hV hInv T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  (2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)

/-- Haar conjugation followed by both prescribed projections has norm at
most one on the original Hilbert operator norm. -/
theorem wickVertexDyadic_symmetryProjection_norm (S : Sectors H)
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) :
    ‖wickVertexDyadic_symmetryProjection S V hV hInv T‖ ≤ ‖T‖ := by
  let A := wickVertexDyadic_rotationAverage V hV hInv T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hTwo : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num [norm_inv]
  have hB : ‖B‖ ≤ ‖A‖ := by
    unfold B
    rw [norm_smul, hTwo]
    linarith [norm_add_le A (wickVertexDyadic_signConjugate S A), wickVertexDyadic_signConjugate_norm S A]
  change ‖(2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)‖ ≤ _
  rw [norm_smul, hTwo]
  have hC := norm_sub_le B (wickVertexDyadic_mateConjugate S B)
  have hD := wickVertexDyadic_mateConjugate_norm S B
  have hA := wickVertexDyadic_rotationAverage_norm V hV hInv T
  linarith


/-- Any common diagonal zero block is preserved by the prescribed
symmetry projection. The rotation family and the two involutions need
only commute with the two indicated projections. -/
theorem wickVertexDyadic_symmetryProjection_zeroBlock (S : Sectors H)
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T P Q : Op H)
    (hRT : ∀ g v, P (V g v) = V g (P v))
    (hRB : ∀ g v, (V g).symm (Q v) = Q ((V g).symm v))
    (hSP : ∀ v, P (S.sign v) = S.sign (P v))
    (hSQ : ∀ v, S.sign (Q v) = Q (S.sign v))
    (hMP : ∀ v, P (S.mate v) = S.mate (P v))
    (hMQ : ∀ v, S.mate (Q v) = Q (S.mate v))
    (hZero : P.comp (T.comp Q) = 0) :
    P.comp ((wickVertexDyadic_symmetryProjection S V hV hInv T).comp Q) = 0 := by
  let A := wickVertexDyadic_rotationAverage V hV hInv T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hZ (v : H.E) : P (T (Q v)) = 0 := DFunLike.congr_fun hZero v
  have hA (v : H.E) : P (A (Q v)) = 0 := by
    change P (∫ g, wickVertexDyadic_rotationOrbit V T (Q v) g ∂rotationHaar) = 0
    have hInt : P (∫ g, wickVertexDyadic_rotationOrbit V T (Q v) g ∂rotationHaar) =
        ∫ g, P (wickVertexDyadic_rotationOrbit V T (Q v) g) ∂rotationHaar :=
      ((P.restrictScalars ℝ).integral_comp_comm
        (wickVertexDyadic_rotation_integrable V hV hInv T (Q v))).symm
    rw [hInt]
    have hF : (fun g => P (wickVertexDyadic_rotationOrbit V T (Q v) g)) = fun _ => 0 := by
      funext g
      unfold wickVertexDyadic_rotationOrbit
      rw [hRT, hRB, hZ, map_zero]
    rw [hF, integral_zero]
  have hS (v : H.E) : P (wickVertexDyadic_signConjugate S A (Q v)) = 0 := by
    change P (S.sign (A (S.sign (Q v)))) = 0
    rw [hSP, hSQ, hA, map_zero]
  have hB (v : H.E) : P (B (Q v)) = 0 := by
    unfold B
    rw [smul_apply, add_apply, map_smul, map_add, hA, hS, add_zero, smul_zero]
  have hMateZero : S.mate (0 : H.E) = 0 := S.mateEquiv.map_zero
  ext v
  change P (((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)) (Q v)) = 0
  rw [smul_apply, map_smul, sub_apply, map_sub, hB]
  change (2⁻¹ : ℂ) • (0 - P (S.mate (B (S.mate (Q v))))) = 0
  rw [hMP, hMQ, hB, hMateZero, sub_zero, smul_zero]

/-- The scalar and momentum-reversing parity identities hold for the whole Haar average,
including arbitrary spectators. -/
theorem wickVertexDyadic_symmetryProjection_parity (S : Sectors H)
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) :
    let Z := wickVertexDyadic_symmetryProjection S V hV hInv T
    ∀ v, S.sign (Z v) = Z (S.sign v) ∧ S.mate (Z v) = -Z (S.mate v) := by
  intro Z v
  let A := wickVertexDyadic_rotationAverage V hV hInv T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hB (u : H.E) : S.sign (B u) = B (S.sign u) := by
    change S.sign ((2⁻¹ : ℂ) • (A u + S.sign (A (S.sign u)))) =
      (2⁻¹ : ℂ) • (A (S.sign u) + S.sign (A (S.sign (S.sign u))))
    rw [map_smul, map_add, S.sign_sq, S.sign_sq, add_comm]
  have hEval (u : H.E) : Z u = (2⁻¹ : ℂ) • (B u - S.mate (B (S.mate u))) := rfl
  constructor
  · rw [hEval, hEval, map_smul, map_sub, hB]
    rw [← S.sign_commutes (B (S.mate v)), hB, ← S.sign_commutes v]
  · have hSub (x y : H.E) : S.mate (x-y) = S.mate x - S.mate y := S.mateEquiv.map_sub x y
    rw [hEval, hEval, S.mate_smul, hSub, S.mate_sq, S.mate_sq]
    have hReal : conj (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by rw [map_inv₀, map_ofNat]
    rw [hReal, ← smul_neg, neg_sub]

end QG.Scalar.Fields

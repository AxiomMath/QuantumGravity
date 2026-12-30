import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairAmplitude
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBalanced
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBankCompression

/-! The original occupation compression on the selected paired columns
inherits their rigid-motion and rapid opposite-bank estimates. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPairCompression

open PressureFillingPairedPolar (pairHilbert side finiteMate finiteMate_involutive pairMate pairMate_side)
open PressureFillingPairAmplitude (BankIndex bankVec bankCoordinates bankCoordinates_basis
  bankAmplitude bankAmplitude_valid bankAmplitude_pair bankAmplitude_wave bankAmplitude_mate)
open PressureFillingOneParticle (screened embed)
open PressureFillingRigidMotion (embed_rotation_translation_mate)
open PressureFillingNeutralSpectral (rotation translation rotationTrace)
open PressureFillingPhysicalBalanced (motionCompression motionCompression_entry_single
  occupation_single_eq motionCompression_entry motionCompression_contraction motionAmp
  balanced_word_order rotationTrace_balanced_lower rotationTrace_near_one)
open PressureFillingBankCompression (leftBank rightBank leftBank_basis rightBank_basis
  bankDiagonal bankDiagonal_cross_norm bankDiagonal_contraction bankDiagonal_entry)
open PressureFillingBalancedTrace (pairedOccupationMatrix)
open private occupationList from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {H : Hilbert} [FiniteDimensional ℂ H.E]
local notation "Idx" => Fin (Module.finrank ℂ H.E)
local notation "Coord" => EuclideanSpace ℂ Idx
local notation "Both" => EuclideanSpace ℂ (BankIndex H)

private theorem coords_left (u : Coord) :
    bankCoordinates H (leftBank (β := Idx) u) =
      side H false ((stdOrthonormalBasis ℂ H.E).repr.symm u) := by
  let b := EuclideanSpace.basisFun Idx ℂ
  let L : Coord →ₗ[ℂ] (pairHilbert H).E :=
    (bankCoordinates H).toLinearMap.comp leftBank.toLinearMap
  let R : Coord →ₗ[ℂ] (pairHilbert H).E :=
    (side H false).toLinearMap.comp (stdOrthonormalBasis ℂ H.E).repr.symm.toLinearEquiv.toLinearMap
  have h : L = R := by
    apply b.toBasis.ext
    intro j
    change bankCoordinates H (leftBank (β := Idx) (b j)) =
      side H false ((stdOrthonormalBasis ℂ H.E).repr.symm (b j))
    rw [leftBank_basis, bankCoordinates_basis]
    change side H false (stdOrthonormalBasis ℂ H.E j) = _
    have hj : (stdOrthonormalBasis ℂ H.E).repr.symm (b j) =
        stdOrthonormalBasis ℂ H.E j := by
      rw [show b j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply Idx ℂ j]
      exact (stdOrthonormalBasis ℂ H.E).repr_symm_single j
    exact congrArg (side H false) hj.symm
  exact DFunLike.congr_fun h u

private theorem coords_right (u : Coord) :
    bankCoordinates H (rightBank (α := Idx) u) =
      side H true ((stdOrthonormalBasis ℂ H.E).repr.symm u) := by
  let b := EuclideanSpace.basisFun Idx ℂ
  let L : Coord →ₗ[ℂ] (pairHilbert H).E :=
    (bankCoordinates H).toLinearMap.comp rightBank.toLinearMap
  let R : Coord →ₗ[ℂ] (pairHilbert H).E :=
    (side H true).toLinearMap.comp (stdOrthonormalBasis ℂ H.E).repr.symm.toLinearEquiv.toLinearMap
  have h : L = R := by
    apply b.toBasis.ext
    intro j
    change bankCoordinates H (rightBank (α := Idx) (b j)) =
      side H true ((stdOrthonormalBasis ℂ H.E).repr.symm (b j))
    rw [rightBank_basis, bankCoordinates_basis]
    change side H true (stdOrthonormalBasis ℂ H.E j) = _
    have hj : (stdOrthonormalBasis ℂ H.E).repr.symm (b j) =
        stdOrthonormalBasis ℂ H.E j := by
      rw [show b j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply Idx ℂ j]
      exact (stdOrthonormalBasis ℂ H.E).repr_symm_single j
    exact congrArg (side H true) hj.symm
  exact DFunLike.congr_fun h u

variable {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
variable (W : Iso (pairHilbert H) x.H) (S : (pairHilbert H).E →ₗᵢ[ℂ] screened)
variable (hS : ∀ u, embed x ha (S u) = W u)
include hS

local notation "V" => W.comp (bankCoordinates H)
local notation "AmpBank" => bankAmplitude a S
local notation "AmpValid" => bankAmplitude_valid ha S
local notation "AmpOrthogonal" => bankAmplitude_pair ha S

private theorem degreeOne_column (i : BankIndex H) :
    QG.Scalar.Microscopic.visitOccupationVector (QG.Scalar.Microscopic.visitSectors x)
      AmpBank AmpValid AmpOrthogonal (Finsupp.single i 1) = W (bankVec H i) := by
  obtain ⟨hw, hz⟩ := bankAmplitude_wave x ha W S hS i
  exact occupation_single_eq x AmpBank AmpValid AmpOrthogonal i _ hw hz

set_option maxHeartbeats 600000 in
/-- The coefficient compression is exactly the compression of the
original Fock motion to the installed pair. -/
theorem compression_eq (q : VacancySO3 × Space3) :
    let U : Unitary x.H x.H := (translation x q.2).trans (rotation x q.1)
    motionCompression c q AmpBank AmpValid AmpOrthogonal =
      (V).toContinuousLinearMap.adjoint.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (V).toContinuousLinearMap) := by
  intro U
  let b := EuclideanSpace.basisFun (BankIndex H) ℂ
  let M := (V).toContinuousLinearMap.adjoint.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (V).toContinuousLinearMap)
  let T := motionCompression c q AmpBank AmpValid AmpOrthogonal
  change T = M
  have h : T.toLinearMap = M.toLinearMap := by
    apply b.toBasis.ext
    intro j
    change T (b j) = M (b j)
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    change ⟪b i, T (b j)⟫_ℂ = ⟪b i, (V).toContinuousLinearMap.adjoint (U (V (b j)))⟫_ℂ
    rw [(V).toContinuousLinearMap.adjoint_inner_right]
    change ⟪b i, T (b j)⟫_ℂ = ⟪W (bankCoordinates H (b i)),
      rotation x q.1 (translation x q.2 (W (bankCoordinates H (b j))))⟫_ℂ
    rw [bankCoordinates_basis, bankCoordinates_basis, ← degreeOne_column x ha W S hS i,
      ← degreeOne_column x ha W S hS j]
    exact motionCompression_entry_single x q AmpBank AmpValid AmpOrthogonal i j
  exact ContinuousLinearMap.ext fun u => DFunLike.congr_fun h u

omit [FiniteDimensional ℂ H.E] in
private theorem motionComm (q : VacancySO3 × Space3) (u : (pairHilbert H).E) :
    rotation x q.1 (translation x q.2 (x.θ.boundary.symmetry.mate (W u))) =
      x.θ.boundary.symmetry.mate (rotation x q.1 (translation x q.2 (W u))) := by
  rw [← hS]
  exact embed_rotation_translation_mate x ha q.1 q.2 (S u)

private theorem reverse_cross (q : VacancySO3 × Space3) {e : ℝ}
    (hMate : ∀ u, W (pairMate (finiteMate H) (finiteMate_involutive H) u) = x.θ.boundary.symmetry.mate (W u))
    (hCross : ∀ u v, ‖⟪W (side H false u), rotation x q.1
      (translation x q.2 (W (side H true v)))⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖) (u v : H.E) :
    ‖⟪W (side H true u), rotation x q.1 (translation x q.2 (W (side H false v)))⟫_ℂ‖ ≤
      e * ‖u‖ * ‖v‖ := by
  have hm (b : Bool) (w : H.E) :
      W (side H (!b) w) = x.θ.boundary.symmetry.mate (W (side H b (finiteMate H w))) := by
    rw [← hMate, pairMate_side, finiteMate_involutive]
  change ‖⟪W (side H (!false) u),
    rotation x q.1 (translation x q.2 (W (side H (!true) v)))⟫_ℂ‖ ≤ _
  rw [hm false, hm true, motionComm x ha W S hS, x.θ.boundary.symmetry.anti, Complex.norm_conj]
  simpa only [(finiteMate H).norm_map] using hCross (finiteMate H u) (finiteMate H v)

set_option maxHeartbeats 600000 in
/-- The diagonal blocks are contractions, their entries are the same
physical amplitude pairings, and the omitted cross blocks carry the
original error. The full compression inherits the same motion offset. -/
theorem compression_bounds (q : VacancySO3 × Space3) {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hMate : ∀ u, W (pairMate (finiteMate H) (finiteMate_involutive H) u) = x.θ.boundary.symmetry.mate (W u))
    (hCross : ∀ u v, ‖⟪W (side H false u), rotation x q.1
      (translation x q.2 (W (side H true v)))⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖)
    (hOffset : ∀ u, ‖rotation x q.1 (translation x q.2 (W u)) - W u‖ ≤ d * ‖W u‖) :
    let T := motionCompression c q AmpBank AmpValid AmpOrthogonal
    let B := EuclideanSpace.basisFun (BankIndex H) ℂ
    let L : Matrix Idx Idx ℂ := Matrix.of fun i j => pairAmp
      (AmpBank (Sum.inl i)) (motionAmp c q (AmpBank (Sum.inl j)))
    let R : Matrix Idx Idx ℂ := Matrix.of fun i j => pairAmp
      (AmpBank (Sum.inr i)) (motionAmp c q (AmpBank (Sum.inr j)))
    ‖T - 1‖ ≤ d ∧ ‖bankDiagonal T‖ ≤ 1 ∧ ‖T - bankDiagonal T‖ ≤ e ∧
      ∀ i j, ⟪B i, bankDiagonal T (B j)⟫_ℂ = pairedOccupationMatrix L R i j := by
  intro T B L R
  let U : Unitary x.H x.H := (translation x q.2).trans (rotation x q.1)
  have hT : T = (V).toContinuousLinearMap.adjoint.comp
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (V).toContinuousLinearMap) := compression_eq x ha W S hS q
  have hRead (u v : Both) : ⟪u,T v⟫_ℂ = ⟪V u, U (V v)⟫_ℂ := by
    rw [hT]
    exact (V).toContinuousLinearMap.adjoint_inner_right _ _
  refine ⟨?_, bankDiagonal_contraction T (motionCompression_contraction q AmpBank AmpValid AmpOrthogonal),
    bankDiagonal_cross_norm T he ?_ ?_, ?_⟩
  · apply (T - 1).opNorm_le_bound hd
    intro u
    have hV : (V).toContinuousLinearMap.adjoint (V u) = u := by
      apply ext_inner_left ℂ
      intro v
      rw [(V).toContinuousLinearMap.adjoint_inner_right]
      exact (V).inner_map_map _ _
    have hDiff : T u - u = (V).toContinuousLinearMap.adjoint (U (V u) - V u) := by
      rw [hT, map_sub]
      change (V).toContinuousLinearMap.adjoint (U (V u)) - u =
        (V).toContinuousLinearMap.adjoint (U (V u)) - (V).toContinuousLinearMap.adjoint (V u)
      rw [hV]
    change ‖T u - u‖ ≤ _
    rw [hDiff]
    have hNorm : ‖(V).toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (V).norm_toContinuousLinearMap_le
    exact ((V).toContinuousLinearMap.adjoint.le_of_opNorm_le hNorm _).trans
      (by
        rw [one_mul]
        change ‖rotation x q.1 (translation x q.2 (W (bankCoordinates H u))) -
          W (bankCoordinates H u)‖ ≤ d * ‖u‖
        have hNormW : ‖W (bankCoordinates H u)‖ = ‖u‖ := (V).norm_map u
        simpa only [hNormW] using hOffset (bankCoordinates H u))
  · intro u v
    rw [hRead]
    change ‖⟪W (bankCoordinates H (leftBank u)), U (W (bankCoordinates H (rightBank v)))⟫_ℂ‖ ≤ _
    rw [coords_left, coords_right]
    change ‖⟪_, rotation x q.1 (translation x q.2 _)⟫_ℂ‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using hCross
      ((stdOrthonormalBasis ℂ H.E).repr.symm u) ((stdOrthonormalBasis ℂ H.E).repr.symm v)
  · intro v u
    rw [hRead]
    change ‖⟪W (bankCoordinates H (rightBank v)), U (W (bankCoordinates H (leftBank u)))⟫_ℂ‖ ≤ _
    rw [coords_right, coords_left]
    change ‖⟪_, rotation x q.1 (translation x q.2 _)⟫_ℂ‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using reverse_cross x ha W S hS q hMate hCross
      ((stdOrthonormalBasis ℂ H.E).repr.symm v) ((stdOrthonormalBasis ℂ H.E).repr.symm u)
  · intro i j
    have h := bankDiagonal_entry T i j
    simpa only [B, L, R, T, motionCompression_entry] using h

/-- One physical pair supplies both trace estimates for every product
menu of equal-degree balanced occupations. The same original trace has a
cross-block lower bound and a degree-scaled offset from one. -/
theorem balanced_pair_trace (q : VacancySO3 × Space3) {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hMate : ∀ u, W (pairMate (finiteMate H) (finiteMate_involutive H) u) = x.θ.boundary.symmetry.mate (W u))
    (hCross : ∀ u v, ‖⟪W (side H false u), rotation x q.1
      (translation x q.2 (W (side H true v)))⟫_ℂ‖ ≤ e * ‖u‖ * ‖v‖)
    (hOffset : ∀ u, ‖rotation x q.1 (translation x q.2 (W u)) - W u‖ ≤ d * ‖W u‖)
    {I : Type} [Fintype I] [Nonempty I] {n : ℕ} (occ : I → Idx →₀ ℕ)
    (hDegree : ∀ i, (occupationList (occ i)).length = n) :
    let v (p : I × I) := QG.Scalar.Microscopic.visitOccupationVector (QG.Scalar.Microscopic.visitSectors x)
      AmpBank AmpValid AmpOrthogonal ((occ p.1).sumElim (occ p.2))
    (-( 2 * n : ℝ) * e) ≤ rotationTrace x v q ∧ |rotationTrace x v q - 1| ≤ (2 * n : ℝ) * d := by
  intro v
  let T := motionCompression c q AmpBank AmpValid AmpOrthogonal
  obtain ⟨hId, hD, hErr, hB⟩ := compression_bounds x ha W S hS q he hd hMate hCross hOffset
  have hAmplitudeMate := bankAmplitude_mate x ha W S hS hMate
  refine ⟨rotationTrace_balanced_lower x q AmpBank AmpValid AmpOrthogonal hAmplitudeMate
    occ hDegree (bankDiagonal T) hD hB hErr, ?_⟩
  have hLen (p : I × I) : (occupationList ((occ p.1).sumElim (occ p.2))).length ≤ 2 * n := by
    obtain ⟨E, _⟩ := balanced_word_order (occ p.1) (occ p.2) (hDegree p.1) (hDegree p.2)
    have h := Fintype.card_congr E
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using rotationTrace_near_one x q
    AmpBank AmpValid AmpOrthogonal (fun p : I × I => (occ p.1).sumElim (occ p.2)) (2 * n) hLen hId

end QG.Scalar.Binding.PressureFillingPairCompression

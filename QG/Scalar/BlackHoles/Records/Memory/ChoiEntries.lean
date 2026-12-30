import QG.Scalar.BlackHoles.Records.Memory.Choi
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! Matrix entries of the normalized Choi state in reference and output coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {ι α : Type} [Fintype ι] [Fintype α] {K : Hilbert}

/-- A product basis on the idle space, indexed by the reference and output labels. -/
def idleProductBasis (ι : Type) [Fintype ι] (e : OrthonormalBasis α ℂ K.E) :
    OrthonormalBasis (ι × α) ℂ (Idle K ι) :=
  ((Pi.orthonormalBasis (fun _ : ι => e)).reindex (Equiv.sigmaEquivProd ι α)).map
    (lpPiLpₗᵢ (p := 2) (fun _ : ι => K.E) ℂ).symm

theorem idleProductBasis_apply (e : OrthonormalBasis α ℂ K.E) (i : ι) (j : α) :
    idleProductBasis ι e (i, j) = idleAxis K i (e j) := by
  rw [idleProductBasis, OrthonormalBasis.map_apply, OrthonormalBasis.reindex_apply,
    show (Equiv.sigmaEquivProd ι α).symm (i, j) = ⟨i, j⟩ from rfl, Pi.orthonormalBasis_apply]
  apply lp.ext
  funext k
  rfl

def choiBasis (ι α : Type) [Fintype ι] [Fintype α] :
    OrthonormalBasis (ι × α) ℂ (Idle (Register α) ι) :=
  idleProductBasis (K := Register α) ι (EuclideanSpace.basisFun α ℂ)

theorem choiBasis_apply (ι α : Type) [Fintype ι] [Fintype α] (i : ι) (j : α) :
    choiBasis ι α (i, j) = idleAxis (Register α) i (ket j) :=
  idleProductBasis_apply (K := Register α) (EuclideanSpace.basisFun α ℂ) i j

theorem choi_finite (ι α : Type) [Fintype ι] [Fintype α] :
    FiniteDimensional ℂ (joint (Register α) ι).E :=
  (choiBasis ι α).toBasis.finiteDimensional_of_finite

private theorem outer_idleAxis (i i' : ι) (x y : K.E) :
    outer (H := joint K ι) (K := joint K ι) (idleAxis K i x) (idleAxis K i' y) =
      unitBlock i i' (outer x y) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [outer, InnerProductSpace.rankOne_apply, unitBlock, ContinuousLinearMap.comp_apply,
    idleAxisAdjoint, map_smul]
  rw [← ContinuousLinearMap.adjoint_inner_right (idleAxis K i') y z, idleAxisAdjoint]

theorem bell_block [Nonempty ι] (i i' : ι) (T : Op (Register ι)) :
    ⟪ket i, T (ket i')⟫_ℂ = (Fintype.card ι : ℂ) * block (bellDensity ι) i i' T := by
  have hb : block (bellDensity ι) i i' T = ⟪bellVector ι i, T (bellVector ι i')⟫_ℂ := by
    unfold block bellDensity Density.pure
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  let s := Real.sqrt (Fintype.card ι)
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : s ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hd.le
  have hs' : (s : ℂ) ^ 2 = (Fintype.card ι : ℂ) := by exact_mod_cast hs
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  rw [hb, bellVector_apply, bellVector_apply]
  change _ = (Fintype.card ι : ℂ) * ⟪s⁻¹ • ket i, T (s⁻¹ • ket i')⟫_ℂ
  simp only [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right]
  rw [Complex.conj_ofReal, Complex.ofReal_inv, ← hs']
  field_simp

/-- The Bell-state normalization contributes one factor of the input dimension. -/
theorem choi_entry_basis [Nonempty ι] (C : Channel (Register ι) K)
    (e : OrthonormalBasis α ℂ K.E) {σ : Density (Idle K ι)} (h : Applies C (bellDensity ι) σ)
    (i i' : ι) (j j' : α) :
    ⟪ket i, C.pull (outer (e j) (e j')) (ket i')⟫_ℂ = (Fintype.card ι : ℂ) *
      σ.read (outer (H := joint K ι) (K := joint K ι)
        (idleProductBasis ι e (i, j)) (idleProductBasis ι e (i', j'))) := by
  rw [idleProductBasis_apply, idleProductBasis_apply, outer_idleAxis, unitBlock, readBlock,
    h i i' (outer (e j) (e j'))]
  exact bell_block i i' _

theorem choi_entry [Nonempty ι] (C : Channel (Register ι) (Register α))
    {σ : Density (Idle (Register α) ι)} (h : Applies C (bellDensity ι) σ)
    (i i' : ι) (j j' : α) :
    ⟪ket i, C.pull (mu j j') (ket i')⟫_ℂ = (Fintype.card ι : ℂ) *
      σ.read (outer (H := joint (Register α) ι) (K := joint (Register α) ι)
        (choiBasis ι α (i, j)) (choiBasis ι α (i', j'))) :=
  choi_entry_basis C (EuclideanSpace.basisFun α ℂ) h i i' j j'

end QG.Scalar.Records

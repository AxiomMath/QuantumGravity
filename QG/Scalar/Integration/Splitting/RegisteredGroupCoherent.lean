import QG.Scalar.Integration.Splitting.RegisteredGroupRectangles
import QG.Scalar.Scattering.DatedPackets.FieldJoinCalculus

/-! A relabelled rectangular coordinate creates the Bose product of the two
coordinate adjoints, with the normalization from the literal number split. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition Scattering
open private config_total from QG.Boson.Removal.Extension
open private fieldJoin_normalization from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {a b k : ℕ} {H : Hilbert} (S : Sectors H)

private theorem groupSpin_exp (h : realFrameSpace) (i : Spins k) (f : SpinWave k) :
    ⟪S.expVec (configuration h), (spinCoord S k i).adjoint f⟫_ℂ =
      ∫ p, conj (exponentialSector (configuration h) k p i) * f p := by
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spinCoord_ae S (S.expVec (configuration h)) i,
    S.exponential (config_valid h) k] with p hp he
  rw [RCLike.inner_apply', hp, he]

private theorem groupSpin_factor (e : Fin (a+b) ≃ Fin k) (i : Spins k)
    (u : Amp) (z : Shell a × Shell b) :
    (Real.sqrt ((a+b).choose a) : ℂ) * exponentialSector u k (groupAppend e z) i =
      exponentialSector u a z.1 (i ∘ e ∘ Fin.castAdd b) *
      exponentialSector u b z.2 (i ∘ e ∘ Fin.natAdd a) := by
  have hk : a + b = k := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst k
  have hprod : (∏ j, u (groupAppend e z j) (i j)) =
      (∏ j : Fin a, u (z.1 j) (i (e (j.castAdd b)))) *
      (∏ j : Fin b, u (z.2 j) (i (e (j.natAdd a)))) := by
    rw [← e.prod_comp (fun j => u (groupAppend e z j) (i j)), Fin.prod_univ_add]
    simp only [groupAppend_apply, Function.comp_apply, Equiv.symm_apply_apply,
      Fin.append_left, Fin.append_right]
  simp only [exponential_factor, productSector, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, hprod]
  rw [← mul_assoc, fieldJoin_normalization]
  ring

/-- The left cutoff can exceed the exact occupation of the first packet. -/
theorem groupSpin_join (e : Fin (a+b) ≃ Fin k) (i : Spins k)
    {f : SpinWave k} {u : SpinWave a} {v : SpinWave b}
    (h : ∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
      f (groupAppend e z) = u z.1 * v z.2)
    {r : ℕ}
    (hu : (spinCoord S a (i ∘ e ∘ Fin.castAdd b)).adjoint u ∈ orderedLow S r)
    (hv : (spinCoord S b (i ∘ e ∘ Fin.natAdd a)).adjoint v ∈ orderedLow S b) :
    fieldMultiply S r b ((spinCoord S a (i ∘ e ∘ Fin.castAdd b)).adjoint u)
        ((spinCoord S b (i ∘ e ∘ Fin.natAdd a)).adjoint v) =
      (Real.sqrt ((a+b).choose a) : ℂ) • (spinCoord S k i).adjoint f := by
  apply eqByTotal (config_total S)
  intro x
  rw [fieldMultiply_apply, fieldJoin_pair S hu hv, inner_smul_right,
    groupSpin_exp S x, groupSpin_exp S x, groupSpin_exp S x,
    ← integral_prod_mul,
    ← (groupAppend_preserving e).integral_comp'
      (fun z => conj (exponentialSector (configuration x) k z i) * f z),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  have he := congrArg (starRingEnd ℂ) (groupSpin_factor e i (configuration x) z)
  rw [map_mul, Complex.conj_ofReal, map_mul] at he
  rw [hz, ← mul_assoc (Real.sqrt ((a+b).choose a) : ℂ), he]
  ring

end QG.Scalar.Integration.RegisteredSplitting

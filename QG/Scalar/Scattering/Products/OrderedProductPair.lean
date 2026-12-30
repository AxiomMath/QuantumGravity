import QG.Boson.Free
import QG.Boson.White
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! The factorial-normalized coherent pairing of an ordered product packet. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- Invariant coordinates preserve validity of the ordered Cartesian product. -/
theorem ordered_productPacket {n : ℕ} (c : Constants) {g : Fin n → Amp}
    (hg : ∀ i, Amplitude (g i)) :
    Ordered (cartesian c (invariant c (productLabel g))) := by
  have hCoordinates := ae_cartesian_invariant c (productLabel g)
  refine ⟨fun i => (product_mem hg i).ae_eq (hCoordinates.symm.mono fun _ hk => congrFun hk i), ?_⟩
  filter_upwards [hCoordinates, product_screen hg] with k hk hScreen
  rw [hk]
  exact hScreen

/-- The normalized injection pairs with a real coherent vector as the product
of the original amplitude pairings. -/
theorem ordered_product_pair {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ i, Amplitude (g i)) (h : realFrameSpace) :
    ⟪S.expVec (configuration h), Real.sqrt (n.factorial : ℝ) •
        p.inject n (invariant c (productLabel g))⟫_ℂ =
      ∏ i, pairAmp (configuration h) (g i) := by
  let u := invariant c (productLabel g)
  have hu : Ordered (cartesian c u) := ordered_productPacket c hg
  have hWave : S.wave n (p.inject n u) =ᵐ[volume] symmetrize (cartesian c u) := by
    change (S.fock c.hbar).wave n (p.inject n u) =ᵐ[volume] _
    rw [← hF]
    exact p.same n u hu
  have hOther (m : ℕ) (hm : m ≠ n) : S.wave m (p.inject n u) =ᵐ[volume] 0 := by
    change (S.fock c.hbar).wave m (p.inject n u) =ᵐ[volume] 0
    rw [← hF]
    exact p.others n u hu m hm.symm
  have hSqrt : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  change ⟪S.expVec (configuration h), Real.sqrt (n.factorial : ℝ) • p.inject n u⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    Fields.sector_only_pairing S hOther, sectorInner_congr (S.exponential (config_valid h) n) hWave,
    sectorInner_symmetrize_right (exponential_valid (config_valid h) n) hu.1,
    sectorInner_congr EventuallyEq.rfl (ae_cartesian_invariant c (productLabel g)),
    exponential_factor, sector_smul_left, show productLabel g = productSector g from rfl,
    product_inner, map_inv₀, Complex.conj_ofReal]
  change (Real.sqrt (n.factorial : ℝ) : ℂ) *
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * ∏ i, pairAmp (configuration h) (g i)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hSqrt, one_mul]

end QG.Scalar.Scattering

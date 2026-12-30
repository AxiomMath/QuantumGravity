import QG.Scalar.Scattering.Products.OrderedProductPair
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Boson.FreeFlight
import QG.Scalar.Scattering.PairComparison.PairLossSupport

/-! Free flight and dilation of the ordered product packet. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private time_character_product from QG.Boson.FreeFlight
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private jac_dilate cartesian_rescale sectorInner_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

private theorem symmetrize_product_free (c : Constants) {n : ℕ} (g : Fin n → Amp)
    (t : ℝ) (k : Shell n) :
    character c.hbar (-t, 0) (freeTotal c.hbar k) • symmetrize (productLabel g) k =
      symmetrize (productLabel fun i => freeFlight t (g i)) k := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, symmetrize]
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℂ => z / n.factorial)
  apply Finset.sum_congr rfl
  intro σ _
  have hPhase : character c.hbar (-t, 0) (freeTotal c.hbar k) =
      ∏ j, Complex.exp (-Complex.I * (t * ‖k (σ j)‖ : ℝ)) := by
    rw [time_character_product c.quantum]
    exact (Equiv.prod_comp σ (fun j => Complex.exp (-Complex.I * (t * ‖k j‖ : ℝ)))).symm
  rw [hPhase]
  simp only [productLabel, freeFlight, Function.comp_apply, Finset.prod_mul_distrib]

/-- The Hilbert-space free wait applies the one-particle free flight to each product factor. -/
theorem ordered_free_product {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ i, Amplitude (g i)) (t : ℝ) :
    x.F.free t (p.inject n (invariant c (productLabel g))) =
      p.inject n (invariant c (productLabel fun i => freeFlight t (g i))) := by
  let g' : Fin n → Amp := fun i => freeFlight t (g i)
  let v (f : Fin n → Amp) := p.inject n (invariant c (productLabel f))
  have hg' (i : Fin n) : Amplitude (g' i) := freeFlight_valid t (hg i)
  have hWave {f : Fin n → Amp} (hf : ∀ i, Amplitude (f i)) :
      S.wave n (v f) =ᵐ[volume] symmetrize (productLabel f) := by
    change (S.fock c.hbar).wave n (v f) =ᵐ[volume] _
    rw [← hF]
    exact (p.same n _ (ordered_productPacket c hf)).trans
      (symmetrize_ae_congr (ae_cartesian_invariant c (productLabel f)))
  have hOther {f : Fin n → Amp} (hf : ∀ i, Amplitude (f i)) (m : ℕ) (hm : n ≠ m) :
      S.wave m (v f) =ᵐ[volume] 0 := by
    change (S.fock c.hbar).wave m (v f) =ᵐ[volume] 0
    rw [← hF]
    exact p.others n _ (ordered_productPacket c hf) m hm
  change x.F.free t (v g) = v g'
  rw [hF, ← QG.Spectral.translations_time (S.fock c.hbar) t, QG.Spectral.translations_spectral]
  apply S.ext
  intro m
  have hCharge := S.charge_bounded (hbar := c.hbar) (charBB c.hbar (-t, 0)) m (v g)
  by_cases hm : n = m
  · subst m
    filter_upwards [hCharge, hWave hg, hWave hg'] with k hc hBefore hAfter
    rw [hc, hBefore, hAfter]
    exact symmetrize_product_free c g t k
  · filter_upwards [hCharge, hOther hg m hm, hOther hg' m hm] with k hc hBefore hAfter
    simp only [hc, hBefore, hAfter, Pi.zero_apply, smul_zero]

/-- Invariant packet rescaling dilates each factor by the inverse scale. -/
theorem ordered_rescale_product (c : Constants) {n : ℕ} (g : Fin n → Amp)
    {a : ℝ} (ha : 0 < a) :
    rescalePacket a (invariant c (productLabel g)) =
      invariant c (productLabel fun i => dilate a⁻¹ (g i)) := by
  have hb : 0 < a⁻¹ := inv_pos.mpr ha
  have hWeight : a⁻¹ ^ (3 / 2 : ℝ) = a⁻¹ * Real.sqrt a⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hb.ne',
      ← Real.sqrt_eq_rpow, mul_comm]
  funext k i
  have hMom (j : Fin n) : c.hbar⁻¹ • (a⁻¹ • k j) = a⁻¹ • (c.hbar⁻¹ • k j) := smul_comm _ _ _
  simp only [rescalePacket, invariant, jac_dilate c hb, productLabel, dilate, Pi.smul_apply, hMom,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hWeight, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Positive packet rescaling preserves the ordered Cartesian sector norm. -/
theorem ordered_rescale_norm (c : Constants) {n : ℕ} (u : Sector n) {a : ℝ} (ha : 0 < a) :
    normSector (cartesian c (rescalePacket a u)) = normSector (cartesian c u) := by
  rw [normSector, normSector, cartesian_rescale c a ha u, sectorInner_dilate (inv_pos.mpr ha)]

end QG.Scalar.Scattering

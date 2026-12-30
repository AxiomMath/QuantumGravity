import QG.Scalar.Fields.Returns.Closing.RareReturnColumn
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Scattering.DatedPackets.DatedGapScale
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.Products.OrderedCrossing
import QG.Scalar.Scattering.Products.OrderedProductMotion
import QG.Scalar.Scattering.Products.PoleVacuumSingle

/-! The spectator's comoving phase cancels in the exact count-`n+1` join. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private time_character_product from QG.Boson.FreeFlight
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private crossingAppend_apply from QG.Scalar.Scattering.Products.OrderedCrossing

/-- Laboratory flight on the dilated amplitude is comoving flight at time `t/L`. -/
theorem datedComoving_flight {L : ℝ} (hL : 0 < L) (t : ℝ) (g : Amp) :
    freeFlight t (dilate L g) = dilate L (freeFlight (L⁻¹ * t) g) := by
  simpa only [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] using
    flight_dilate hL (L⁻¹ * t) g

private theorem datedComoving_character (c : Constants) (τ : ℝ) {n : ℕ} (k : Shell n) :
    character c.hbar (-(-τ), 0) (freeTotal c.hbar k) = cis (τ * ∑ i, ‖k i‖) := by
  simp only [time_character_product c.quantum, cis, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

private theorem datedComoving_phase {n : ℕ} (τ : ℝ) (A : Sector n) (g : Amp) (k : Shell (n+1)) :
    cis (τ * ∑ i, ‖k i‖) • symmetrize (addSlot A (oneBody (freeFlight τ g))) k =
      symmetrize (addSlot (fun q s => cis (τ * ∑ i, ‖q i‖) * A q s : Sector n) (oneBody g)) k := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, symmetrize]
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℂ => z / (n+1).factorial)
  apply Finset.sum_congr rfl
  intro σ _
  have hE : (∑ j, ‖k j‖) =
      (∑ j : Fin n, ‖k (σ (Fin.castAdd 1 j))‖) + ‖k (σ (Fin.natAdd n 0))‖ := by
    rw [← Equiv.sum_comp σ (fun j => ‖k j‖), Fin.sum_univ_add, Fin.sum_univ_one]
  rw [hE]
  simp only [addSlot, oneBody, freeFlight, Function.comp_apply, cis, mul_add,
    Complex.ofReal_add, Complex.exp_add]
  have hCancel : Complex.exp (Complex.I * (τ * ‖k (σ (Fin.natAdd n 0))‖ : ℝ)) *
      Complex.exp (-Complex.I * (τ * ‖k (σ (Fin.natAdd n 0))‖ : ℝ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  linear_combination
    (Complex.exp (Complex.I * (τ * ∑ j : Fin n, ‖k (σ (Fin.castAdd 1 j))‖ : ℝ)) *
      A (fun i => k (σ (Fin.castAdd 1 i))) (fun i => a (σ (Fin.castAdd 1 i))) *
      g (k (σ (Fin.natAdd n 0))) (a (σ (Fin.natAdd n 0)))) * hCancel

/-- The returning free wait leaves the active phase, with the flown single
spectator phase canceled before symmetrization. -/
theorem datedComoving_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L)
    (t : ℝ) (n : ℕ) (v : x.H.E) {g : Amp} (hg : Amplitude g) {A : Sector n}
    (hA : x.F.wave n ((L : ℂ) • (S.scaling L).symm v) =ᵐ[volume] A) :
    x.F.wave (n+1) ((L : ℂ) • (S.scaling L).symm
      (x.F.free (-t) ((orderedSplit S n 1).adjoint
        (orderedPure v (p.single (freeFlight t (dilate L g))))))) =ᵐ[volume]
      Real.sqrt (((n+1).choose n : ℕ) : ℝ) •
        symmetrize (addSlot (fun k s => cis ((L⁻¹*t) * ∑ i, ‖k i‖) * A k s : Sector n) (oneBody g)) := by
  let τ := L⁻¹ * t
  let u := (L : ℂ) • (S.scaling L).symm v
  let b := p.single (freeFlight τ g)
  let J := (orderedSplit S n 1).adjoint
  have hTime : L * (-τ) = -t := by
    simp only [τ, mul_neg, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  have hReturn (y : x.H.E) : (S.scaling L).symm ((S.fock c.hbar).free (-t) y) =
      (S.fock c.hbar).free (-τ) ((S.scaling L).symm y) := by
    have h := S.free_scaling c.quantum hL (-τ) ((S.scaling L).symm y)
    rw [hTime, LinearIsometryEquiv.apply_symm_apply] at h
    rw [h, LinearIsometryEquiv.symm_apply_apply]
  have hSpectator : (S.scaling L).symm (p.single (freeFlight t (dilate L g))) = b := by
    rw [datedComoving_flight hL, ← scaling_single p S hF hL (freeFlight_valid τ hg)]
    exact (S.scaling L).symm_apply_apply b
  have hScaled : (L : ℂ) • (S.scaling L).symm
      (x.F.free (-t) (J (orderedPure v (p.single (freeFlight t (dilate L g)))))) =
      (S.fock c.hbar).free (-τ) (J (orderedPure u b)) := by
    dsimp only [J]
    rw [hF, hReturn, datedGap_scale S hL, hSpectator, ← map_smul, ← map_smul,
      ← crossingAppend_apply, ← map_smul, crossingAppend_apply]
  have hu : S.wave n u =ᵐ[volume] A := by
    change (S.fock c.hbar).wave n u =ᵐ[volume] A
    rw [← hF]
    exact hA
  have hb : S.wave 1 b =ᵐ[volume] oneBody (freeFlight τ g) := by
    change (S.fock c.hbar).wave 1 b =ᵐ[volume] _
    rw [← hF]
    exact single_wave p (freeFlight_valid τ hg)
  have hProduct : addSlot (S.wave n u) (S.wave 1 b) =ᵐ[volume]
        addSlot A (oneBody (freeFlight τ g)) := by
    have he := (fieldJoinAppend_preserving n 1).symm (fieldJoinAppend n 1)
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae hu,
      (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae hb] with k hk₀ hk₁
    change S.wave n u (k ∘ Fin.castAdd 1) = A (k ∘ Fin.castAdd 1) at hk₀
    change S.wave 1 b (k ∘ Fin.natAdd n) = oneBody (freeFlight τ g) (k ∘ Fin.natAdd n) at hk₁
    funext a
    simp only [addSlot, ← Function.comp_def, hk₀, hk₁]
  have hJoin := (orderedSplit_adjoint_wave S n 1 u b).trans
    ((symmetrize_ae_congr hProduct).const_smul (Real.sqrt ((n+1).choose n)))
  change x.F.wave (n+1) ((L : ℂ) • (S.scaling L).symm
    (x.F.free (-t) (J (orderedPure v (p.single (freeFlight t (dilate L g))))))) =ᵐ[volume] _
  rw [hScaled, hF]
  filter_upwards [free_wave S c.hbar (-τ) (n+1) (J (orderedPure u b)), hJoin]
    with k hk hjoined
  change S.wave (n+1) ((S.fock c.hbar).free (-τ) (J (orderedPure u b))) k = _
  rw [hk, hjoined, datedComoving_character]
  change cis (τ * ∑ i, ‖k i‖) •
      (Real.sqrt ((n+1).choose n) • symmetrize (addSlot A (oneBody (freeFlight τ g))) k) =
    Real.sqrt ((n+1).choose n) •
      symmetrize (addSlot (fun q s => cis (τ * ∑ i, ‖q i‖) * A q s : Sector n) (oneBody g)) k
  rw [smul_comm, datedComoving_phase]

end QG.Scalar.Scattering

import QG.Scalar.Fields.Operators.Ordinary
import QG.Scalar.Scattering.Products.SingleRange
import QG.Boson.Free

/-! The exact one-particle vector of the ordinary displacement vacuum graph. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar)
include hF

private theorem single_coherent_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec g, p.single f⟫_ℂ = pairAmp g f := by
  have h₁ : S.wave 1 (p.single f) =ᵐ[volume] exponentialSector f 1 := by
    change (S.fock c.hbar).wave 1 (p.single f) =ᵐ[volume] exponentialSector f 1
    rw [← hF]
    have he : exponentialSector f 1 = oneBody f := by
      funext k a
      simp [exponentialSector, oneBody]
    rw [he]
    exact single_wave p hf
  have h₀ (n : ℕ) (hn : n ≠ 1) : S.wave n (p.single f) =ᵐ[volume] 0 := by
    change (S.fock c.hbar).wave n (p.single f) =ᵐ[volume] 0
    rw [← hF]
    exact single_wave_others p hf n hn
  apply (S.inner _ _).unique
  refine (hasSum_ite_eq 1 (pairAmp g f)).congr_fun fun n => ?_
  by_cases hn : n = 1
  · subst n
    simp only [ite_true, sectorInner_congr (S.exponential hg 1) h₁, exponential_inner,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  · rw [sectorInner_congr EventuallyEq.rfl (h₀ n hn)]
    simp [hn, sectorInner]

/-- The derivative of the ordinary vacuum displacement is the injected
single-particle amplitude. -/
theorem ordinary_single_graph {f : Amp} (hf : Amplitude f) {X : Spectrum x.H}
    (hX : Stone X (fun t => S.displacement (t • f))) :
    ∃ y, Graph X.operator S.vac y ∧ Complex.I • y = p.single f := by
  obtain ⟨y, hy, hSymbol⟩ := ordinary_vacuum_graph S hf hX
  refine ⟨y, hy, eqByTotal S.total fun g => ?_⟩
  rw [inner_smul_right, hSymbol g.property, single_coherent_pair p S hF hf g.property,
    ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Dilation of the Hilbert vector agrees with dilation of its amplitude on
the one-particle range. -/
theorem scaling_single {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    S.scaling L (p.single f) = p.single (dilate L f) := by
  apply eqByTotal S.total
  intro g
  let a := dilate L⁻¹ (g : Amp)
  have ha := dilate_valid (inv_pos.mpr hL) g.property
  have hga : dilate L a = (g : Amp) := dilate_inverse hL g
  have hcoh := S.scalingLaw L hL a ha
  change ⟪S.expVec g, S.scaling L (p.single f)⟫_ℂ = ⟪S.expVec g, p.single (dilate L f)⟫_ℂ
  rw [← hga, ← hcoh, (S.scaling L).inner_map_map, single_coherent_pair p S hF hf ha,
    hcoh, single_coherent_pair p S hF (dilate_valid hL hf) (dilate_valid hL ha), dilate_pair hL]

end QG.Scalar.Scattering

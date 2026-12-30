import QG.Scalar.Scattering.DatedPackets.DatedGapDaughters
import QG.Scalar.Scattering.Collision.Generators.Core

/-! The gap mask bounds both daughters, before and after symmetrization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private orderedPlaneCoefficient from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

theorem datedGapRow_vanish (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (f : Sector 1) (k : Shell 2) (h : rareReturn_gapShell cut D n (k 0,k 1) = 0) :
    datedGapRow c cut D n f k = 0 := by
  have hz (a b t : Component) :
      orderedPlaneCoefficient c cut D n (k 0,k 1) a b t = 0 := by
    rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨l,m⟩ | ⟨⟩ <;> rcases t with ⟨o,p⟩ | ⟨⟩ <;>
      simp [orderedPlaneCoefficient, rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel,
        rareReturn_gapVertexCoefficient, h]
  funext b
  simp only [datedGapRow, hz, zero_mul, Finset.sum_const_zero, mul_zero, Pi.zero_apply]

theorem datedGapDaughters_energy {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : x.H.E) :
    boundedEnergy x (2*c.hbar / cutDyad D.first n) (datedGapDaughters p S cut D n v) := by
  obtain ⟨hw,h₀⟩ := datedGapDaughters_wave p hF cut D n v
  apply (boundedEnergy_iff _ _).mpr
  intro m
  rw [hF]
  by_cases hm : m = 2
  · subst m
    filter_upwards [hw] with k hk hE
    change S.wave 2 (datedGapDaughters p S cut D n v) k = 0
    have hzero (π : Equiv.Perm (Fin 2)) :
        datedGapRow c cut D n (S.wave 1 v) (k ∘ π) = 0 := by
      apply datedGapRow_vanish
      by_contra h
      have ht := (rareReturn_gapShell_support cut D n _ h).2.2.1
      have h₀ : ‖k (π 0)‖ < (cutDyad D.first n)⁻¹ := (ht 0).2
      have h₁ : ‖k (π 1)‖ < (cutDyad D.first n)⁻¹ := (ht 1).2
      have hsum : (freeTotal c.hbar k).1 = c.hbar * (‖k (π 0)‖ + ‖k (π 1)‖) := by
        rw [freeTotal_time, ← Equiv.sum_comp π, Fin.sum_univ_two, mul_add]
      rw [hsum, div_eq_mul_inv] at hE
      nlinarith only [hE, mul_lt_mul_of_pos_left (add_lt_add h₀ h₁) c.quantum]
    rw [hk]
    funext b
    simp [symmetrize, hzero]
  · exact (h₀ _ hm).mono fun _ hk _ => hk

end QG.Scalar.Scattering

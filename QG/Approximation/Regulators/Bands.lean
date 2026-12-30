import QG.Approximation.Regulators.Clipped
import QG.Approximation.Regulators.Permanent
import QG.Approximation.Regulators.BandLower
import QG.Oscillator.BandTrial

/-! One permanent reference for each actual site on the full Lebesgue realization, before arities, cutoffs or wall strengths are chosen. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {A : Counts} {c : Constants} {H : Hilbert} {n : ℕ} {hbar : ℝ}

theorem bandPoly_mem (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (r : ℕ) (f : Occupation n → ℂ) : InBand hh U r (bandPoly hh U r f) := by
  classical
  intro j hj
  by_contra ht
  apply Finsupp.mem_support_iff.mp hj
  rw [bandPoly,map_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro m hm
  have hne : m ≠ j := by
    rintro rfl
    exact ht (mem_lowBand.mp hm)
  rw [map_smul,← polyBasis_apply,Module.Basis.repr_self,Finsupp.smul_apply,
    Finsupp.single_eq_of_ne (Ne.symm hne),smul_zero]

theorem bandPoly_unit (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (r : ℕ) (f : Occupation n → ℂ) (hf : bandMass r f = 1) :
    ‖core hh U (bandPoly hh U r f)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [core_bandPoly,bandVector,basis_sum_norm_sq,one_pow]
  exact hf

structure Bands where
  input : ∀ A, BandList A
  δ : Counts → ℝ
  pos : ∀ A, 0 < δ A

namespace Bands

variable (b : Bands)

def ref (c : Constants) (s : Site) : SiteReference c s :=
  let A := counts s
  let L := b.input A
  let f := L.f (siteParameters s)
  ⟨bandPoly c.quantum (coordinates (s.g+s.s)) L.r f,
   bandPoly_unit c.quantum (coordinates _) _ _ (L.valid _).unit,
   bandSlope L.r (b.δ A),bandSlope_pos _ (b.pos A),
   bandEnergy L.r (b.δ A),bandGap L.r (b.δ A),bandGap_pos _ (b.pos A)⟩

def permanent (c : Constants) : Permanent c where
  ref := b.ref c
  band A := ⟨(b.input A).r,fun s hs => by
    subst A
    exact bandPoly_mem c.quantum (coordinates _) _ _⟩
  fixed x y h := by
    change bandSlope (b.input (counts x)).r (b.δ (counts x)) = _ ∧
      bandEnergy (b.input (counts x)).r (b.δ (counts x)) = _ ∧
      bandGap (b.input (counts x)).r (b.δ (counts x)) = _
    rw [h]
    exact ⟨rfl,rfl,rfl⟩
  acts A a d T := by
    change Continuous (fun θ : Box a d => core c.quantum (coordinates (A.g+A.s))
      (T (bandPoly c.quantum (coordinates _) (b.input A).r ((b.input A).f (boxParameters θ)))))
    simp only [bandPoly,map_sum,map_smul]
    exact continuous_finsetSum _ fun i _ =>
      (((b.input A).vector i).comp (continuous_box a d)).smul continuous_const

theorem vector (c : Constants) (s : Site) :
    core c.quantum (coordinates (s.g+s.s)) ((b.permanent c).ref s).r =
      bandVector (occupationBasis c.quantum (coordinates (s.g+s.s)))
        (b.input (counts s)).r ((b.input (counts s)).f (siteParameters s)) :=
  core_bandPoly ..

end Bands

end QG.Approximation

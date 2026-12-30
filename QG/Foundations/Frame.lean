import QG.Foundations.ScalarGram
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/- Finite Gram comparison before extending to a unitary. Columns of the positive square
root also work at a change of rank. -/

noncomputable section
open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace QG

variable {n : ℕ}

def frame (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => CFC.sqrt A i j

theorem gram_frame {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) :
    Matrix.gram ℂ (frame A) = A := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin n) ℂ)]
  change (CFC.sqrt A).conjTranspose * CFC.sqrt A = A
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1.eq,
    CFC.sqrt_mul_sqrt_self A h.nonneg]

theorem tendsto_frame {ι : Type*} {l : Filter ι} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef) (hb : ∀ a, (B a).PosSemidef)
    (hc : ∀ i j, Tendsto (fun a => B a i j) l (𝓝 (A i j))) (j : Fin n) :
    Tendsto (fun a => frame (B a) j) l (𝓝 (frame A j)) := by
  have h : Tendsto B l (𝓝 A) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hc i)
  have hs : Tendsto (fun a => CFC.sqrt (B a)) l (𝓝 (CFC.sqrt A)) :=
    (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ) A ha.nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall fun a => (hb a).nonneg⟩)
  have hj : Tendsto (fun a i => CFC.sqrt (B a) i j) l (𝓝 (fun i => CFC.sqrt A i j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs i) j
  exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hj

end QG

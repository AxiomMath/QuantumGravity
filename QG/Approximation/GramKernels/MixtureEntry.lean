import QG.Approximation.GramKernels.SignedMixture

/-! Evaluate the entire finite recipe on the given Schrödinger carrier, before truncating the occupations. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem empty_support (b : HilbertBasis (Occupation n) ℂ H.E) :
    BandSupport b 0 (b 0) := by
  intro i hi
  have hn : i ≠ 0 := by rintro rfl; simp at hi
  rw [HilbertBasis.repr_self,lp.single_apply]
  simp [hn]

theorem ket_ready (z : Label) : (finiteCut hh B U).ReadyAt (ket hh B U z) := by
  have hb := empty_support (occupationBasis hh U)
  have hs := finite_preserved hh B U
  exact hs.ready (hs.move z hb.rapid)

theorem ket_entry (z t : Label) (u w : List Pulse) :
    ⟪(finiteCut hh B U).act u (ket hh B U z),(finiteCut hh B U).act w (ket hh B U t)⟫_ℂ =
      samplePair (siteForm h B) z t (foldPair u w) := by
  have law := site_law hh B U
  rw [law.fold (ket_ready hh B U z) (ket_ready hh B U t)]
  have he := law.compute (site_vacuum hh B U) (inputs (foldPair u w)) t (ket_ready hh B U t)
    (asScript (foldPair u w)) z
  rw [script_play,inner_self_eq_norm_sq_to_K,(occupationBasis hh U).orthonormal.1,
    RCLike.ofReal_one,one_pow,mul_one] at he
  exact he

namespace Recipe

variable {k : ℕ} (R : Recipe k) (d : Levels k)

theorem ready (i : Fin k) : (finiteCut hh B U).ReadyAt (R.assemble d hh B U i) :=
  (Snapshot.ReadyAt.sum (fun a => ket_ready hh B U (R.shift i a)) (R.coeff d i)).1

theorem evaluation (i t) (u w : List Pulse) :
    ⟪(finiteCut hh B U).act u (R.assemble d hh B U i),
      (finiteCut hh B U).act w (R.assemble d hh B U t)⟫_ℂ =
        R.response d (siteForm h B) i t (foldPair u w) := by
  have he (b : Fin k) := (Snapshot.ReadyAt.sum
    (fun a => ket_ready hh B U (R.shift b a)) (R.coeff d b)).2
  rw [assemble,assemble,he,he,sum_inner,response]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [inner_smul_left,inner_smul_right,ket_entry,mul_assoc]

end Recipe
end QG.Approximation

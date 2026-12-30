import QG.Scalar.BlackHoles.Microscopic.Residence.ContactTrace
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! The canonical transition weights are a probability law on every
contact sector. This includes the coherent vacuum word. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} (g : Gates F d)

private def destination (m : ℕ) : ((α : IdleLaw.Word) × Fin (dimension d (m - index α))) ↪ Address where
  toFun p := (m - index p.1, p.2.val, p.1)
  inj' := by
    rintro ⟨α, i⟩ ⟨β, j⟩ he
    have hab := congrArg (fun a : Address => a.2.2) he
    change α = β at hab
    subst β
    exact congrArg (Sigma.mk α) (Fin.ext (congrArg (fun a : Address => a.2.1) he))

private theorem destination_mem {m : ℕ} {b : Address} (hb : acceptable d m b) :
    b ∈ Set.range (destination (d := d) m) := by
  have he : m - index b.2.2 = b.1 := by have := hb.1; omega
  refine ⟨⟨b.2.2, ⟨b.2.1, he ▸ hb.2.1⟩⟩, ?_⟩
  exact Prod.ext he (Prod.ext rfl rfl)

private theorem vacuum_acceptable (m : ℕ) (j : Fin (dimension d m)) :
    acceptable d m (m, j.val, 0) := by
  exact ⟨by simp [index], j.isLt, by simp⟩

private theorem contact_column_hasSum (m : ℕ) (j : Fin (dimension d m)) :
    HasSum (fun b : Address => ‖g.C b (m, j.val, 0)‖ ^ 2) 1 := by
  have hv := vacuum_acceptable (d := d) m j
  have hs := g.unitary m _ _ hv hv
  rw [ite_eq_left rfl] at hs
  have hsr := Complex.reCLM.hasSum hs
  simp only [Complex.reCLM_apply, Complex.one_re] at hsr
  apply hsr.congr_fun
  intro b
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem contact_word_column_hasSum (m : ℕ) (j : Fin (dimension d m)) :
    HasSum (fun α : IdleLaw.Word => ∑ k : Fin (dimension d (m - index α)),
      ‖g.C (m - index α, k.val, α) (m, j.val, 0)‖ ^ 2) 1 := by
  have hzero (b : Address) (hb : b ∉ Set.range (destination (d := d) m)) :
      ‖g.C b (m, j.val, 0)‖ ^ 2 = 0 := by
    have h : g.C b (m, j.val, 0) = 0 := by
      by_contra he
      exact hb (destination_mem (g.charge m _ (vacuum_acceptable m j) _ he))
    simp [h]
  have hs := ((destination (d := d) m).injective.hasSum_iff hzero).mpr (contact_column_hasSum g m j)
  exact hs.sigma fun α => hasSum_fintype _

/-- The normalized trace of the contact gives a probability measure on
all emitted words for every level with nonzero resident dimension. -/
theorem transition_hasSum_one (m : ℕ) (hd : 0 < dimension d m) :
    HasSum (transition g m) 1 := by
  have hs := hasSum_sum (s := Finset.univ) (fun j _ => contact_word_column_hasSum g m j)
  have h := hs.mul_right ((dimension d m : ℝ)⁻¹)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')] at h
  convert h using 1
  funext α
  rfl

end QG.Scalar.Microscopic

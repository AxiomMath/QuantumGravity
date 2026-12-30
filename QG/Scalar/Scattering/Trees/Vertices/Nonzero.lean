import QG.Scalar.Scattering.Collision.Angular.PacketNorm

/-! Nonzero injection when only one permutation contributes at a nonzero packet value. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

theorem inject_ne_zero_of_separated {c : Constants} {x : Realized c} (p : Packets x) {n : ℕ}
    (u : Sector n) (hu : Ordered (cartesian c u)) (hc : ∀ i, Continuous fun k => u k i)
    (k : Shell n) (hk : ∀ l, k l ≠ 0) (i : Spins n) (hi : u k i ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → u (k ∘ σ) = 0) :
    p.inject n u ≠ 0 := by
  classical
  let t : Shell n := c.hbar⁻¹ • k
  let w := symmetrize (cartesian c u)
  have ht : c.hbar • t = k := smul_inv_smul₀ c.quantum.ne' k
  have hscale (σ : Equiv.Perm (Fin n)) : c.hbar • (t ∘ σ) = k ∘ σ :=
    congrArg (fun z : Shell n => z ∘ σ) ht
  have hjacPos (σ : Equiv.Perm (Fin n)) : 0 < jac c (k ∘ σ) := by
    unfold jac
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hk (σ j)))) (pow_pos c.quantum _))
  have hnonzero : w t i ≠ 0 := by
    change (∑ σ : Equiv.Perm (Fin n), cartesian c u (t ∘ σ) (i ∘ σ)) / n.factorial ≠ 0
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.coe_one, Function.comp_id, cartesian, ht]
      exact div_ne_zero (div_ne_zero hi (Complex.ofReal_ne_zero.mpr (by
        simpa only [Equiv.Perm.coe_one, Function.comp_id] using (hjacPos 1).ne')))
        (by exact_mod_cast Nat.factorial_ne_zero n)
    · intro σ _ hσ
      rw [cartesian, hscale, hperm σ hσ]
      simp
    · simp
  have hjac : Continuous (fun z : Shell n => (jac c z : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    unfold jac
    exact continuous_finsetProd _ fun j _ =>
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_apply j).norm).div_const _)
  have hrow (σ : Equiv.Perm (Fin n)) :
      ContinuousAt (fun z : Shell n => cartesian c u (z ∘ σ) (i ∘ σ)) t := by
    have harg : Continuous (fun z : Shell n => c.hbar • (z ∘ σ)) :=
      (continuous_pi fun j => continuous_apply (σ j)).const_smul c.hbar
    exact ((hc (i ∘ σ)).comp harg).continuousAt.div (hjac.comp harg).continuousAt
      (Complex.ofReal_ne_zero.mpr (by rw [hscale]; exact (hjacPos σ).ne'))
  have hslice : ContinuousAt (fun z : Shell n => w z i) t := by
    have hsum : ContinuousAt (fun z : Shell n =>
        ∑ σ : Equiv.Perm (Fin n), cartesian c u (z ∘ σ) (i ∘ σ)) t :=
      tendsto_finsetSum _ (fun σ _ => hrow σ)
    exact hsum.div_const _
  let g (z : Shell n) := ∑ j : Spins n, ‖w z j‖ ^ 2
  have hg : 0 ≤ g := fun z => Finset.sum_nonneg fun j _ => sq_nonneg ‖w z j‖
  have hsym := ordered_symmetrize hu
  have hgi : Integrable g volume := integrable_finsetSum _ fun j _ =>
    (hsym.1 j).integrable_norm_pow (by decide)
  have hnear : {z : Shell n | 0 < g z} ∈ 𝓝 t := by
    have hiNear : ∀ᶠ z in 𝓝 t, 0 < ‖w z i‖ ^ 2 :=
      continuousAt_const.eventually_lt (hslice.norm.pow 2) (pow_pos (norm_pos_iff.mpr hnonzero) _)
    exact hiNear.mono fun z hz => hz.trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖w z j‖) (Finset.mem_univ i))
  obtain ⟨V, hVsub, hVopen, hVt⟩ := mem_nhds_iff.mp hnear
  have hVsupport : V ⊆ Function.support g := fun z hz => (hVsub hz).ne'
  have hint : 0 < ∫ z, g z := (integral_pos_iff_support_of_nonneg hg hgi).mpr
    ((hVopen.measure_pos volume ⟨t, hVt⟩).trans_le (measure_mono hVsupport))
  have hInner : sectorInner w w = ((∫ z, g z : ℝ) : ℂ) := by
    rw [sectorInner, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp [g, Complex.conj_mul', Complex.ofReal_sum])
  intro hzero
  have he := inject_inner p hu hu
  change ⟪p.inject n u, p.inject n u⟫_ℂ = sectorInner w w at he
  rw [hzero, inner_zero_left, hInner] at he
  exact Complex.ofReal_ne_zero.mpr hint.ne' he.symm

end QG.Scalar.Scattering

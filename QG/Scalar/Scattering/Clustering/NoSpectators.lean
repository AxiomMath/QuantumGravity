import QG.Scalar.Scattering.PhaseSpace.ShellMarginals
import QG.Scalar.Scattering.Radial.Injections

/-! The zero-spectator block on injected ordered packets. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

private theorem append_empty {α : Type*} {n : ℕ} (u : Fin n → α) (v : Fin 0 → α) :
    Fin.append u v = u := by
  rw [Fin.append_right_nil u v rfl]
  funext i
  exact congrArg u (Fin.ext rfl)

private theorem invariant_symmetrize_cartesian {c : Constants} {n : ℕ}
    (u : Sector n) (k : Shell n) (hk : ∀ i, k i ≠ 0) :
    invariant c (symmetrize (cartesian c u)) k = symmetrize u k := by
  classical
  have hscale (σ : Equiv.Perm (Fin n)) : c.hbar • ((c.hbar⁻¹ • k) ∘ σ) = k ∘ σ :=
    congrArg (fun z : Shell n => z ∘ σ) (smul_inv_smul₀ c.quantum.ne' k)
  have hjac (σ : Equiv.Perm (Fin n)) : jac c (k ∘ σ) = jac c k :=
    Equiv.prod_comp σ (fun j => Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖k j‖ / c.hbar ^ 3))
  have hjacPos : 0 < jac c k := by
    unfold jac
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hk j))) (pow_pos c.quantum _))
  funext i
  simp only [invariant, symmetrize, cartesian, hscale, hjac, ← Finset.sum_div]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hjacPos.ne')]

theorem lifted_no_spectators {c : Constants} {x : Realized c}
    (p : Packets x) (M : BlockLaw) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {u : Sector r} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    lifted p M r s 0 (p.inject r u) (p.inject s v) =
      ∫ z, contraction (M r s) (symmetrize u) (symmetrize v) z ∂p.measure r s := by
  classical
  have hnorm : Real.sqrt (r.factorial * s.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_pos s))).ne'
  simp only [lifted, ite_eq_left (And.intro hr hs), Nat.add_zero, Nat.factorial_zero, Nat.cast_one,
    one_mul, div_self hnorm, Complex.ofReal_one]
  rw [Fintype.sum_eq_single (Fin.elim0 : Spins 0) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),
    Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0), integral_dirac]
  have hμ := p.coarea r s hr hs
  obtain ⟨hπ, hρ⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hwave {n : ℕ} {w : Sector n} (hw : Ordered (cartesian c w)) :
      ∀ᵐ k ∂(volume : Measure (Shell n)),
        x.F.wave n (p.inject n w) (c.hbar⁻¹ • k) =
          symmetrize (cartesian c w) (c.hbar⁻¹ • k) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      (inv_ne_zero c.quantum.ne')).ae (p.same n w hw)
  apply integral_congr_ae
  filter_upwards [hμ.1, hπ.ae (hwave hu), hρ.ae (hwave hv)] with z hz hleft hright
  have hentry {n : ℕ} {w : Sector n} {k : Shell n} (hk : massShell k)
      (hw : x.F.wave n (p.inject n w) (c.hbar⁻¹ • k) =
        symmetrize (cartesian c w) (c.hbar⁻¹ • k)) :
      spectator (r := n) x (p.inject n w) (Fin.elim0 : Shell 0) (Fin.elim0 : Spins 0) k =
        symmetrize w k := by
    simp only [spectator, append_empty]
    change invariant c (x.F.wave n (p.inject n w)) k = symmetrize w k
    unfold invariant
    rw [hw]
    exact invariant_symmetrize_cartesian (c := c) w k hk.1
  simp only [contraction, hentry hz.1 hleft, hentry hz.2.1 hright]

end QG.Scalar.Scattering

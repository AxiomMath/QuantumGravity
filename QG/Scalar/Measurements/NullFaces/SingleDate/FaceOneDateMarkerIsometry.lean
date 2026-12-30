import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerAssembly
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-! The normalized marked sector lifts an entire coherent filling range
into the same Fock completion by a linear isometry. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.ScalarModel hiding assemble
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding (vacancyFock_singleSector vacancyFock_pairing)
open QG.Scalar.Binding.MovingBlockSymmetrization (assemble)
open private appendShellEquiv appendShell_preserving from QG.Scalar.Laboratory.Controls.LabFrameInsertion

private theorem oneDate_compose_shell_ae {n : ℕ} {P : Shell n → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ k : Shell (n+3) ∂volume, ∀ π : Equiv.Perm (Fin (n+3)),
      P (fun i => k (π (Fin.castAdd 3 i))) := by
  let e := appendShellEquiv n 3
  have h₁ : ∀ᵐ k : Shell (n+3) ∂volume, P (fun i => k (Fin.castAdd 3 i)) :=
    ((appendShell_preserving n 3).symm e).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell 3)))).ae h)
  exact ae_all_iff.mpr fun π => (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae h₁

/-- A unit marker sector disjoint from the occupied filling band gives
one isometric marked range on all coherent inputs. Both the formula for
its only occupied sector and the original marker are kept. -/
theorem oneDate_markedRange_isometry {c : Constants} (x : Realized c) {H : Hilbert} {n : ℕ}
    {S : Set Space3} (U : Iso H x.H) (g : Sector 3) (hg : SymmetricSector g)
    (hgUnit : (sectorInner g g).re = 1)
    (hgS : ∀ᵐ p ∂volume, ∀ σ, g p σ ≠ 0 → ∀ i, p i ∉ S)
    (hU : ∀ v, ∀ᵐ p ∂volume, ∀ σ, x.F.wave n (U v) p σ ≠ 0 → ∀ i, p i ∈ S)
    (hZero : ∀ v j, j ≠ n → x.F.wave j (U v) =ᵐ[volume] 0) :
    ∃ W : Iso H x.H, (∀ v j, j ≠ n+3 → x.F.wave j (W v) =ᵐ[volume] 0) ∧
      ∀ v, x.F.wave (n+3) (W v) =ᵐ[volume]
        assemble (n := n) (h := 0) (l := 3) (addSlot (x.F.wave n (U v)) g) := by
  let F := QG.Scalar.Binding.RowTableSpectrum.sectors x
  let Ψ (v : H.E) := assemble (n := n) (h := 0) (l := 3) (addSlot (x.F.wave n (U v)) g)
  have hMass (v : H.E) := oneDate_markedSector_mass (x.F.valid n (U v)) hg (hU v) hgS
  have hSelect (v : H.E) : ∃ w : x.H.E, x.F.wave (n+3) w =ᵐ[volume] Ψ v ∧
      ∀ j, j ≠ n+3 → x.F.wave j w =ᵐ[volume] 0 := vacancyFock_singleSector x.F (hMass v).1
  choose A hAw hAz using hSelect
  have hAdd (v w : H.E) : Ψ (v+w) =ᵐ[volume] Ψ v + Ψ w := by
    have h := F.wave_add n (U v) (U w)
    change x.F.wave n (U v + U w) =ᵐ[volume] x.F.wave n (U v) + x.F.wave n (U w) at h
    rw [← map_add U] at h
    filter_upwards [oneDate_compose_shell_ae h] with k hk
    funext σ
    simp only [Ψ, assemble, symmetrize, Pi.smul_apply, smul_eq_mul, Pi.add_apply, addSlot,
      Function.comp_apply]
    simp_rw [hk, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div, mul_add]
  have hSmul (z : ℂ) (v : H.E) : Ψ (z • v) =ᵐ[volume] z • Ψ v := by
    have h := F.wave_smul n z (U v)
    change x.F.wave n (z • U v) =ᵐ[volume] z • x.F.wave n (U v) at h
    rw [← map_smul U] at h
    filter_upwards [oneDate_compose_shell_ae h] with k hk
    funext σ
    simp only [Ψ, assemble, symmetrize, Pi.smul_apply, smul_eq_mul, addSlot, Function.comp_apply]
    simp_rw [hk, Pi.smul_apply, smul_eq_mul, mul_assoc z, ← Finset.mul_sum, mul_div_assoc]
    ring
  let T : H.E →ₗ[ℂ] x.H.E :=
    { toFun := A
      map_add' := fun v w => by
        apply F.ext
        intro j
        change x.F.wave j (A (v+w)) =ᵐ[volume] x.F.wave j (A v + A w)
        have hF := F.wave_add j (A v) (A w)
        change x.F.wave j (A v + A w) =ᵐ[volume] x.F.wave j (A v) + x.F.wave j (A w) at hF
        by_cases hj : j = n + 3
        · subst j
          filter_upwards [hAw (v+w), hAw v, hAw w, hAdd v w, hF] with k hvw hv hw hEq hF
          rw [hvw, hF, hEq, Pi.add_apply, Pi.add_apply, hv, hw]
        · filter_upwards [hAz (v+w) j hj, hAz v j hj, hAz w j hj, hF] with k hvw hv hw hF
          simp only [hvw, hF, Pi.add_apply, hv, hw, Pi.zero_apply, zero_add]
      map_smul' := fun z v => by
        apply F.ext
        intro j
        change x.F.wave j (A (z • v)) =ᵐ[volume] x.F.wave j (z • A v)
        have hF := F.wave_smul j z (A v)
        change x.F.wave j (z • A v) =ᵐ[volume] z • x.F.wave j (A v) at hF
        by_cases hj : j = n + 3
        · subst j
          filter_upwards [hAw (z • v), hAw v, hSmul z v, hF] with k hz hv hEq hF
          rw [hz, hF, hEq, Pi.smul_apply, Pi.smul_apply, hv]
        · filter_upwards [hAz (z • v) j hj, hAz v j hj, hF] with k hz hv hF
          simp only [hz, hF, Pi.smul_apply, hv, Pi.zero_apply, smul_zero] }
  have hNorm (v : H.E) : ‖T v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hA := congrArg Complex.re (vacancyFock_pairing x.F (hAw v) (hAw v) (hAz v))
    have hU' := congrArg Complex.re (vacancyFock_pairing x.F (v := U v) (w := U v)
      Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl (hZero v))
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hA hU'
    change ‖A v‖ ^ 2 = ‖v‖ ^ 2
    exact hA.trans ((hMass v).2.trans (by rw [hgUnit, mul_one, ← hU', U.norm_map]))
  let W : Iso H x.H := ⟨T,hNorm⟩
  exact ⟨W,hAz,hAw⟩

end QG.Scalar.Laboratory

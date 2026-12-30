import QG.Scalar.Scattering.Radial.SoftAngularEntry
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
import QG.Scalar.Scattering.Clustering.NoSpectators

/-! Only the outgoing packet is averaged here. The scalar marked
kernel has the required relabeling property on conserving shells. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialForms
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

variable {c : Constants} {x : Realized c} {B : KernelRS 2 3} {u : Sector 2} {v : Sector 3}

def SoftOutputPermutation (B : KernelRS 2 3) : Prop :=
  ∀ {p : Shell 2} {q : Shell 3}, massShell p → massShell q → total p = total q →
    ∀ (τ : Equiv.Perm (Fin 3)) i j, B p (q ∘ τ) i (j ∘ τ) = B p q i j

private theorem softOutput_permute (hB : SoftOutputPermutation B) (u : Sector 2) (v : Sector 3)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q) (he : total p = total q) :
    contraction B u (symmetrize v) (p,q) =
      (∑ τ : Equiv.Perm (Fin 3), contraction B u v (p,q ∘ τ)) / (3 : ℕ).factorial := by
  let F (τ : Equiv.Perm (Fin 3)) i (j : Spins 3) := conj (v (q ∘ τ) (j ∘ τ)) * B p q i j * u p i
  have hτ (τ : Equiv.Perm (Fin 3)) i : (∑ j, F τ i j) =
      ∑ j, conj (v (q ∘ τ) j) * B p (q ∘ τ) i j * u p i := by
    let f (j : Spins 3) := conj (v (q ∘ τ) j) * B p (q ∘ τ) i j * u p i
    have h := (Equiv.arrowCongr τ.symm (Equiv.refl Component)).sum_comp f
    change (∑ j, f (j ∘ τ)) = _ at h
    simpa only [f,F,hB hp hq he] using h
  have hsum (i : Spins 2) (j : Spins 3) :
      conj (symmetrize v q j) * B p q i j * u p i =
        (∑ τ : Equiv.Perm (Fin 3), F τ i j) / (3 : ℕ).factorial := by
    simp only [symmetrize,F,map_div₀,map_sum,map_natCast,Finset.sum_mul,div_mul_eq_mul_div]
  simp only [contraction,hsum,← Finset.sum_div]
  congr 1
  calc
    _ = ∑ i, ∑ τ, ∑ j, F τ i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ τ, ∑ i, ∑ j, F τ i j := Finset.sum_comm
    _ = _ := by simp_rw [hτ]

theorem SoftOutputPermutation.entry (hB : SoftOutputPermutation B)
    (p : Packets x) (h : readable p B u v) :
    readable p B u (symmetrize v) ∧
      Canonical.RadialForms.entry p B u (symmetrize v) = Canonical.RadialForms.entry p B u v := by
  let μ := p.measure 2 3
  let f := contraction B u v
  let e (τ : Equiv.Perm (Fin 3)) :=
    (Homeomorph.refl (Shell 2)).prodCongr (shellPermHomeomorph τ)
  have hμ := p.coarea 2 3 (by decide) (by decide)
  have he (τ : Equiv.Perm (Fin 3)) (z : Shell 2 × Shell 3) :
      e τ z = (z.1,z.2 ∘ τ) := by
    change (z.1,shellPermHomeomorph τ z.2) = _
    rw [shellPermHomeomorph_apply]
  have hm (τ : Equiv.Perm (Fin 3)) : MeasurePreserving (e τ) μ μ := by
    rw [funext (he τ)]
    exact conservation_permute_preserving hμ (Equiv.refl _) τ
  have hI (τ) : Integrable (f ∘ e τ) μ := (hm τ).integrable_comp_of_integrable h
  have hEq : contraction B u (symmetrize v) =ᵐ[μ] fun z =>
      (∑ τ, (f ∘ e τ) z) / (3 : ℕ).factorial := by
    filter_upwards [hμ.1] with z hz
    simp only [Function.comp_apply, he]
    exact softOutput_permute hB u v hz.1 hz.2.1 hz.2.2
  refine ⟨((integrable_finsetSum _ fun τ _ => hI τ).div_const _).congr hEq.symm,?_⟩
  change (∫ z, contraction B u (symmetrize v) z ∂μ) = ∫ z, f z ∂μ
  rw [integral_congr_ae hEq,integral_div,integral_finsetSum _ (fun τ _ => hI τ)]
  have hp (τ) : (∫ z, (f ∘ e τ) z ∂μ) = ∫ z, f z ∂μ :=
    (hm τ).integral_comp (e τ).measurableEmbedding f
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3))

/-- Application to the original normalized injections. -/
theorem softLifted_ordered (p : Packets x) (K : BlockLaw) (hK : SoftOutputPermutation (K 2 3))
    {a : ℝ} (ha : 0 < a) (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hi : readable p (K 2 3) (rescalePacket a (symmetrize u)) (softPacket a v)) :
    ScalarModel.lifted p K 2 3 0 (p.inject 2 (rescalePacket a u)) (p.inject 3 (softPacket a v)) =
      entry p (K 2 3) (rescalePacket a (symmetrize u)) (softPacket a v) := by
  have he : symmetrize (rescalePacket a u) = rescalePacket a (symmetrize u) :=
    funext fun k => funext fun i => symmetrize_rescalePacket a u k i
  rw [lifted_no_spectators p K (by decide) (by decide)
    (ordered_rescale c a ha u hu) (ordered_softPacket c ha v hv), he]
  exact (hK.entry p hi).2

end QG.Scalar.Scattering

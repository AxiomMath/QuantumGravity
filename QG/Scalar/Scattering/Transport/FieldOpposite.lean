import QG.Scalar.Scattering.Transport.FieldOppositeRead
import QG.Scalar.Scattering.Transport.FieldRadialOutput
import QG.Scalar.Scattering.Clustering.FieldSplitCharge

/-! The two mixed terms in the field pairing vanish for either placement
of the radial family. The Borel test acts on the split coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Recognition
open private reserve_pair_bound from QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {u v : ℝ → x.H.E}

theorem RadialOutput.split_pair (hu : RadialOutput x ϑ u) (hv : SplitOutput x v)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {r s : ι → ℝ}
    (hr : Tendsto r l (cocompact ℝ)) (hrs : ∀ᶠ t in l, r t * s t ≤ 0) :
    Tendsto (fun t => ⟪v (s t), u (r t)⟫_ℂ) l (𝓝 0) := by
  obtain ⟨M,j,n,p,shapes,w,hw,hp,hu⟩ := hu
  obtain ⟨B,_,hB⟩ := hw.bounded
  have h := (tendsto_finsetSum Finset.univ fun i _ =>
    hv.opposite_read p (n := n) i hr hrs).mul_const B
  simp only [Finset.sum_const_zero, zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  rw [hu (r t), field_free_inner x]
  exact (reserve_pair_bound x p (hp _) _).trans
    (mul_le_mul_of_nonneg_left (hB _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))

private theorem dates_opposite :
    ∀ᶠ t : ℝ × ℝ in atBot ×ˢ atTop, t.1 * t.2 ≤ 0 := by
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot (0 : ℝ)),
    tendsto_snd.eventually (eventually_ge_atTop (0 : ℝ))] with t h₁ h₂
  exact mul_nonpos_of_nonpos_of_nonneg h₁ h₂

theorem RadialOutput.pair_split (hu : RadialOutput x ϑ u) (hv : SplitOutput x v)
    {A : Four → ℂ} (hA : IsBoundedBorel A) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, x.F.charge.bounded A (u t.1)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have h := hu.split_pair (hv.charge (bbStar hA))
    (tendsto_fst.mono_right atBot_le_cocompact) dates_opposite
  refine h.congr fun t => ?_
  rw [← boundedAdj x.F.charge hA, ContinuousLinearMap.adjoint_inner_left]

theorem SplitOutput.pair_radial (hu : SplitOutput x u) (hv : RadialOutput x ϑ v)
    {A : Four → ℂ} (hA : IsBoundedBorel A) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, x.F.charge.bounded A (u t.1)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have hs : ∀ᶠ t : ℝ × ℝ in atBot ×ˢ atTop, t.2 * t.1 ≤ 0 :=
    dates_opposite.mono fun _ h => (mul_comm _ _).trans_le h
  have h := hv.split_pair (hu.charge hA) (tendsto_snd.mono_right atTop_le_cocompact) hs
  simpa only [Function.comp_def, map_zero, inner_conj_symm] using
    (Complex.continuous_conj.tendsto (0 : ℂ)).comp h

end QG.Scalar.Scattering

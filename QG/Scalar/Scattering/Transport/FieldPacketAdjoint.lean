import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Products.FieldEnergyRank
import QG.Scalar.Scattering.Transport.FieldRadialAction

/-! Physical adjoints of phased scalar coordinates. Sorting the phase orbit
gives symmetric multipliers even when the original partition is asymmetric. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : Constants}
  (x : Realized c) {k : ℕ} {q : X → Shell k} (hq : Measurable q)
  (T : x.H.E →L[ℂ] Lp ℂ 2 μ)
  (hT : ∀ {E : Shell k → ℝ} (hm : Measurable E)
    (_he : ∀ (σ : Equiv.Perm (Fin k)) z, E (z ∘ σ) = E z) t v,
    ⇑(T (fieldSectorPhase x hm t v)) =ᵐ[μ] fun z =>
      cis (-(t / c.hbar) * E (q z)) * T v z)

include hT in
private theorem fieldEnergy_adjoint (e : FieldEnergy c k) (u : Lp ℂ 2 μ) (t : ℝ) :
    T.adjoint (trialPhaseIsometry μ ((e.measurable.comp hq).const_mul (-(t / c.hbar))) u) =
      e.family x (T.adjoint u) t := by
  let U := trialPhaseIsometry μ ((e.measurable.comp hq).const_mul (-(t / c.hbar)))
  apply ext_inner_left ℂ
  intro v
  have h : T (fieldSectorPhase x e.measurable (-t) v) = U.symm (T v) := by
    apply Lp.ext
    refine (hT e.measurable e.symm (-t) v).trans ?_
    refine EventuallyEq.trans ?_ (trialPhaseIsometry_ae μ
      ((e.measurable.comp hq).const_mul (-(t / c.hbar))).neg (T v)).symm
    filter_upwards with z
    simp only [Function.comp_apply, Pi.neg_apply, neg_mul, neg_neg, neg_div]
  unfold FieldEnergy.family
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    fieldSectorPhase_adjoint x _ e.symm, ContinuousLinearMap.adjoint_inner_right, h]
  simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm (T v)) u

include hT in
/-- Any coordinate map intertwining symmetric phases returns a modulated
scalar packet to the finite physical span under its Hilbert adjoint. -/
theorem fieldPacketAdjoint {π : SignedPhasePartition k} (hp : FieldMany π)
    (u : Lp ℂ 2 μ) :
    (fun t => T.adjoint (fieldPacketPhase μ c hq π t u)) ∈ fieldFamilies x := by
  obtain ⟨g,hp,h₂,hs⟩ := hp
  obtain ⟨N,E,r,hm,he,hb,hr,hmatch⟩ := fieldEnergyRank c hp
  let e (j : Fin N) : FieldEnergy c k := ⟨g,h₂,hs,E j,hm j,he j,hb j⟩
  let B (j : Fin N) : Set X := q ⁻¹' {z | r z = j}
  have hv (j : Fin N) : MemLp ((B j).indicator u) 2 μ :=
    (Lp.memLp u).indicator ((hr j).preimage hq).nullMeasurableSet
  let v (j : Fin N) := (hv j).toLp _
  let U (j : Fin N) (t : ℝ) := trialPhaseIsometry μ (((hm j).comp hq).const_mul (-(t / c.hbar)))
  have hex (t : ℝ) : fieldPacketPhase μ c hq π t u = ∑ j, U j t (v j) := by
    apply Lp.ext
    refine (fieldPacketPhase_ae μ c hq π t u).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j => U j t (v j))).symm
    have ha : ∀ᵐ z ∂μ, ∀ j, U j t (v j) z =
        cis (-(t / c.hbar) * E j (q z)) * (B j).indicator u z := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [trialPhaseIsometry_ae μ (((hm j).comp hq).const_mul (-(t / c.hbar)))
        (v j), (hv j).coeFn_toLp] with z hz hvz
      exact hz.trans (congrArg (_ * ·) hvz)
    filter_upwards [ha] with z hz
    rw [Finset.sum_eq_single (r (q z))]
    · rw [hz, indicator_of_mem (show z ∈ B (r (q z)) from rfl), hmatch]
      rfl
    · intro j _ hj
      rw [hz, indicator_of_notMem (show z ∉ B j from Ne.symm hj), mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have heq : (fun t => T.adjoint (fieldPacketPhase μ c hq π t u)) =
      ∑ j, (e j).family x (T.adjoint (v j)) := by
    funext t
    rw [hex, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => fieldEnergy_adjoint x hq T hT (e j) (v j) t
  rw [heq]
  exact (fieldFamilies x).sum_mem (fun j _ => (e j).mem x _)

end QG.Scalar.Scattering

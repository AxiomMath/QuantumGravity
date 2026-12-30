import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.Clustering.FastShiftCount
import QG.Scalar.Scattering.Delay.DelayQuarticFree
import QG.Scalar.Scattering.Radial.RadialMotionActive

/-! Exact occupation support of the width-dependent active entries and their dated sums. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private fastShift_cut_count_wave from QG.Scalar.Scattering.Clustering.FastShiftCount
open private delay_number_free_commute delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private physical_eq_of_cartesian_eq from QG.Scalar.Scattering.Radial.RadialMotionActive

variable {c : Constants} {x : Realized c} {p : Packets x} {m l n : ℕ} {B : ℝ}

private theorem lateActive_transform_congr (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {a : ℕ} {u v : Sector (2+a)} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (h : u =ᵐ[volume] v) :
    LogMass.transform ϑ (some w) u =ᵐ[volume] LogMass.transform ϑ (some w) v :=
  physical_eq_of_cartesian_eq (occupationRadialTransform_congr c ϑ hw hu hv
    (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le))

private theorem lateActive_entry_congr (p : Packets x) (K : KernelRS (2+m) (2+l))
    {f f' : Sector (2+m)} {g g' : Sector (2+l)}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    RadialForms.entry p K f g = RadialForms.entry p K f' g' := by
  have hLaw := p.coarea (2+m) (2+l) (by omega) (by omega)
  obtain ⟨hL, hR⟩ := ae_shell_projections hLaw (local_marginals hLaw)
  unfold RadialForms.entry
  apply integral_congr_ae
  filter_upwards [hL.ae hf, hR.ae hg] with z hfz hgz
  simp only [contraction, hfz, hgz]

private theorem lateActive_pairing_congr (p : Packets x) (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {f f' : Sector (2+m)} {g g' : Sector (2+l)}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g')
    (hOf : Ordered (cartesian c f)) (hOf' : Ordered (cartesian c f'))
    (hOg : Ordered (cartesian c g)) (hOg' : Ordered (cartesian c g')) :
    RadialForms.active p ϑ (some w) K f g = RadialForms.active p ϑ (some w) K f' g' := by
  unfold RadialForms.active
  exact congrArg₂ (fun (a b : ℂ) => (a-b)/4)
    (lateActive_entry_congr p K hf (lateActive_transform_congr ϑ hw hOg hOg' hg))
    (lateActive_entry_congr p K (lateActive_transform_congr ϑ hw hOf hOf' hf) hg)

private theorem lateActive_lifted_congr (K : KernelRS (2+m) (2+l))
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (n : ℕ) {u u' v v' : x.H.E}
    (hu : x.F.wave (2+m+n) u =ᵐ[volume] x.F.wave (2+m+n) u')
    (hv : x.F.wave (2+l+n) v =ᵐ[volume] x.F.wave (2+l+n) v') :
    RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u' v' := by
  unfold RadialForms.lifted
  refine congrArg (fun z : ℂ => (RadialForms.coefficient (2+m) (2+l) n : ℂ) * z) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [spectator_ae_eq (r := 2+m) (n := n) u u' hu a,
    spectator_ae_eq (r := 2+l) (n := n) v v' hv a,
    spectator_cartesian_ordered (2+m) n u a, spectator_cartesian_ordered (2+m) n u' a,
    spectator_cartesian_ordered (2+l) n v a, spectator_cartesian_ordered (2+l) n v' a]
    with k hU hV hOU hOU' hOV hOV'
  exact lateActive_pairing_congr p K ϑ hw hU hV hOU hOU' hOV hOV'

/-- An active block only connects the input and output counts formed by appending its spectators. -/
theorem LateLift.active_count {K : KernelRS (2+m) (2+l)} (H : LateLift p K B n)
    (ϑ : Cutoff) (w : ℝ) (L : ℕ) (hw : WidthValid (some w)) :
    H.active ϑ w L = x.F.number.P {((2+l+n : ℕ) : ℝ)} * H.active ϑ w L *
      x.F.number.P {((2+m+n : ℕ) : ℝ)} := by
  let P := x.F.number.P {((2+m+n : ℕ) : ℝ)}
  let Q := x.F.number.P {((2+l+n : ℕ) : ℝ)}
  have hQ : IsSelfAdjoint Q := x.F.number.symm _ (measurableSet_singleton _)
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change ⟪v, H.active ϑ w L u⟫_ℂ = ⟪v, Q (H.active ϑ w L (P u))⟫_ℂ
  rw [← Q.adjoint_inner_left, hQ.adjoint_eq,
    H.active_inner ϑ w L hw u v, H.active_inner ϑ w L hw (P u) (Q v)]
  apply lateActive_lifted_congr K ϑ hw n
  · have he := fastShift_cut_count_wave B L (2+m+n) (2+m+n) u
    rw [ite_eq_left (rfl : (2+m+n : ℕ) = 2+m+n)] at he
    exact he.symm
  · have he := fastShift_cut_count_wave B L (2+l+n) (2+l+n) v
    rw [ite_eq_left (rfl : (2+l+n : ℕ) = 2+l+n)] at he
    exact he.symm

private theorem lateActive_count_of_sandwich {i j D : ℕ} {T : Op x.H}
    (hT : T = x.F.number.P {(j : ℝ)} * T * x.F.number.P {(i : ℝ)})
    (hj : j ≤ i+D) (N : ℕ) (u : x.H.E) (hu : finiteCount x N u) :
    finiteCount x (N+D) (T u) := by
  have he := DFunLike.congr_fun hT u
  change T u = x.F.number.P {(j : ℝ)} (T (x.F.number.P {(i : ℝ)} u)) at he
  rw [he]
  by_cases hi : i ≤ N
  · have hN : (j : ℝ) ∈ Iic ((N+D : ℕ) : ℝ) := mem_Iic.mpr (by exact_mod_cast (show j ≤ N+D by omega))
    unfold finiteCount
    rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _),
      inter_eq_right.mpr (singleton_subset_iff.mpr hN)]
  · have hi' : (i : ℝ) ∉ Iic (N : ℝ) := by simpa only [mem_Iic, Nat.cast_le] using hi
    have hz : x.F.number.P {(i : ℝ)} u = 0 := by
      rw [← show x.F.number.P (Iic (N : ℝ)) u = u from hu, ← mul_apply_eq_comp,
        ← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic,
        singleton_inter_eq_empty.mpr hi']
      have hm := x.F.number.mass u ∅ MeasurableSet.empty
      rw [measureReal_empty, eq_comm, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero] at hm
      exact hm
    simp only [hz, map_zero, finiteCount]

private theorem lateActive_free_count (t : ℝ) {N : ℕ} {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (x.F.free t u) := by
  unfold finiteCount at *
  rw [delay_number_free_commute _ measurableSet_Iic, hu]

/-- A summable active band family and its adjoint obey the same count increment at every free date. -/
theorem late_active_count {K : ℕ → KernelRS (2+m) (2+l)} (H : ∀ j, LateLift p (K j) B n)
    (ϑ : Cutoff) (w : ℕ → ℝ) (L : ℕ) (hw : ∀ j, WidthValid (some (w j)))
    (hs : Summable (fun j => (H j).active ϑ (w j) L)) (t : ℝ) :
    let T := delayFreeConjugate x (∑' j, (H j).active ϑ (w j) L) t
    (∀ N u, finiteCount x N u → finiteCount x (N+(m+l)) (T u)) ∧
      (∀ N u, finiteCount x N u → finiteCount x (N+(m+l)) (T.adjoint u)) := by
  let P := x.F.number.P {((2+m+n : ℕ) : ℝ)}
  let Q := x.F.number.P {((2+l+n : ℕ) : ℝ)}
  let S := ∑' j, (H j).active ϑ (w j) L
  have hsum : S = Q * S * P := by
    apply hs.hasSum.unique
    refine ((hs.hasSum.mul_left Q).mul_right P).congr_fun fun j => ?_
    exact (H j).active_count ϑ (w j) L (hw j)
  have hp := (x.F.number.symm {((2+m+n : ℕ) : ℝ)} (measurableSet_singleton _)).star_eq
  have hq := (x.F.number.symm {((2+l+n : ℕ) : ℝ)} (measurableSet_singleton _)).star_eq
  have hsumAdj : S.adjoint = P * S.adjoint * Q := by
    have h := congrArg star hsum
    simpa only [P, Q, star_mul, hp, hq, mul_assoc, star_eq_adjoint] using h
  change (∀ N u, finiteCount x N u → finiteCount x (N+(m+l)) (delayFreeConjugate x S t u)) ∧
    (∀ N u, finiteCount x N u → finiteCount x (N+(m+l)) ((delayFreeConjugate x S t).adjoint u))
  have hdAdj : (delayFreeConjugate x S t).adjoint = delayFreeConjugate x S.adjoint t := by
    rw [← star_eq_adjoint, delayFreeConjugate, star_mul, star_mul]
    simp only [star_eq_adjoint, delay_free_adjoint, neg_neg, mul_assoc, delayFreeConjugate]
  constructor
  · intro N u hu
    rw [delayFreeConjugate_apply]
    exact lateActive_free_count (-t) (lateActive_count_of_sandwich hsum (by omega)
      N _ (lateActive_free_count t hu))
  · intro N u hu
    rw [hdAdj, delayFreeConjugate_apply]
    exact lateActive_free_count (-t) (lateActive_count_of_sandwich hsumAdj (by omega)
      N _ (lateActive_free_count t hu))

end QG.Scalar.Scattering

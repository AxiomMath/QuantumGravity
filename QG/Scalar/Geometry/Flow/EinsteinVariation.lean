import QG.Scalar.Geometry.Flow.AffineQuotient
import QG.Scalar.Geometry.Flow.AffineFamily
import QG.Scalar.Geometry.Flow.StrongVariation
import QG.Scalar.Geometry.Flow.QuotientLimit
import QG.Scalar.Geometry.Flow.TangentMap
import QG.Scalar.Geometry.Flow.TangentEquation

/-! The actual derivative of the Einstein flow with respect to its initial
data. There is a single size threshold for all smooth directions and all
orders, and the linearized equation holds through both public endpoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

variable {c : Constants} (F : EinsteinFlow c)

/-- The same representative differentiates the flow at every weighted
order, solves the homogeneous linearized equation, and has the prescribed
initial data. The difference quotients converge uniformly in time. -/
theorem first_variation :
    ∃ d > 0, d ≤ F.size ∧ ∀ {δ : ℝ} {x w : Amp}, δ ∈ Ioc 0 d →
      SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy w →
      let v := F.tangent x w
      v 0 =ᵐ[volume] w ∧ F.gradient.Tangent (F.flow x) v (F.time / δ) ∧
      ∃ T > F.time / δ, ∀ m,
        ContDiffOn ℝ ∞ (coordinates m ∘ v) (Ioo (-T) T) ∧
        (∀ t, |t| ≤ T → HasDerivAt (fun h : ℝ => coordinates m (F.flow (x + h • w) t))
          (coordinates m (v t)) 0) ∧
        TendstoUniformlyOn (fun h t => coordinates m
          (variationQuotient h (F.flow (x + h • w) t) (F.flow x t)))
          (coordinates m ∘ v) (𝓝[≠] 0) (Icc (-T) T) := by
  obtain ⟨r, hr, hrF, hc⟩ := F.affine_quotient
  obtain ⟨d, hd, hdF, hf⟩ := F.affine_family hr
  refine ⟨d, hd, hdF, ?_⟩
  intro δ x w hδ hx hsize hw
  obtain ⟨ρ, hρ, T, hT, L, hu, hb, hhigh⟩ := hf hδ hx hsize hw
  let u (h : ℝ) := F.flow (x + h • w)
  have hu₀ : u 0 = F.flow x := by simp only [u, zero_smul, add_zero]
  let M := max 0 (max (L 3) (L 8))
  have hM (m : ℕ) (hm : m ∈ ({3, 8} : Finset ℕ)) : L m ≤ M := by
    apply le_trans _ (le_max_right _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hT' := (div_pos F.sizes.2.1 hδ.1).trans hT
  have hz : |(0 : ℝ)| ≤ ρ := abs_zero.le.trans hρ.le
  obtain ⟨C, hC, hweak⟩ := hc (L := M) hT'.le hρ (le_max_left ..) hx hw hu
    (fun h hh t ht m hm => (hb h hh t ht m).trans (hM m hm))
  let q (h t : ℝ) := variationQuotient h (u h t) (u 0 t)
  let J := Icc (-T) T
  have hq (h : ℝ) (_ : 0 < |h|) (hh : |h| ≤ ρ) (t : ℝ) (ht : t ∈ J) :
      SmoothEnergy (q h t) := fun m => variationQuotient_X _
    (((hu h hh).2 t ht).2.1 m) (((hu 0 hz).2 t ht).2.1 m)
  obtain ⟨v, hv, hl⟩ := strong_quotient_limit (S := J) (q := q) hρ hC hq
    (fun a b ha ha' hb hb' t ht => hweak a b (abs_pos.mp ha) ha' (abs_pos.mp hb) hb' t (abs_le.mpr ht))
    (fun m => by
      obtain ⟨D, hD, hbD⟩ := hhigh m
      exact ⟨D, hD, fun h hh hh' t ht => hbD h (abs_pos.mp hh) hh' t (abs_le.mpr ht)⟩)
  have hdv := F.gradient.strong_variation (u := u) (hrF.trans F.subset) hρ hu hv hl
  have hvF (t : ℝ) (ht : t ∈ J) := F.tangent_spec (y := x) (w := w) (hv t ht)
    (fun m => (hdv m).2.1 t ht)
  have he (m : ℕ) (t : ℝ) (ht : t ∈ J) :
      coordinates m (F.tangent x w t) = coordinates m (v t) :=
    SmallBranch.coordinates_congr ((hvF t ht).1 m) (hv t ht m) (hvF t ht).2
  have ht₀ : (0 : ℝ) ∈ J := ⟨neg_nonpos.mpr hT'.le, hT'.le⟩
  have hinit : v 0 =ᵐ[volume] w := by
    apply SmallBranch.ae_eq_of_coordinates_eq (hv 0 ht₀ 2) (hw 2)
    apply ((hdv 2).2.1 0 ht₀).unique
    have hline : HasDerivAt (fun h : ℝ => coordinates 2 x + h • coordinates 2 w)
        (coordinates 2 w) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 w)).const_add (coordinates 2 x)
    apply hline.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with h hh
    have hh' : |h| < ρ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
    have hsol := hu h hh'.le
    rw [← coordinates_smul h (hw 2), ← coordinates_add (hx 2) (x_smul h (hw 2))]
    exact SmallBranch.coordinates_congr (hsol.2 0 ht₀).1.1 (x_add (hx 2) (x_smul h (hw 2))) hsol.1
  refine ⟨(hvF 0 ht₀).2.trans hinit, ?_, T, hT, fun m => ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    have hti := abs_lt.mp (ht.trans_lt hT)
    have htj : t ∈ J := Ioo_subset_Icc_self hti
    refine ⟨(hvF t htj).1, fun m => ?_⟩
    have heq : F.gradient.linearization (F.flow x t) (F.tangent x w t) =
        F.gradient.linearization (u 0 t) (v t) := by
      rw [hu₀, PhaseGradient.linearization, PhaseGradient.linearization, he 2 t htj]
    change HasDerivAt (coordinates m ∘ F.tangent x w)
      (coordinates m (vectorField (F.gradient.linearization (F.flow x t) (F.tangent x w t)))) t
    rw [heq]
    apply ((hdv m).2.2 t hti).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hti] with s hs
    exact he m s (Ioo_subset_Icc_self hs)
  · exact (hdv m).1.congr fun t ht => he m t (Ioo_subset_Icc_self ht)
  · intro t ht
    rw [he m t (abs_le.mp ht)]
    exact (hdv m).2.1 t (abs_le.mp ht)
  · rw [← hu₀]
    exact (hl m).congr_right (fun ⦃t⦄ ht => (he m t ht).symm)

end QG.Scalar.Geometry.EinsteinFlow

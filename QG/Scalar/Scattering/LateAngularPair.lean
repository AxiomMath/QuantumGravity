import QG.Scalar.Scattering.LateTime.Angles.LateAngularNonpair
import QG.Scalar.Scattering.LateTime.Angles.LatePairImages
import QG.Scalar.Scattering.LateTime.Angles.LatePoleChart
import QG.Scalar.Scattering.LateTime.Angles.LatePoleWidths

/-! A uniform angular estimate for every adjusted two-to-two block.
At fixed resolution first pay for the rotating chart. At the finer
aperture, either use an incoming secant or keep both pole phases. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel Canonical LogMass ActiveBands
open private radial_price_small from QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice

variable {c : Constants} {A : CollisionData} {τ : ℝ} (D : SmoothMixedCollision c A τ)

set_option maxHeartbeats 800000 in
theorem late_angular_pair (n : ℕ) :
    LateAngularModel c n
      (latePositiveBands (adjusted A D.adjustment) c canonicalActiveBands 0 0) := by
  let A' := adjusted A D.adjustment
  obtain ⟨κ,hκ,hfloor⟩ := late_lab_floor A' c D.mark
  obtain ⟨v,hv,hwidth⟩ := D.late_pole_widths
  obtain ⟨e,he,a,C,hC,hpatch⟩ := D.late_pair_patches canonicalActiveBands hv
  obtain ⟨T,hT,hpole⟩ := late_pole_chart c n
  let N := 25*a+1
  obtain ⟨b,hb⟩ := hwidth N T hT
  have he₁ := he.2.trans hv.2.le
  refine ⟨κ,hκ,e,⟨he.1,he₁⟩,N,b,?_⟩
  filter_upwards [hb, Ioc_mem_nhdsGT one_pos, radial_price_small (zero_lt_one.trans_le hC)]
    with ε hwidth hε hsmall α hα K hK
  let δ := ε^25
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hε.1 _,pow_le_one₀ hε.1.le hε.2⟩
  have hJ : 1 ≤ C/δ^a := late_one_le_price hδ hC
  have hcost : C/δ^a ≤ (ε^N)⁻¹ := late_angular_enlarge hε ⟨hε.1,le_rfl⟩ hsmall le_rfl
  have hchart := hpatch δ hδ K hK
  have hf : LateLabFloor κ K := by
    obtain ⟨k,rfl⟩ := hK
    exact hfloor canonicalActiveBands (k+1) 0 0
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j) := by
    obtain ⟨k,rfl⟩ := hK
    exact measurable_lowerClock_block canonicalActiveBands A' c (k+1) 2 2 le_rfl le_rfl i j
  refine ⟨hm,K,LateAngularCorrection.refl,hf,hm,⟨_,hcost,hchart.chart⟩,?_⟩
  have restrict {r B : ℝ} (h : LateAngularBound K r v B) : LateAngularBound K r e B :=
    fun p q ht hq => h p q ht (hq.weaken le_rfl he.2)
  obtain ⟨hbound,broad | ⟨ρ,hρ,hgap,hnear⟩⟩ := hwidth α hα K hK
  · exact Or.inl (restrict broad)
  right
  refine hpole hε hκ.1 hδ.1 he₁ hJ hcost hρ ?_ hf hm ?_ hnear hchart
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost
      (div_nonneg (zero_le_one.trans hT) hε.1.le)) hρ).trans hgap
  intro r hr
  obtain ⟨η,hη,B,hB⟩ := hbound r hr
  exact ⟨η,hη,B,restrict hB⟩

theorem late_angular_all {x : Realized c} (p : Packets x) (m l n : ℕ) :
    LateAngularPass p (adjusted A D.adjustment) canonicalActiveBands m l n :=
  D.late_angular_pass p D.late_angular_pair m l n

end QG.Scalar.Scattering.SmoothMixedCollision

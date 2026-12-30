import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentDual
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentReadable
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentZero

/-! Both signed placements of the radial operator at an escaping
formation date. The insertion time is arbitrary, including zero. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass Canonical.RadialForms
open private softQuartic_radial_mem from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticRead
open private cis_add_radial from QG.Scalar.Scattering.Radial.RadialScalarWaves

variable {c : Constants} {x : Realized c} {P Q U : Set (Shell 2)} {w : ℝ}

private theorem softMoment_cut (p : Packets x) (d : Canonical.ActiveBands.Data)
    (A : CollisionData) (l : ℕ) {u f v : Sector 2}
    (hw : WidthValid (some w)) (hu : ∀ q ∉ U, ∀ i, u q i = 0)
    (hP : ∀ q ∈ U, ∀ s, |s| ≤ 1 → softRadialPair s q ∈ P)
    (hf : SoftRadialFrom w u f)
    (hi : readable p (softQuarticCut d A c P Q l 0) f v) :
    readable p (softMomentKernel d c l Q) f v ∧
      entry p (softQuarticCut d A c P Q l 0) f v = entry p (softMomentKernel d c l Q) f v := by
  have he : contraction (softQuarticCut d A c P Q l 0) f v =ᵐ[p.measure 2 2]
      contraction (softMomentKernel d c l Q) f v := by
    filter_upwards [(p.coarea 2 2 le_rfl le_rfl).1] with z hz
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f z.1 i = 0
    · rw [h,mul_zero,mul_zero]
    have hm := softQuartic_radial_mem hu hP hf hw.2 hz.1 h
    simp only [softQuarticCut,softMomentKernel,hm,true_and,lt_irrefl,ite_false]
  exact ⟨Integrable.congr hi he,integral_congr_ae he⟩

private theorem softMoment_active_eq (p : Packets x) (ϑ : Cutoff) (K : KernelRS 2 2)
    (w s : ℝ) (u v : Sector 2) :
    active p ϑ (some w) K (labTimedSector s u) (labTimedSector s v) =
      (entry p K u (softMomentPV ϑ w s v) - entry p K (softMomentPV ϑ w s u) v) / 4 := by
  have he (f : Sector 2) : labTimedSector s (softMomentPV ϑ w s f) =
      transform ϑ (some w) (labTimedSector s f) := by
    funext q i
    rw [softMomentPV,labTimedSector,labTimedSector,← mul_assoc,cis_add_radial,neg_mul,neg_neg,
      neg_add_cancel]
    simp [cis]
  rw [active,← he v,← he u,radial_entry_labTimed p le_rfl le_rfl,
    radial_entry_labTimed p le_rfl le_rfl]

private theorem softMoment_active_price {a b z μ : ℂ} {C X Y N : ℝ}
    (ha : ‖a‖ ≤ X * (C * N)) (hb : ‖b‖ ≤ Y * N) (hz : ‖z‖ ≤ X * N) :
    ‖(a-b)/4 + μ*z‖ ≤ ((X*C+Y)/4+‖μ‖*X)*N := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,show ‖(4:ℂ)‖ = 4 by norm_num,norm_mul]
  exact (add_le_add (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add ha hb)) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans_eq (by ring)

set_option maxHeartbeats 700000 in
theorem softMoment_active (p : Packets x) (ϑ : Cutoff) (d : Canonical.ActiveBands.Data)
    (A : CollisionData) (l : ℕ)
    (hc : ∃ B ≥ (0:ℝ), ∀ᶠ y in 𝓝[>] (0:ℝ), |A.u y / y - 1| ≤ B*y*(1+|Real.log y|))
    (hP : IsCompact P) (hQ : IsCompact Q)
    (hPf : ∀ q ∈ P, total q ∈ futureCone) (hQf : ∀ q ∈ Q, total q ∈ futureCone)
    (hPU : ∀ q ∈ U, ∀ t, |t| ≤ 1 → softRadialPair t q ∈ P)
    {u : ℕ → Sector 2} (hu : ∀ n, Ordered (cartesian c (u n)))
    (hz : ∀ n, ∀ q ∉ U, ∀ i, u n q i = 0)
    (hdec : ∀ i, SoftMomentDecay (fun n => softMomentWave ϑ (hu n) i))
    (s : ℕ → ℝ) (μ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    let K := softQuarticCut d A c P Q l 0
    let w := Canonical.ActiveBands.width d (2*l+1)
    ∀ᶠ n in atTop, ∀ v, Ordered (cartesian c v) →
      ‖active p ϑ (some w) K (labTimedSector (s n) (u n)) (labTimedSector (s n) v) +
        μ * entry p K (u n) v‖ ≤ ε * normSector (cartesian c v) := by
  intro K w
  have hw : WidthValid (some w) := Canonical.ActiveBands.width_bounds d (2*l+1)
  obtain ⟨X,hX,hx⟩ := softMoment_dual p d l hQ hQf ϑ
    (fun n => softMomentWave_rep ϑ (hu n)) hdec
  obtain ⟨Y,hY,hy⟩ := softMoment_dual p d l hQ hQf ϑ
    (fun n => softMomentPV_rep ϑ hw (hu n) (s n))
    (fun i => (hdec i).conjugate ϑ (radialFourierOperator ϑ w) s)
  have ht := (((hX.mul_const (occupationRadialBound ϑ)).add hY).div_const 4).add
    (hX.const_mul ‖μ‖)
  simp only [zero_mul,zero_add,zero_div,mul_zero] at ht
  filter_upwards [ht.eventually_le_const hε] with n hn v hv
  have h0 (g : Sector 2) (hg : Ordered (cartesian c g)) :
      ‖entry p K (u n) g‖ ≤ X n * normSector (cartesian c g) := by
    obtain ⟨hi,he⟩ := softMoment_cut p d A l hw (hz n) hPU
      (SoftRadialFrom.refl hw.1.le (u n))
      (softMoment_readable p d A hc l hP hQ hPf hQf (hu n) hg)
    exact (congrArg norm he).trans_le ((hx n).2 g hg hi)
  obtain ⟨hv',hb⟩ := softMoment_test_pv ϑ hw hv (s n)
  have ha := (h0 _ hv').trans (mul_le_mul_of_nonneg_left hb (hx n).1)
  have hstep : SoftRadialFrom w (u n) (softMomentPV ϑ w (s n) (u n)) :=
    fun q hq i hi => SoftRadialFrom.timed ϑ hw.1 (s n) (u n) q hq i (right_ne_zero_of_mul hi)
  have hU := (softMoment_test_pv ϑ hw (hu n) (s n)).1
  obtain ⟨hi,he⟩ := softMoment_cut p d A l hw (hz n) hPU hstep
    (softMoment_readable p d A hc l hP hQ hPf hQf hU hv)
  have hY' := (congrArg norm he).trans_le ((hy n).2 v hv hi)
  rw [softMoment_active_eq]
  exact (softMoment_active_price ha hY' (h0 v hv)).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))

end QG.Scalar.Scattering

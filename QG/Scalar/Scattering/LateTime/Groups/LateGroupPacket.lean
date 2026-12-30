import QG.Scalar.Scattering.LateTime.Groups.LateGroupSample
import QG.Scalar.Scattering.LateTime.Groups.LateGroupFibre
import QG.Scalar.Scattering.LateTime.Groups.LateGroupProduct

/-! The two physical half densities turn the translated Cartesian
coefficient into the retained part of the actual scalar transform. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private clusterSphere_cis_add from QG.Scalar.Scattering.Clustering.ClusterSphere
open private late_massShell_shellAt from QG.Scalar.Scattering.LateTime.Angles.LateRestBoost
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {c : Constants} {ϑ : Cutoff} {m n : ℕ} {π : SignedPhasePartition (m+n)}
    {f : Shell n × Shell m → ℂ} {t E D L δ ρ w : ℝ}

def lateGroupPacket (c : Constants) (ϑ : Cutoff) (π : SignedPhasePartition (m+n))
    (t w δ ρ : ℝ) (f : Shell n × Shell m → ℂ) (k : Shell n × Shell m) : ℂ :=
  lateGroupHole ϑ δ ρ (fun r => lateGroupSample c π t (w*r) f k)

def lateGroupPull (c : Constants) (π : SignedPhasePartition (m+n)) (t : ℝ)
    (f : Shell n × Shell m → ℂ) (k : Shell n × Shell m) : ℂ :=
  signedPhaseFactor c π t (lateGroupLabel k) * ((lateGroupDensity c k.2 : ℂ) * f k)

theorem late_group_at_density (c : Constants) (ϑ : Cutoff) (z : Shell n) (v : Space3)
    {q : Shell m} (hq : total q = (1,0)) (hne : ∀ i, q i ≠ 0) (x : ℝ) :
    0 < lateGroupDensity c (lateGroupAt c ϑ z v q x).2 := by
  have hm := late_massShell_shellAt (P:=momentumAt ϑ v x) (momentumAt_future ϑ v x) hq hne
  rw [invariantMass_momentumAt] at hm
  simp only [lateGroupDensity,lateGroupAt,smul_inv_smul₀ c.quantum.ne']
  exact mul_pos (halfDensity_total_pos hm) (jac_pos_of_legs c hm.1)

private theorem late_group_sample_pull (hp : FieldMany π) {k : Shell n × Shell m}
    (hd : lateGroupDensity c k.2 ≠ 0) (u : ℝ) :
    let V := lateGroupSample c π t u f
    lateGroupPull c π t V k = lateGroupPull c π t f (lateGroupPoint c (Real.exp u) k) := by
  intro V
  let p := lateGroupPoint c (Real.exp u) k
  have hphase : signedPhaseFactor c π t (lateGroupLabel k) *
      cis (-t * lateGroupChange c π (Real.exp u) k) =
        signedPhaseFactor c π t (lateGroupLabel p) := by
    obtain ⟨g,hg,_⟩ := hp
    rw [late_group_factor hg,late_group_factor hg,← clusterSphere_cis_add]
    unfold lateGroupChange p
    congr 1
    ring
  have hd' : (lateGroupDensity c k.2 : ℂ) * (lateGroupRatio c (Real.exp u) k.2 : ℂ) =
      (lateGroupDensity c p.2 : ℂ) := by
    rw [← Complex.ofReal_mul,lateGroupRatio,mul_div_cancel₀ _ hd]
    rfl
  change signedPhaseFactor c π t (lateGroupLabel k) *
    ((lateGroupDensity c k.2 : ℂ) * ((lateGroupRatio c (Real.exp u) k.2 : ℂ) *
    (cis (-t * lateGroupChange c π (Real.exp u) k) * f p))) =
    signedPhaseFactor c π t (lateGroupLabel p) * ((lateGroupDensity c p.2 : ℂ) * f p)
  rw [← hphase,← hd']
  ring

theorem late_group_packet_pull (hp : FieldMany π) {z : Shell n} {v : Space3}
    {q : Shell m} (hq : total q = (1,0)) (hne : ∀ i, q i ≠ 0) (x : ℝ) :
    let k := lateGroupAt c ϑ z v q
    lateGroupPull c π t (lateGroupPacket c ϑ π t w δ ρ f) (k x) =
      lateGroupHole ϑ δ ρ (fun r => lateGroupPull c π t f (k (x+w*r))) := by
  intro k
  let g (r : ℝ) := lateGroupSample c π t (w*r) f (k x)
  let A := signedPhaseFactor c π t (lateGroupLabel (k x)) * (lateGroupDensity c (k x).2 : ℂ)
  have h (r : ℝ) : A * g r = lateGroupPull c π t f (k (x+w*r)) := by
    rw [show k (x+w*r) = _ from (late_group_point_at c ϑ z v hq x (w*r)).symm]
    unfold A
    rw [mul_assoc]
    exact late_group_sample_pull hp (late_group_at_density c ϑ z v hq hne x).ne' _
  change _ * (_ * lateGroupHole ϑ δ ρ g) = _
  rw [← mul_assoc,lateGroupHole,lateGroupHole,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change A * (_ • (g (-r)-g r)) = _
  rw [mul_smul_comm,mul_sub,h,h]

theorem late_group_sample_continuous (ϑ : Cutoff) (hp : FieldMany π)
    (hc : ∀ (z : Shell n) (v : Space3) (q : Shell m), total q = (1,0) →
      Continuous (fun y => lateGroupPull c π t f (lateGroupAt c ϑ z v q y)))
    (w : ℝ) (k : Shell n × Shell m) :
    Continuous (fun r => lateGroupSample c π t (w*r) f k) := by
  by_cases hd : lateGroupDensity c k.2 = 0
  · simp only [lateGroupSample,lateGroupWeight,lateGroupRatio,hd,div_zero,Complex.ofReal_zero,
      zero_mul]
    exact continuous_const
  obtain ⟨v,q,x,hq,hk⟩ := late_group_coords c ϑ k (late_group_density_future hd)
  let A := signedPhaseFactor c π t (lateGroupLabel k) * (lateGroupDensity c k.2 : ℂ)
  have hA : A ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.mp ((signedPhaseFactor_norm _ _ _ _).trans_ne one_ne_zero))
    (Complex.ofReal_ne_zero.mpr hd)
  have he : (fun r => lateGroupSample c π t (w*r) f k) =
      fun r => lateGroupPull c π t f (lateGroupAt c ϑ k.1 v q (x+w*r)) / A := by
    funext r
    have hu : lateGroupPoint c (Real.exp (w*r)) k = lateGroupAt c ϑ k.1 v q (x+w*r) :=
      (congrArg (lateGroupPoint c (Real.exp (w*r))) hk).trans (late_group_point_at c ϑ k.1 v hq _ _)
    rw [eq_div_iff hA,← hu,mul_comm]
    unfold A
    rw [mul_assoc]
    exact late_group_sample_pull hp hd _
  rw [he]
  exact ((hc k.1 v q hq).comp (continuous_const.add (continuous_const.mul continuous_id))).div_const A

theorem late_group_packet_profile {K : ℝ}
    (hδ : 0 < δ) (hρ : ρ ∈ Icc δ 1) (hK : 0 ≤ K)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K)
    (hs : ∀ r : ℝ, |r| ≤ ρ → LateGroupProfile c E D L (lateGroupSample c π t (w*r) f))
    (hcont : ∀ k, Continuous (fun r => lateGroupSample c π t (w*r) f k)) :
    LateGroupProfile c E (2*K*D*|Real.log δ|) (2*K*L*|Real.log δ|)
      (lateGroupPacket c ϑ π t w δ ρ f) := by
  refine ⟨fun k => late_group_hole_le hδ hρ hK hc (fun r hr => (hs r hr).size k),?_,?_⟩
  · intro k hk
    obtain ⟨r,hr,hn⟩ := late_group_hole_support hδ hρ.1 hk
    exact (hs r hr).support k hn
  intro k l
  exact (late_group_hole_sub hδ hρ hK hc (hcont k) (hcont l)
    (fun r hr => (hs r hr).lip k l)).trans_eq (by ring)

end QG.Scalar.Scattering

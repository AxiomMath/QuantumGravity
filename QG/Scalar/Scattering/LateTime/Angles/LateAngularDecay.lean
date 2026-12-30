import QG.Scalar.Scattering.LateTime.Angles.LateAngularTrim
import QG.Scalar.Scattering.LateTime.Angles.LateAngularAmplitude
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPairDecay
import QG.Scalar.Scattering.LateTime.Angles.LateAngularResample

/-! Cancellation on the incident fibre of the angular operator. Fix
the total and the outgoing list, then resample two active legs in
different groups. This does not differentiate a previous error. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 140000

def LateAngularFast (c : Constants) (t ε η D L : ℝ) : Prop :=
  η ∈ Ioc (0:ℝ) 1 ∧ 2*η ≤ ε^2 ∧ 16*η^2 ≤ ε^10 ∧
    1 ≤ |t / c.hbar| * η^8 ∧ 8*(D+L) ≤ D*(|t / c.hbar| * η^3)

set_option maxHeartbeats 1200000 in
theorem late_angular_fibre_decay {c : Constants} {m l n : ℕ}
    {t ε η δ D L J B E e : ℝ} {K : KernelRS (2+m) (2+l)}
    {f : Shell n × Shell (2+m) → ℂ} {π : SignedPhasePartition (2+m+n)}
    {q : Shell (2+l)} (hδ : 0 < δ) (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ c.hbar)
    (hd : δ ≤ ε^3) (he : e ≤ 1) (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hB : 1 ≤ B) (hhB : c.hbar⁻¹ ≤ B) (hK : LateAngularBound K δ e J)
    (hq : LateLabRegion δ e q) (hπ : FieldMany π) (hf : LateGroupProfile c E D L f)
    (hr : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (hs : LateAngularSplit π ε f) (hfast : LateAngularFast c t ε η D L)
    (w : Shell n) (i : Spins (2+m)) (j : Spins (2+l))
    (hm : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) :
    ‖∫ v, K v q i j * lateGroupTerm c π t f (w,c.hbar⁻¹ • v)
      ∂occupationFibreMeasure m (total q)‖ ≤
      (occupationRestMeasure m).real univ * (64*(J*B*D)*η) := by
  obtain ⟨A,C,a,b,hA,hC,hAC,ha,hb,hab,hsl⟩ := hs
  obtain ⟨hη,hleg,hpow,hbig,hslow⟩ := hfast
  have hB₀ := zero_le_one.trans hB
  let R (v : Shell (2+m)) := K v q i j * lateGroupTerm c π t f (w,c.hbar⁻¹ • v)
  have hR : Measurable R := (hm.comp (measurable_id'.prodMk measurable_const)).mul
    ((hf.measurable hL π t).comp (measurable_const.prodMk (measurable_id'.const_smul c.hbar⁻¹)))
  refine late_angular_resample (hq.future hδ) (hq.energy.trans he) hab R hR (by positivity [hη.1]) ?_
  intro Q hQ hQ₁ p hp htot hpa hpb hfix
  obtain ⟨d,u,v,hφ⟩ := late_angular_split_phase c hπ hA hC hAC ha hb hQ p hpa hpb hfix w
  let F (x : Angle) := K (p x) q i j * f (w,c.hbar⁻¹ • p x)
  have hF : Measurable F := (hm.comp (hp.prodMk measurable_const)).mul
    ((hf.continuous hL).measurable.comp (measurable_const.prodMk (hp.const_smul c.hbar⁻¹)))
  have hrepr (x : Angle) : R (p x) =
      cis (-(t/c.hbar) * (d + (‖boostedRestPair Q x 0 + u‖ + ‖boostedRestPair Q x 1 + v‖))) * F x := by
    dsimp only [R,F,lateGroupTerm,signedPhaseFactor]
    rw [(hφ x).1,mul_left_comm]
  obtain ⟨hsize,hlip⟩ := late_angular_amplitude hε hh hd hD hL hJ hB hhB hK hq hf hr i j w
    htot (late_angular_resample_dist hQ hQ₁ hpa hpb hfix)
  have hslope : 8*(J*B)*(D+L) ≤ J*B*D*(|t/c.hbar| *η^3) := by
    rw [mul_comm 8,mul_assoc,mul_assoc (J*B) D]
    exact mul_le_mul_of_nonneg_left hslow (by positivity)
  simp_rw [hrepr]
  refine (late_angular_pair_decay hQ hQ₁ hη hbig (by positivity) (by positivity) hslope
    F hF hsize hlip d u v ?_).trans_eq (by ring)
  intro x hx
  have hn : f (w,c.hbar⁻¹ • p x) ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨h₁,h₂,h₃⟩ := (hφ x).2 ε hε hh (hr _ hn) (hsl _ hn)
  exact ⟨hleg.trans h₁,hleg.trans h₂,hpow.trans h₃⟩

end QG.Scalar.Scattering

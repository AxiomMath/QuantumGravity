import QG.Scalar.Scattering.LateTime.Groups.LateGroupDensity
import QG.Scalar.Scattering.LateTime.Groups.LateGroupReach

/-! Divide the change in a grouped frequency by the common displacement
parameter. Only the lengths on the incident side require a lower bound.
The formula also applies to a relative rotation near the matched pole. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lateGroupVelocity_input from QG.Scalar.Scattering.LateTime.Groups.LateGroupVelocity
open private lateGroupDensity_shell from QG.Scalar.Scattering.LateTime.Groups.LateGroupDensity

variable {m n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem LateLocal.restrict {S T : ℝ → Set X} {f : ℝ → X → Y}
    (h : LateLocal S f) (hT : ∀ ε, T ε ⊆ S ε) : LateLocal T f := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,hr.mono fun ε he x hx => he x (hT ε hx)⟩

theorem LateLocal.label {S : ℝ → Set X} {f : ℝ → X → Shell n × Shell m}
    (h : LateLocal S f) : LateLocal S (fun ε x => lateGroupLabel (f ε x)) :=
  h.contraction _ fun k l => (late_group_label_sub k l).le

def lateGroupDivided (π : SignedPhasePartition n) (p q v : Shell n) : ℝ :=
  ∑ a ∈ π, ⟪lateGroupVector a.1 v,lateGroupVector a.1 p + lateGroupVector a.1 q⟫_ℝ /
    (‖lateGroupVector a.1 p‖ + ‖lateGroupVector a.1 q‖)

theorem late_group_divided (π : SignedPhasePartition n) {p q v : Shell n} {d : ℝ}
    (h : p - q = d • v) :
    lateGroupFrequency π p - lateGroupFrequency π q = d * lateGroupDivided π p q v := by
  rw [lateGroupFrequency,lateGroupFrequency,lateGroupDivided,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let P := lateGroupVector a.1 p
  let Q := lateGroupVector a.1 q
  have hv : P-Q = d • lateGroupVector a.1 v := by
    rw [← show lateGroupVector a.1 (p-q) = P-Q from Finset.sum_sub_distrib p q,
      h,lateGroupVector,lateGroupVector,Finset.smul_sum]
    rfl
  change ‖P‖-‖Q‖ = d * (⟪lateGroupVector a.1 v,P+Q⟫_ℝ / (‖P‖+‖Q‖))
  rw [← mul_div_assoc,← real_inner_smul_left,← hv]
  by_cases hsum : ‖P‖ + ‖Q‖ = 0
  · rw [hsum,div_zero]
    linarith only [hsum,norm_nonneg P,norm_nonneg Q]
  rw [eq_div_iff hsum,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm Q P]
  ring

theorem LateLocal.group_divided {S : ℝ → Set X} {p q v : ℝ → X → Shell n}
    (hp : LateLocal S p) (hq : LateLocal S q) (hv : LateLocal S v)
    (π : SignedPhasePartition n) (hπ : IsSignedPhasePartition π)
    (hr : ∀ ε, ∀ k ∈ S ε, LateGroupRegular ε (p ε k)) :
    LateLocal S (fun ε k => lateGroupDivided π (p ε k) (q ε k) (v ε k)) := by
  unfold lateGroupDivided
  apply LateLocal.sum_mem
  intro a ha
  have hu := hp.group_vector a.1
  have hw := hq.group_vector a.1
  exact ((hv.group_vector a.1).inner (hu.add hw)).div (hu.norm.add hw.norm)
    (LateFloor.parameter.mono fun ε k hk =>
      ((hr ε k hk).1 a.1 (hπ.1 a ha)).trans (le_add_of_nonneg_right (norm_nonneg _)))

def lateGroupZone (c : Constants) (m n : ℕ) (ε : ℝ) : Set (ℝ × Shell n × Shell m) :=
  {z ∈ lateGroupRegion c m n ε |
    LateGroupRegular ε (lateGroupLabel (lateGroupPoint c z.1 z.2))}

def lateGroupVelocityList (c : Constants) (a : ℝ) (k : Shell n × Shell m) : Shell (m+n) :=
  lateGroupLabel ((0 : Shell n),lateGroupVelocity c a k.2)

theorem late_group_displacement {c : Constants} {a : ℝ} (ha : 0 < a)
    {k : Shell n × Shell m} (hp : total (c.hbar • k.2) ∈ futureCone) :
    lateGroupLabel (lateGroupPoint c a k) - lateGroupLabel k =
      (a-1) • lateGroupVelocityList c a k := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [lateGroupLabel,lateGroupPoint,lateGroupVelocityList,Pi.sub_apply,
      Pi.smul_apply,Fin.append_left]
    exact late_group_move_velocity c ha _ hp j
  simp only [lateGroupLabel,lateGroupPoint,lateGroupVelocityList,Pi.sub_apply,
      Pi.smul_apply,Fin.append_right,sub_self,Pi.zero_apply,smul_zero]

def lateGroupQuotient (c : Constants) (π : SignedPhasePartition (m+n))
    (z : ℝ × Shell n × Shell m) : ℝ :=
  lateGroupDivided π (lateGroupLabel (lateGroupPoint c z.1 z.2))
    (lateGroupLabel z.2) (lateGroupVelocityList c z.1 z.2)

theorem late_group_quotient (c : Constants) (π : SignedPhasePartition (m+n))
    {a : ℝ} (ha : 0 < a) {k : Shell n × Shell m}
    (hp : total (c.hbar • k.2) ∈ futureCone) :
    lateGroupFrequency π (lateGroupLabel (lateGroupPoint c a k)) -
      lateGroupFrequency π (lateGroupLabel k) = (a-1) * lateGroupQuotient c π (a,k) :=
  late_group_divided π (late_group_displacement ha hp)

theorem LateLocal.group_point (c : Constants) (m n : ℕ) :
    LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupPoint c z.1 z.2) :=
  (lateGroupVelocity_input c m n).snd.fst.pair (LateLocal.group_move c m n)

theorem LateLocal.group_quotient (c : Constants) {π : SignedPhasePartition (m+n)}
    (hp : IsSignedPhasePartition π) :
    LateLocal (lateGroupZone c m n) (fun _ z => lateGroupQuotient c π z) := by
  have hs : ∀ ε, lateGroupZone c m n ε ⊆ lateGroupRegion c m n ε := fun _ _ h => h.1
  have hv : LateLocal (lateGroupRegion c m n) (fun _ z => lateGroupVelocity c z.1 z.2.2) :=
    lateGroupDensity_shell (fun i => LateLocal.group_velocity c m n i)
  exact ((LateLocal.group_point c m n).label.restrict hs).group_divided
    ((lateGroupVelocity_input c m n).snd.label.restrict hs)
    (((LateLocal.const (0 : Shell n)).pair hv).label.restrict hs) π hp (fun _ _ h => h.2)

end QG.Scalar.Scattering

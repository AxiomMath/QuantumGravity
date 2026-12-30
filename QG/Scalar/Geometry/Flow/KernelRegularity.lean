import QG.Scalar.Geometry.Flow.KernelDirection
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Joint regularity of the propagator with the two dates independent. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

variable {c : Constants} (F : EinsteinFlow c)

/-- The same entrance bound controls the initial states and every
intermediate state on the common signed slab. -/
def KernelDomain {P : Type} (x : P → Amp) (O : Set P) (δ T : ℝ) : Prop :=
  ∀ p ∈ O, SmoothEnergy (x p) ∧ xNorm 6 (x p) ≤ δ ∧
    ∀ u, |u| ≤ T → xNorm 6 (F.flow (x p) u) ≤ δ

def KernelRegular (δ T : ℝ) (n : ℕ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {x v : P → Amp} {O : Set P},
    IsOpen O → F.KernelDomain x O δ T →
    (∀ p ∈ O, SmoothEnergy (v p)) →
    (∀ m, ContDiffOn ℝ n (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2)) (O ×ˢ Ioo (-T) T)) →
    (∀ m, ContDiffOn ℝ n (coordinates m ∘ v) O) →
    ∀ m, ContDiffOn ℝ n
      (fun q : P × (ℝ × ℝ) => coordinates m (F.tangent (F.flow (x q.1) q.2.1) (v q.1) (q.2.2-q.2.1)))
      (O ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T))

variable {F}
variable {d K δ T : ℝ}

namespace TangentWindow

theorem kernel_regular_zero (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hT : 4 * T < F.time / δ) : F.KernelRegular δ T 0 := by
  unfold KernelRegular
  intro P _ _ _ x v O hO hx hv cx cv m
  let J := Ioo (-T) T
  let U := O ×ˢ (J ×ˢ J)
  let y (p : P × (ℝ × ℝ)) := F.flow (x p.1) p.2.1
  let z (p : P × (ℝ × ℝ)) := v p.1
  let t (p : P × (ℝ × ℝ)) := p.2.2 - p.2.1
  have hU : IsOpen U := hO.prod (isOpen_Ioo.prod isOpen_Ioo)
  let _ : ProperSpace (P × (ℝ × ℝ)) := FiniteDimensional.proper ℝ _
  change ContDiffOn ℝ (0 : ℕ∞ω) (fun q => coordinates m (F.tangent (y q) (z q) (t q))) U
  refine contDiffOn_zero.mpr (hU.continuousOn_iff.mpr ?_)
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let D := Metric.closedBall p (r / 2)
  have hD : D ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hdata (q : P × (ℝ × ℝ)) (hq : q ∈ D) :
      SmoothEnergy (y q) ∧ SmoothEnergy (z q) ∧ xNorm 6 (y q) ≤ δ ∧ |t q| ≤ F.time / δ := by
    have hq' := hD hq
    obtain ⟨hS, hsize, hbound⟩ := hx q.1 hq'.1
    have ha := abs_lt.mpr hq'.2.1
    have hb := abs_lt.mpr hq'.2.2
    have htime : |q.2.1| ≤ F.time / δ := by linarith [abs_nonneg q.2.1]
    exact ⟨((W.interval hδ hS hsize).solved.2 q.2.1 (abs_le.mp htime)).2.1,
      hv _ hq'.1, hbound _ ha.le, (sub_date_lt hT ha.le hb.le).le⟩
  let proj (q : P × (ℝ × ℝ)) : P × ℝ := (q.1,q.2.1)
  have cp : Continuous proj := continuous_fst.prodMk continuous_snd.fst
  have hpj : MapsTo proj D (O ×ˢ J) := fun q hq => ⟨(hD hq).1, (hD hq).2.1⟩
  have hpf : MapsTo (Prod.fst : P × (ℝ × ℝ) → P) D O := fun q hq => (hD hq).1
  have cy (j : ℕ) : ContinuousOn (coordinates j ∘ y) D :=
    (cx j).continuousOn.comp (f := proj) cp.continuousOn hpj
  have cz (j : ℕ) : ContinuousOn (coordinates j ∘ z) D :=
    (cv j).continuousOn.comp (f := Prod.fst) continuous_fst.continuousOn hpf
  have ct : Continuous t := continuous_snd.snd.sub continuous_snd.fst
  have hc := W.continuous (P := P × (ℝ × ℝ)) (S := D)
    (x := y) (v := z) (t := t) hδ (isCompact_closedBall p (r / 2)) hdata cy cz ct.continuousOn m
  exact (hc p (Metric.mem_closedBall_self (half_pos hr).le)).continuousAt
    (Metric.closedBall_mem_nhds p (half_pos hr))

end TangentWindow

namespace KernelRegular

/-- Pulling back the kernel on a common slab permits both dates and the
direction to depend on the full parameter. -/
theorem moving {n : ℕ} (H : F.KernelRegular δ T n)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {x v : P → Amp} {s t : P → ℝ} {O : Set P}
    (hO : IsOpen O) (hx : F.KernelDomain x O δ T)
    (hv : ∀ p ∈ O, SmoothEnergy (v p))
    (cx : ∀ m, ContDiffOn ℝ n (fun q : P × ℝ => coordinates m (F.flow (x q.1) q.2)) (O ×ˢ Ioo (-T) T))
    (cv : ∀ m, ContDiffOn ℝ n (coordinates m ∘ v) O)
    (cs : ContDiffOn ℝ n s O) (ct : ContDiffOn ℝ n t O)
    (hs : MapsTo s O (Ioo (-T) T)) (ht : MapsTo t O (Ioo (-T) T)) (m : ℕ) :
    ContDiffOn ℝ n (fun p => coordinates m (F.tangent (F.flow (x p) (s p)) (v p) (t p-s p))) O := by
  unfold EinsteinFlow.KernelRegular at H
  let g (p : P) : P × (ℝ × ℝ) := (p,s p,t p)
  have cg : ContDiffOn ℝ n g O := contDiffOn_id.prodMk (cs.prodMk ct)
  have hg : MapsTo g O (O ×ˢ (Ioo (-T) T ×ˢ Ioo (-T) T)) :=
    fun p hp => ⟨hp, hs hp, ht hp⟩
  exact (H (x := x) (v := v) (O := O) hO hx hv cx cv m).comp (f := g) cg hg

end KernelRegular
end QG.Scalar.Geometry.EinsteinFlow

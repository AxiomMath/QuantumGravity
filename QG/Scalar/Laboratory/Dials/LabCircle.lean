import QG.Scalar.Laboratory.Dials.LabCirclePulse
import QG.Scalar.Laboratory.Controls.LabPointer
import QG.Recognition.Spectral

/-! A smooth laboratory circle from the checked occupation gates. -/

noncomputable section
open Set
open scoped Classical Topology
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Recognition
open private circleControl_finite from QG.Scalar.Laboratory.Dials.LabCirclePeriodic

private theorem circleControl_selfAdjoint {H : Hilbert} (F : ℝ → Op H)
    (hF : ∀ u, IsSelfAdjoint (F u)) (u : ℝ) : IsSelfAdjoint (circleControl F u) := by
  rw [circleControl_finite F (u := u) (v := u) ⟨by linarith, by linarith⟩]
  unfold IsSelfAdjoint
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [star_smul, star_trivial, (hF _).star_eq]

private theorem drive_deriv_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ → V} (hB : Function.Periodic B 16) (hDiff : Differentiable ℝ B) :
    Function.Periodic (deriv B) 16 := by
  intro u
  have he : (fun v => B (v + 16)) = B := funext hB
  have hs : HasDerivAt (fun v : ℝ => v + 16) 1 u := (hasDerivAt_id u).add_const 16
  have hd := ((hDiff (u + 16)).hasDerivAt.scomp u hs).deriv
  simp only [Function.comp_def, one_smul] at hd
  rw [he] at hd
  exact hd.symm

private theorem circleDrive_bandwidth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ → V} (hB : Function.Periodic B 16) (hDiff : ContDiff ℝ 2 B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < 1 ∧ ∀ u, 5 * Δ * ‖deriv B u‖ ≤ ε := by
  have hPer := drive_deriv_periodic hB (hDiff.differentiable (by norm_num))
  have hCont := hDiff.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hPer.isBounded_of_continuous (by norm_num) hCont)
  let P := max M 1
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Δ := min (1 / 2) (ε / (5 * P))
  have hΔ : 0 < Δ := lt_min (by norm_num) (div_pos hε (by positivity))
  refine ⟨Δ, hΔ, (min_le_left ..).trans_lt (by norm_num), fun u => ?_⟩
  have hb : ‖deriv B u‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM (mem_range_self u)
  have hδ : Δ ≤ ε / (5 * P) := min_le_right ..
  have hδ' := (le_div_iff₀ (show 0 < 5 * P by positivity)).mp hδ
  calc
    5 * Δ * ‖deriv B u‖ ≤ 5 * Δ * P :=
      mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (by positivity)
    _ = Δ * (5 * P) := by ring
    _ ≤ ε := hδ'

private theorem labMomenta_selfAdjoint {H : Hilbert} (S : Spectrum H)
    {B : ℝ} (hB : 0 < B) : IsSelfAdjoint (S.bounded (fun u => (labMomentumClip B u : ℂ))) := by
  have hc : Continuous (fun u => (labMomentumClip B u : ℂ)) :=
    Complex.continuous_ofReal.comp (labMomentumClip_smooth B 0).continuous
  have hs : HasCompactSupport (fun u => (labMomentumClip B u : ℂ)) := by
    refine (labMomentumClip_valid hB).2.1.mono ?_
    intro u hu
    exact fun h => hu (by
      change (labMomentumClip B u : ℂ) = 0
      rw [h, Complex.ofReal_zero])
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  have hf : IsBoundedBorel (fun u => (labMomentumClip B u : ℂ)) := ⟨hc.measurable, M, hM⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff', boundedAdj S hf]
  congr 1
  funext u
  exact Complex.conj_ofReal _

/-- Every finite schedule of valid frozen generators and smooth means
has a bounded periodic drive, with a normalized pulse narrow enough
for the derivative tolerance. The chosen momentum clip is exact on
the requested interval. The circle preserves every member of the supplied
operator family on the entire period, including the padded dates. -/
theorem exists_labCircle_preserving_family {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
    {A : OscFrame w ι} (D : Ordinary A) {S ε B : ℝ} (hS : 0 < S) (hε : 0 < ε) (hB : 0 < B)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (times : List (ℝ × ℝ)) (hm : times.length = g.length)
    (hSlots : ∀ i : Fin times.length, InteriorSlot S (times.get i))
    {κ : Type*} (Q : κ → Op x.H)
    (hGates : ∀ i : Fin g.length, ∃ K : Op x.H,
      Canonical.Timing.logGate D (g.get i) K ∧ ∀ k, Commute (Q k) K)
    (hClip : ∀ i k, Commute (Q k) ((w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip B u : ℂ)))) :
    ∃ C : Canonical.Timing.Circle D S ε y g times,
      C.cutoff = labMomentumClip B ∧ ∀ k z, Commute (Q k) (C.B z) := by
  choose K hK hQ using hGates
  let rate (i : Fin g.length) := slotProfile S (times.get (Fin.cast hm.symm i))
  have hRate (i : Fin g.length) : slotRate S (times.get (Fin.cast hm.symm i)) (rate i) :=
    slotProfile_rate hS (hSlots _)
  let P (i : ι) := (w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip B u : ℂ))
  let F (t : ℝ) : Op x.H := (∑ i, rate i t • K i) + ∑ i, deriv (y i) t • P i
  have hF (k : ℕ) : ContDiff ℝ k F := by
    apply ContDiff.add <;> apply ContDiff.sum
    · intro i _
      exact ((hRate i).1 k).smul contDiff_const
    · intro i _
      have hd : ContDiff ℝ k (deriv (y i)) := (hy i (k+1)).deriv'
      exact hd.smul contDiff_const
  have hSelf (t : ℝ) : IsSelfAdjoint (F t) := by
    have hP (i : ι) : star (P i) = P i :=
      (labMomenta_selfAdjoint (w.freeΦ (A.p i)) hB).star_eq
    unfold IsSelfAdjoint
    simp only [F, star_add, star_sum, star_smul, star_trivial, fun i => (hK i).1.star_eq, hP]
  let U := circleControl F
  have hp : Function.Periodic U 16 := circleControl_periodic _
  have hu (k : ℕ) : ContDiff ℝ k U := circleControl_smooth (hF k)
  obtain ⟨Δ, hΔ, hΔone, hNarrow⟩ := circleDrive_bandwidth hp (hu 2) hε
  obtain ⟨ψ, hψ⟩ := exists_labClockPulse hΔ
  refine ⟨{ matched := hm
            K := K
            gates := hK
            rate := rate
            smooth := hRate
            cutoff := labMomentumClip B
            clipped := labMomentumClip_valid hB
            B := U
            periodic := hp
            regular := ⟨hu, circleControl_selfAdjoint F hSelf⟩
            step := fun t ht => circleControl_eq F ht
            Δ := Δ
            narrow := ⟨hΔ, hΔone, hNarrow⟩
            ψ := ψ
            pulse := hψ }, rfl, ?_⟩
  intro k z
  change Commute (Q k) (circleControl F z)
  have hFQ (u : ℝ) : Commute (Q k) (F u) := by
    dsimp only [F]
    apply Commute.add_right
    · exact Commute.sum_right _ _ _ (fun i _ => (hQ i k).smul_right (rate i u))
    · exact Commute.sum_right _ _ _ (fun i _ => (hClip i k).smul_right (deriv (y i) u))
  rw [circleControl_finite F (u := z) (v := z) ⟨by linarith, by linarith⟩]
  exact Commute.sum_right _ _ _ (fun n _ => (hFQ _).smul_right _)

/-- A circle preserving a single specified bounded operator. -/
theorem exists_labCircle_preserving {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} (D : Ordinary A)
    {S ε B : ℝ} (hS : 0 < S) (hε : 0 < ε) (hB : 0 < B)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (times : List (ℝ × ℝ)) (hm : times.length = g.length)
    (hSlots : ∀ i : Fin times.length, InteriorSlot S (times.get i))
    (Q : Op x.H)
    (hGates : ∀ i : Fin g.length, ∃ K : Op x.H,
      Canonical.Timing.logGate D (g.get i) K ∧ Commute Q K)
    (hClip : ∀ i, Commute Q ((w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip B u : ℂ)))) :
    ∃ C : Canonical.Timing.Circle D S ε y g times,
      C.cutoff = labMomentumClip B ∧ ∀ z, Commute Q (C.B z) := by
  obtain ⟨C, hCut, hComm⟩ :=
    exists_labCircle_preserving_family D hS hε hB y hy g times hm hSlots (fun _ : Unit => Q)
      (fun i => (hGates i).imp fun K hK => ⟨hK.1, fun _ => hK.2⟩)
      (fun i _ => hClip i)
  exact ⟨C, hCut, hComm ()⟩

/-- Every finite schedule of valid frozen generators and smooth means
has a smooth periodic drive with the requested momentum clip and a
normalized pulse at the prescribed tolerance. -/
theorem exists_labCircle {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
    {A : OscFrame w ι} (D : Ordinary A) {S ε B : ℝ} (hS : 0 < S) (hε : 0 < ε) (hB : 0 < B)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (times : List (ℝ × ℝ)) (hm : times.length = g.length)
    (hSlots : ∀ i : Fin times.length, InteriorSlot S (times.get i))
    (hGates : ∀ i : Fin g.length, ∃ K : Op x.H, Canonical.Timing.logGate D (g.get i) K) :
    ∃ C : Canonical.Timing.Circle D S ε y g times, C.cutoff = labMomentumClip B := by
  obtain ⟨C, hClip, _⟩ := exists_labCircle_preserving D hS hε hB y hy g times hm hSlots 0
    (fun i => (hGates i).imp fun K hK => ⟨hK, Commute.zero_left _⟩)
    (fun _ => Commute.zero_left _)
  exact ⟨C, hClip⟩

end QG.Scalar.Laboratory

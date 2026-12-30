import QG.Scalar.Scattering.Shifts.HardShiftReverseSpectatorDual
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound

/-! Bounded outgoing sections away from zero approximate every spectator
column in Cartesian product square norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private measurable_cartesian_joint from QG.Scalar.Scattering.Shifts.HardShiftSpectatorNorm
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {c : Constants} {x : Realized c}

private theorem reverse_outgoing_representative (n : ℕ) (v : x.H.E) (a : Spins n) :
    ∃ W : Shell n → Sector 3,
      (∀ i, Measurable (fun z : Shell n × Shell 3 => W z.1 z.2 i)) ∧
      (∀ i, MemLp (fun z : Shell n × Shell 3 => cartesian c (W z.1) z.2 i) 2
        ((volume : Measure (Shell n)).prod volume)) ∧
      (∀ᵐ k : Shell n ∂volume, cartesian c (spectator (r := 3) x v k a) =ᵐ[volume] cartesian c (W k)) := by
  obtain ⟨f, hf, _, he⟩ := exists_measurable_symmetric_representative (x.F.valid (3+n) v)
  let G (z : Shell n × Shell 3) := Fin.append z.2 z.1
  let W (k : Shell n) : Sector 3 := invariant c fun p i => f (Fin.append p k) (Fin.append i a)
  have hG : Measurable G := (append_swap_volume_preserving 3 n).measurable
  have hJ : Measurable (fun z : Shell n × Shell 3 => (jac c z.2 : ℂ)) := by
    unfold jac
    fun_prop
  have hM : Measurable (fun z : Shell n × Shell 3 => (z.1,c.hbar⁻¹ • z.2)) := by
    fun_prop
  have hW (i : Spins 3) : Measurable (fun z : Shell n × Shell 3 => W z.1 z.2 i) :=
    hJ.mul ((hf (Fin.append i a)).comp (hG.comp hM))
  have hEq : ∀ᵐ z : Shell n × Shell 3 ∂(volume : Measure (Shell n)).prod volume,
      (fun i : Spins 3 => x.F.wave (3+n) v (G z) (Fin.append i a)) = cartesian c (W z.1) z.2 := by
    have hscale := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3))
      c.quantum.ne').ae (ae_shell_leg_ne_zero 3)
    filter_upwards [(append_swap_volume_preserving 3 n).quasiMeasurePreserving.ae he,
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))).ae hscale] with z hz hleg
    funext i
    simp only [hz, W, G, cartesian, invariant, inv_smul_smul₀ c.quantum.ne']
    exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hleg).ne')).symm
  refine ⟨W, hW, fun i => (wave_append_cartesian_memLp v (Fin.append i a)).ae_eq
    (hEq.mono fun z hz => congrFun hz i), ?_⟩
  apply Measure.ae_ae_of_ae_prod (p := fun z : Shell n × Shell 3 =>
    cartesian c (spectator (r := 3) x v z.1 a) z.2 = cartesian c (W z.1) z.2)
  filter_upwards [cartesian_spectator_eq v a, hEq] with z hz hw
  exact hz.trans hw

private def reverseCutEnergy (D : ℝ) (j : ℕ) := min D (1 / ((j : ℝ) + 1))

private def reverseCutCondition {X : Type*} (D : ℝ) (j : ℕ) (W : X → Sector 3)
    (k : X) (p : Shell 3) : Prop :=
  reverseCutEnergy D j ≤ energy p ∧ ∀ i, ‖W k p i‖ ≤ (j : ℝ)

private def reverseCutSection {X : Type*} (D : ℝ) (j : ℕ) (W : X → Sector 3) : X → Sector 3 :=
  fun k p => if reverseCutCondition D j W k p then W k p else 0

private theorem reverseCutSection_measurable {X : Type*} [MeasurableSpace X] {W : X → Sector 3}
    (hW : ∀ i, Measurable (fun z : X × Shell 3 => W z.1 z.2 i))
    (D : ℝ) (j : ℕ) (i : Spins 3) :
    Measurable (fun z : X × Shell 3 => reverseCutSection D j W z.1 z.2 i) := by
  have hE : Measurable (fun p : Shell 3 => energy p) := by
    change Measurable (fun p : Shell 3 => (total p).1)
    unfold total nullVec
    fun_prop
  have h : MeasurableSet {z : X × Shell 3 | reverseCutCondition D j W z.1 z.2} := by
    simp only [reverseCutCondition, ofPred_and, ofPred_forall]
    exact (measurableSet_le measurable_const (hE.comp measurable_snd)).inter
      (MeasurableSet.iInter fun i => measurableSet_le (hW i).norm measurable_const)
  have hm : Measurable (fun z : X × Shell 3 =>
      if reverseCutCondition D j W z.1 z.2 then W z.1 z.2 i else 0) :=
    (hW i).ite h measurable_const
  convert hm using 1
  funext z
  simp only [reverseCutSection]
  split_ifs <;> rfl

private theorem reverseCutSection_low {X : Type*} (D : ℝ) (j : ℕ) (W : X → Sector 3)
    (k : X) (p : Shell 3) (hp : energy p < reverseCutEnergy D j) : reverseCutSection D j W k p = 0 :=
  ite_eq_right (fun h => hp.not_ge h.1)

private theorem reverseCutSection_bound {X : Type*} (D : ℝ) (j : ℕ) (W : X → Sector 3)
    (k : X) (p : Shell 3) (i : Spins 3) : ‖reverseCutSection D j W k p i‖ ≤ (j : ℝ) := by
  by_cases hz : reverseCutCondition D j W k p
  · simpa only [reverseCutSection, ite_eq_left hz] using hz.2 i
  · simp [reverseCutSection, hz]

private theorem reverseCutSection_cartesian {X : Type*} (c : Constants)
    (D : ℝ) (j : ℕ) (W : X → Sector 3) (k : X) (p : Shell 3) (i : Spins 3) :
    cartesian c (reverseCutSection D j W k) p i =
      if reverseCutCondition D j W k (c.hbar • p) then cartesian c (W k) p i else 0 := by
  by_cases hz : reverseCutCondition D j W k (c.hbar • p) <;> simp [cartesian, reverseCutSection, hz]

private theorem reverseCutSection_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : X → Sector 3}
    (hW : ∀ i, Measurable (fun z : X × Shell 3 => W z.1 z.2 i))
    (hWL : ∀ i, MemLp (fun z : X × Shell 3 => cartesian c (W z.1) z.2 i) 2 (μ.prod volume))
    (D : ℝ) (j : ℕ) (i : Spins 3) :
    MemLp (fun z : X × Shell 3 => cartesian c (reverseCutSection D j W z.1) z.2 i) 2 (μ.prod volume) := by
  refine (hWL i).mono (measurable_cartesian_joint i (reverseCutSection_measurable hW D j i)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [reverseCutSection_cartesian]
  split_ifs <;> simp

private theorem reverseCutSection_error_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : X → Sector 3}
    (hW : ∀ i, Measurable (fun z : X × Shell 3 => W z.1 z.2 i))
    (hWL : ∀ i, MemLp (fun z : X × Shell 3 => cartesian c (W z.1) z.2 i) 2 (μ.prod volume))
    (D : ℝ) (j : ℕ) (i : Spins 3) :
    MemLp (fun z : X × Shell 3 =>
      cartesian c (W z.1) z.2 i - cartesian c (reverseCutSection D j W z.1) z.2 i) 2 (μ.prod volume) :=
  (hWL i).sub (reverseCutSection_memLp hW hWL D j i)

private theorem reverseCutSection_error_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {W : X → Sector 3}
    (hW : ∀ i, Measurable (fun z : X × Shell 3 => W z.1 z.2 i))
    (hWL : ∀ i, MemLp (fun z : X × Shell 3 => cartesian c (W z.1) z.2 i) 2 (μ.prod volume))
    (D : ℝ) (i : Spins 3) :
    Tendsto (fun j => ∫ z : X × Shell 3,
      ‖cartesian c (W z.1) z.2 i - cartesian c (reverseCutSection D j W z.1) z.2 i‖^2
        ∂μ.prod volume) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (X × Shell 3) ℝ (μ := μ.prod volume)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖cartesian c (W z.1) z.2 i‖^2)
    (fun j => ((reverseCutSection_error_memLp hW hWL D j i).integrable_norm_pow (by decide)).aestronglyMeasurable)
    ((hWL i).integrable_norm_pow (by decide)) (fun j => ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _), reverseCutSection_cartesian]
    split_ifs <;> simp
  · have he := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3))
      c.quantum.ne').ae (ae_shell_massShell c (by decide : 2 ≤ 3))
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae he] with z hz
    have hpos : 0 < energy (c.hbar • z.2) := (norm_nonneg _).trans_lt (future_total_of_massShell hz)
    have hE : ∀ᶠ j : ℕ in atTop, reverseCutEnergy D j ≤ energy (c.hbar • z.2) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hpos).mono fun _ h =>
        (min_le_right _ _).trans h.le
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ l : Spins 3, ‖W z.1 (c.hbar • z.2) l‖)
    have hcut : ∀ᶠ j : ℕ in atTop, reverseCutCondition D j W z.1 (c.hbar • z.2) := by
      filter_upwards [hE, eventually_ge_atTop N] with j hj hNj
      exact ⟨hj, fun l => (Finset.single_le_sum (f := fun l : Spins 3 => ‖W z.1 (c.hbar • z.2) l‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ l)).trans (hN.trans (Nat.cast_le.mpr hNj))⟩
    refine tendsto_const_nhds.congr' (hcut.mono fun j hj => ?_)
    simp [reverseCutSection_cartesian, hj]

end QG.Scalar.Scattering

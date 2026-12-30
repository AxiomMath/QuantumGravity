import QG.Scalar.Scattering.LateTime.Angles.LateAngularDecay
import QG.Scalar.Scattering.LateTime.Angles.LateAngularSupport

/-! Return the discarded row to the same Cartesian Hilbert space.
The box price is uniform in all active bands and both signs of time. -/

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 140000

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private late_cartesian_box from QG.Scalar.Scattering.LateTime.Waves.LateManyImage
open private lateAngularFibre lateAngularFibre_sFinite from QG.Scalar.Scattering.LateTime.Angles.LateAngularRow

theorem measurable_lateAngularRow (c : Constants) {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {i : Spins (2+m)} {j : Spins (2+l)}
    {U : Shell n × Shell (2+m) → ℂ} (hU : Measurable U)
    (hm : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) :
    Measurable (lateAngularRow c K i j U) := by
  let F (z : (Shell n × Shell (2+l)) × Shell (2+m)) :=
    lateAngularPull c K z.2 (c.hbar • z.1.2) i j * U (z.1.1,c.hbar⁻¹ • z.2)
  have hF : Measurable F := ((measurable_lateAngularPull c hm).comp
    (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).const_smul c.hbar))).mul
    (hU.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.const_smul c.hbar⁻¹)))
  let : IsSFiniteKernel (lateAngularFibre c m l n) := lateAngularFibre_sFinite c m l n
  change Measurable (fun z => lateAngularRow c K i j U z)
  simp_rw [late_angular_pull_row]
  exact (hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=lateAngularFibre c m l n)).measurable

set_option maxHeartbeats 850000 in
theorem late_angular_discard (c : Constants) (m l n : ℕ) :
    ∃ a : ℕ, ∃ C ≥ (1:ℝ), ∃ M ≥ (0:ℝ),
    ∀ {t ε η δ κ D L E e B : ℝ} {K : KernelRS (2+m) (2+l)}
      {f : Shell n × Shell (2+m) → ℂ} {π : SignedPhasePartition (2+m+n)},
      δ ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 → ε ≤ c.hbar → δ ≤ ε^3 →
      κ ∈ Ioc (0:ℝ) 1 → δ ≤ κ*(ε^3)^8 → E ≤ e → e ≤ 1 → E ≤ c.hbar →
      0 ≤ D → 0 ≤ L → C/δ^a ≤ B → FieldMany π → LateGroupProfile c E D L f →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      LateAngularSplit π ε f → LateAngularFast c t ε η D L →
      LateLabFloor κ K → LateAngularBound K δ e B →
      ∀ (i : Spins (2+m)) (j : Spins (2+l)),
        Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j) →
        ∃ v : LowerClockCartesianL2 l n,
          ⇑v =ᵐ[(volume : Measure (Shell n)).prod volume] lateAngularRow c K i j (lateGroupTerm c π t f) ∧
          ‖v‖ ≤ M*B^3*D*η := by
  obtain ⟨a,C,hC,hpull⟩ := late_angular_pull_bound c (2+m) (2+l)
  obtain ⟨A,hA,hbox⟩ := late_cartesian_box l n
  let V := (occupationRestMeasure m).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hh := inv_pos.mpr c.quantum
  have hC' : 1 ≤ C + c.hbar⁻¹ := le_add_of_le_of_nonneg hC hh.le
  refine ⟨a,C+c.hbar⁻¹,hC',A*V*256,by positivity,?_⟩
  intro t ε η δ κ D L E e B K f π hδ hε hεh hd hκ hd' he he' hE hD hL hB hπ hf hr
    hs hfast hfloor hb i j hm
  have hB₁ := (late_one_le_price hδ hC').trans hB
  have hB₀ := zero_le_one.trans hB₁
  have hhB : c.hbar⁻¹ ≤ B := (le_add_of_nonneg_left (zero_le_one.trans hC)).trans
    ((le_div_self (zero_le_one.trans hC') (pow_pos hδ.1 a) (pow_le_one₀ hδ.1.le hδ.2)).trans hB)
  have hpull' := hpull hδ he' ((div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hh.le) (pow_nonneg hδ.1.le a)).trans hB) hb
  let F := lateAngularRow c K i j (lateGroupTerm c π t f)
  have hsup (z) (hz : F z ≠ 0) := late_angular_support hfloor hκ hε hεh (he.trans he') hE hf hr hz
  let W := V * (64*(4*B^2*B*D)*η)
  have hW : 0 ≤ W := by unfold W; positivity [hfast.1.1]
  have hpoint (z) : ‖F z‖ ≤ W := by
    by_cases hz : F z = 0
    · rwa [hz,norm_zero]
    have hq := (hsup z hz).2.2
    have hq' : LateLabRegion δ e (c.hbar • z.2) :=
      ⟨hq.energy.trans he,hd'.trans hq.mass,fun a => hd'.trans (hq.leg a)⟩
    rw [show F z = _ from late_angular_pull_row c K i j (lateGroupTerm c π t f) z]
    exact late_angular_fibre_decay hδ.1 hε hεh hd he' hD hL (by positivity) hB₁
      hhB hpull' hq' hπ hf hr hs hfast z.1 i j (measurable_lateAngularPull c hm)
  obtain ⟨v,hv,hsize⟩ := hbox hW F (measurable_lateAngularRow c (hf.measurable hL π t) hm)
    (fun z hz => (late_group_label_norm z).trans_le (hsup z hz).1) hpoint
  exact ⟨v,hv,hsize.trans_eq (by unfold W; ring)⟩

end QG.Scalar.Scattering

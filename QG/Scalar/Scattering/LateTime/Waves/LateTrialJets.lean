import QG.Scalar.Scattering.LateTime.Waves.LateTrialJetPrice
import QG.Scalar.Scattering.LateTime.Groups.LateHardLine
import QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
import QG.Scalar.Scattering.LateTime.Waves.LateTrialSection

/-! Uniform incident jets for the actual symmetrized and dilated trials. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
open private lateBoxBound_integral from QG.Scalar.Scattering.LateTime.Waves.LateTrialJetPrice
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {m : ℕ} {P : Set (Shell (2+m))}
    {F : Set (Sector (2+m))}

theorem late_trial_jets (p : Packets x) (ϑ : Cutoff)
    (hP : IsCompact P) (hp : ∀ k ∈ P, massShell k) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1, ∀ u ∈ F, ∀ s : Spins 0,
      LateRadialJets ϑ m 0 (activeSpectatorRestHalfDensity ϑ m 0 (p.trial a u) s) (C/a^8) := by
  have hlegs : ∀ k ∈ permutedShellSet P, massShell k := by
    rintro k ⟨σ,hσ⟩
    exact (massShell_perm σ k).mp (hp _ hσ)
  obtain ⟨R,hR,hbox⟩ := late_hard_box ϑ (compact_permutedShellSet hP) hlegs
    (late_smooth_symmetrize hP hF)
  let E := Real.sqrt (R^2 + massAt ϑ (R+2)^2)
  have hE : 0 < E := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨C,hC,hprice⟩ := late_trial_jet_price ϑ m hR (massAt_pos ϑ (-R-2)) hE
  obtain ⟨_,_,hint⟩ := lateBoxBound_integral m R
  refine ⟨C,hC,fun a ha u hu s => hprice a ha _ (fun i => ⟨(hint a).1,?_⟩)⟩
  let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
  let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) :=
    Measure.prod.instSFinite
  have hq : ∀ᵐ z ∂activeSpectatorRestMeasure m 0, total z.2.2 = (1,0) ∧ massShell z.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      ((ae_occupationRestMeasure_total m).and (ae_occupationRestMeasure_massShell m)))
  filter_upwards [hq,late_trial_section p ϑ ha.1 (hF.1 u hu).2.1 s i] with z hz hsec
  let v := a⁻¹ • z.2.1
  have hv : a • v = z.2.1 := smul_inv_smul₀ ha.1.ne' _
  have h := hbox (symmetrize u) (mem_image_of_mem _ hu) v z.2.2 hz.1 hz.2.1 i
  obtain ⟨hd,hs,hb⟩ := late_hard_line ϑ ha v h.1 h.2
  rw [hv] at hb
  refine ⟨?_,_,hd,hsec.trans ?_,hs,hb⟩
  · unfold lateBoxBound
    split <;> positivity
  refine Eventually.of_forall fun y => ?_
  exact (congrArg (fun w => restWave ϑ w z.2.2 (rescalePacket a (symmetrize u)) y i)
    hv.symm).trans (restWave_rescalePacket ϑ ha.1 (by omega) v z.2.2 (symmetrize u) y i)

/-- The prescribed energy and count projections preserve these bounds
uniformly over every admissible count cut on the small trial. -/
theorem late_trial_cut_jets (p : Packets x) (ϑ : Cutoff)
    (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ k ∈ P, (∀ i, δ ≤ ‖k i‖) ∧ δ ≤ invariantMass (total k))
    (hF : SmoothPackets c F P) {B : ℝ} (hB : 0 < B) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ L ≥ 2+m,
      LowerClock.cut x B L (p.trial a u) = p.trial a u ∧
      ∀ s, LateRadialJets ϑ m 0
        (activeSpectatorRestHalfDensity ϑ m 0 (LowerClock.cut x B L (p.trial a u)) s)
        (C/a^8) := by
  obtain ⟨C,hC,hj⟩ := late_trial_jets p ϑ hP (fun k hk =>
    ⟨fun i => norm_pos_iff.mp (hδ.trans_le ((hp k hk).1 i)),hδ.trans_le (hp k hk).2⟩) hF
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    fastTrial_free_cut p (by omega) hP hδ (fun k hk => (hp k hk).1) hB]
    with a ha hcut u hu L hL
  have he := ((hcut u (hF.1 u hu).1 (hF.1 u hu).2.1 0).2.2 L hL).2
  rw [lowerClock_free_zero] at he
  change LowerClock.cut x B L (p.trial a u) = p.trial a u at he
  rw [he]
  exact ⟨rfl,hj a ha u hu⟩

end QG.Scalar.Scattering

import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerRapidComparison
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison

/-! Strong-exit comparison on the same coherent initial partner space and
the same two installed microscopic visits. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

set_option maxHeartbeats 900000

open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private propagation from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private partnerEmpty_recovers partnerEmpty_iterate partnerExitStep_iterate_support
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private theorem initial_slot (m : ℕ) :
    PartnerComparison.initial (data G A B E hmargin decay) m ≤
      partnerSlotSupport x d D H (0 ≤ ·) := by
  have hVac : x.o ∈ visitSlotSpace x H d (0 ≤ ·) := by
    unfold visitSlotSpace visitCoherentSubspace
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨0, zero_amplitude, fun _ _ => by simp [pairAmp], ?_⟩
    rw [visitSectors_expVec x _ zero_amplitude]
    exact x.Q.vacuum
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, i⟩, rfl⟩
  change partnerBody x d D m j (some i) x.o ∈ _
  classical
  unfold partnerBody
  split_ifs with h
  · let k : PartnerBodyIndex d D := ⟨m, j, ⟨some i, h⟩⟩
    intro k'
    change lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 k x.o k' ∈ _
    by_cases he : k' = k
    · rw [he, lp.single_apply_self]
      exact hVac
    · rw [lp.single_apply_ne _ _ _ he]
      exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

private theorem extracted_free (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    {v : (partnerBodyHilbert x d D).E} (hv : v ∈ partnerSlotSupport x d D H (0 ≤ ·))
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    let C := (contact G A B E hmargin decay τ hτ).map
    let U := partnerExitStep x d D C
    let I := partnerEmpty x d D
    U^[k] (I (extraction I (U^[n] v))) = I ((visitFree d x)^[k] (extraction I (U^[n] v))) := by
  let C := (contact G A B E hmargin decay τ hτ).map
  let Q := propagation G A B E hmargin decay τ hτ
  have ht := partnerExitStep_iterate_support x d D H G.spacing_pos C Q 0 n hv
  have he : min ((0 : ℤ) + n) 1 = 1 := min_eq_right (by omega)
  rw [he] at ht
  apply partnerEmpty_iterate x d D H G.spacing_pos C Q _ k
  rw [partnerEmpty_recovers]
  exact ht _

/-- A single quantitative tail bound for the unthinned visit pays the
strong-exit comparison and both later residual bounds. The prefix starts
at vacuum on all incident field legs. -/
theorem finished_of_prefix (m n : ℕ) (hn : 0 < n) {ε δ : ℝ}
    (v : (partnerBodyHilbert x d D).E)
    (hv : v ∈ PartnerComparison.initial (data G A B E hmargin decay) m)
    (hprefix : let W := data G A B E hmargin decay
      ‖W.Uphys^[n] v - W.U^[n] v‖ ≤ ε)
    (htail : let W := data G A B E hmargin decay
      ‖(1 - projector W.empty) (W.U^[n] v)‖ ≤ δ) :
    PartnerComparison.Finished (data G A B E hmargin decay) n (2 * (ε + δ)) v := by
  let W := data G A B E hmargin decay
  have hslot := initial_slot G A B E hmargin decay m hv
  have hU : ∀ k : ℕ, W.Uphys^[k] (W.empty (extraction W.empty (W.Uphys^[n] v))) =
      W.empty ((walk (x := x) (H := H) G A E decay).S^[k] (extraction W.empty (W.Uphys^[n] v))) :=
    extracted_free G A B E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P) hslot hn
  have hV : ∀ k : ℕ, W.U^[k] (W.empty (extraction W.empty (W.U^[n] v))) =
      W.empty ((walk (x := x) (H := H) G A E decay).S^[k] (extraction W.empty (W.U^[n] v))) :=
    extracted_free G A B E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hslot hn
  have hu : Tendsto (fun k => visitExitAt W.Uphys (walk (x := x) (H := H) G A E decay).S W.empty k v)
      atTop (𝓝 (W.outPhys v)) :=
    (W.exitWavePhys v).congr (fun n => (visitExitAt_apply _ _ _ n v).symm)
  have hw : Tendsto (fun k => visitExitAt W.U (walk (x := x) (H := H) G A E decay).S W.empty k v)
      atTop (𝓝 (W.out v)) :=
    (W.exitWave v).congr (fun n => (visitExitAt_apply _ _ _ n v).symm)
  have hs := visitExits_compare_of_prefix W.Uphys W.U (walk (x := x) (H := H) G A E decay).S
    W.empty W.outPhys W.out v n hu hw hU hV hprefix htail
  have hε := (norm_nonneg _).trans hprefix
  have hδ := (norm_nonneg _).trans htail
  refine ⟨hs.1, fun k hk => ⟨?_, ?_⟩⟩
  · exact (hs.2 k hk).1.trans (by linarith)
  · exact (hs.2 k hk).2.trans (by linarith)

/-- For polynomially many visits, rapid extinction in the
comparison walk on the actual coherent initial ball gives rapid
comparison of the original strong exits and both terminal tails. -/
theorem eventually_finished {C a k : ℝ} (hC : 1 < C) (b : ℕ)
    (ha : 0 < a) (hk : 0 ≤ k) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
    ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
      (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ b →
    ∀ (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
      (m n : ℕ), 0 < n → (n : ℝ) ≤ r j ^ k →
      ∀ v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m,
      let W := data G A K E hmargin decay
      ‖(1 - projector W.empty) (W.U^[n] v)‖ ≤ r j ^ (-(a + 1)) →
        PartnerComparison.Finished W n (r j ^ (-a)) v := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_compareVisit (x := x) (H := H) (F := F)
    hC b (show 0 < a + 1 by linarith) hk, hr.eventually_ge_atTop 4] with j hj hlarge s hs d μ D
      P hPC hPB G A K E hmargin decay m n hn hN v hv W htail
  let ε := r j ^ (-(a + 1))
  have hrpos : 0 < r j := (by norm_num : (0 : ℝ) < 4).trans_le hlarge
  have hε : 0 ≤ ε := Real.rpow_nonneg hrpos.le _
  have hprefix := (hj s hs P hPC hPB G A K E hmargin decay v n hN).1
  have hcompare := finished_of_prefix G A K E hmargin decay m n hn v hv.1
    (hprefix.trans (mul_le_of_le_one_right hε hv.2)) htail
  have hbudget : 2 * (ε + ε) ≤ r j ^ (-a) := by
    calc
      _ = 4 * ε := by ring
      _ ≤ r j * ε := mul_le_mul_of_nonneg_right hlarge hε
      _ = r j ^ (1 : ℝ) * ε := by rw [Real.rpow_one]
      _ = _ := by
        unfold ε
        rw [← Real.rpow_add hrpos]
        congr 1
        ring
  exact ⟨hcompare.1.trans hbudget, fun k hk =>
    ⟨(hcompare.2 k hk).1.trans hbudget, (hcompare.2 k hk).2.trans hbudget⟩⟩

end QG.Scalar.Microscopic.StationaryExterior

import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerTerminalBudget

/-! The finite terminal budget evaluated on the original occupied
coherent initial span and the literal unthinned vacuum matrices. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private matrix propagation from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private theorem initial_past_level (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    v ∈ partnerSlotSupport x d D H (1 ≤ ·) ∧
      ∀ i : PartnerBodyIndex d D, i.1 ≠ m → v i = 0 := by
  have hVac : x.o ∈ visitSlotSpace x H d (1 ≤ ·) := by
    unfold visitSlotSpace visitCoherentSubspace
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨0, zero_amplitude, fun _ _ => by simp [pairAmp], ?_⟩
    rw [visitSectors_expVec x _ zero_amplitude]
    exact x.Q.vacuum
  change v ∈ Submodule.span ℂ (Set.range fun p : Fin (dimension d m) × D.Index =>
    partnerBody x d D m p.1 (some p.2) x.o) at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨⟨j,a⟩, rfl⟩
    dsimp only [partnerBody]
    split_ifs with h
    · let b : PartnerBodyIndex d D := ⟨m,j,⟨some a,h⟩⟩
      constructor
      · intro i
        change lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 b x.o i ∈ _
        by_cases hi : i = b
        · rw [hi, lp.single_apply_self]
          exact hVac
        · rw [lp.single_apply_ne _ _ _ hi]
          exact Submodule.zero_mem _
      · intro i hi
        exact lp.single_apply_ne _ _ _ (fun he => by subst i; exact hi rfl)
    · exact ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  | zero => exact ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    exact ⟨Submodule.add_mem _ hv.1 hw.1, fun i hi => by
      change v i + w i = 0
      rw [hv.2 i hi, hw.2 i hi, add_zero]⟩
  | smul z v _ hv =>
    exact ⟨Submodule.smul_mem _ z hv.1, fun i hi => by
      change z • v i = 0
      rw [hv.2 i hi, smul_zero]⟩

/-- Quantitative residual for the original unthinned terminal walk, from
finite powers of the exact exterior vacuum block before its label replication. -/
theorem terminal_residual_le (m k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε)
    (hblocks : ∀ l > 0, l ≤ m →
      (Fintype.card (PartnerLevelRows d D l) : ℝ)^2 *
        ‖partnerLabelReturn d D l
          (visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A E) l) ^ k‖ ≤ ε)
    {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    ‖(1 - projector W.empty) (W.U^[m * k] v)‖ ≤ (m : ℝ) * ε * ‖v‖ := by
  let τ : ℕ → ℝ := fun _ => 1
  have hτ (l : ℕ) : τ l ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let T := propagation G A K E hmargin decay τ hτ
  have hi := initial_past_level G A K E hmargin decay m hv
  apply partnerTerminal_residual_le_of_matrix G.spacing_pos T m k hk hε _ hi.1 (fun i hiM => hi.2 i hiM.ne')
  intro l hl hlm
  have hmatrix : T.matrix l = partnerLabelReturn d D l
      (visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A E) l) :=
    partnerVacuumReturn_of_label_read d D (matrix G A K E hmargin decay τ hτ) l _
      (vacuum_unthinned G A K E hmargin decay τ hτ hl rfl)
  rw [hmatrix]
  exact hblocks l hl hlm

/-- At each fixed setting and initial level, one finite comparison
cutoff works on the entire coherent unit ball. -/
theorem exists_terminal_residual_bound (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k > 0, ∀ v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m,
      let W := data G A K E hmargin decay
      ‖(1 - projector W.empty) (W.U^[m * k] v)‖ ≤ δ := by
  let ε := δ / ((m : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let τ : ℕ → ℝ := fun _ => 1
  have hτ (l : ℕ) : τ l ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hall (l : ℕ) (hl : l ∈ Finset.Ioc 0 m) : ∀ᶠ k : ℕ in atTop,
      (Fintype.card (PartnerLevelRows d D l) : ℝ)^2 *
        ‖partnerLabelReturn d D l
          (visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A E) l) ^ k‖ ≤ ε := by
    have hl₀ := (Finset.mem_Ioc.mp hl).1
    have hmatrix : (propagation G A K E hmargin decay τ hτ).matrix l =
        partnerLabelReturn d D l
          (visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A E) l) :=
      partnerVacuumReturn_of_label_read d D (matrix G A K E hmargin decay τ hτ) l _
        (vacuum_unthinned G A K E hmargin decay τ hτ hl₀ rfl)
    rw [← hmatrix]
    have ht := (comparison_decay G A K E hmargin decay l hl₀).const_mul
      ((Fintype.card (PartnerLevelRows d D l) : ℝ)^2)
    rw [mul_zero] at ht
    exact ht.eventually_le_const hε
  have htail := (eventually_all_finset (I := Finset.Ioc 0 m)).mpr hall
  obtain ⟨k, hk, hpow⟩ := ((eventually_gt_atTop (0 : ℕ)).and htail).exists
  refine ⟨k, hk, fun v hv => ?_⟩
  have h := terminal_residual_le G A K E hmargin decay m k hk hε.le
    (fun l hl hml => hpow l (Finset.mem_Ioc.mpr ⟨hl,hml⟩)) hv.1
  refine h.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ (m : ℝ) * ε) hv.2).trans ?_)
  unfold ε
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hδ.le])

/-- At polynomial dates the installed strong-exit comparison follows
from an explicit finite power budget on the comparison vacuum matrices. -/
theorem eventually_finished_of_matrix {C a b : ℝ} (hC : 1 < C) (pairs : ℕ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
    ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
      (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ pairs →
    ∀ (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
        ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
      (m k : ℕ), 0 < m → 0 < k → ((m * k : ℕ) : ℝ) ≤ r j ^ b →
      (∀ l > 0, l ≤ m →
        (Fintype.card (PartnerLevelRows d D l) : ℝ)^2 *
          ‖partnerLabelReturn d D l
            (visitVacuumMatrix d (stationaryGatesWithExterior (F := F) G A E) l) ^ k‖ ≤
          r j ^ (-(a + 1)) / m) →
      ∀ v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m,
      PartnerComparison.Finished (data G A K E hmargin decay) (m * k) (r j ^ (-a)) v := by
  filter_upwards [eventually_finished (x := x) (H := H) (F := F) hC pairs ha hb]
    with j hj s hs d μ D P hPC hPp G A K E hmargin decay m k hm hk hmk hpow v hv
  apply hj s hs P hPC hPp G A K E hmargin decay m (m * k) (Nat.mul_pos hm hk) hmk v hv
  have hε : 0 ≤ r j ^ (-(a + 1)) / (m : ℝ) := by unfold r; positivity
  refine (terminal_residual_le G A K E hmargin decay m k hk hε hpow hv.1).trans ?_
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ (m : ℝ) *
    (r j ^ (-(a + 1)) / (m : ℝ))) hv.2).trans_eq ?_
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')

end QG.Scalar.Microscopic.StationaryExterior

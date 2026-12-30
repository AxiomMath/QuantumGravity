import QG.Scalar.Dynamics.Radiation.Shifts.CappedShift
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Capped composition and the sharp unrestricted bound on a signed closing list. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open private physicalColumn physicalColumn_peel cis_neg_mul
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private physical_wait_zero from QG.Scalar.Dynamics.Radiation.Counting.ClosingListExit

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem graphBound_cis {m C : ℝ} {v : x.H.E} (θ : ℝ)
    (h : x.F.energy.graphBound m v C) : x.F.energy.graphBound m (cis θ • v) C := by
  obtain ⟨y,hy,hyn⟩ := h
  refine ⟨cis θ • y, graphMem.mpr ((x.F.energy.power m).graph.smul_mem _ (graphMem.mp hy)), ?_⟩
  rwa [norm_smul, show ‖cis θ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

theorem CappedOrders.of_phase {U V : ℕ → Op x.H} (hU : CappedOrders x L U)
    (θ : ℕ → ℝ) (h : ∀ᶠ n in atTop, ∀ v, U n v = cis (θ n) • V n v) :
    CappedOrders x L V := by
  intro m p hm hp ρ hρ hρ'
  obtain ⟨C,hC,hPrice⟩ := hU m p hm hp ρ hρ hρ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hPrice] with n hn hP v z hz
  have hShift := graphBound_cis (-(θ n)) (hP v z hz)
  rwa [hn, smul_smul, cis_neg_mul, one_smul] at hShift

/-- The capped orders compose along a signed list when each capped suffix supplies
an unrestricted price at a fixed positive order. -/
theorem closingList_capped_of_pulses (w : Field x)
    (hL : Tendsto L atTop atTop)
    (hPulse : ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      CappedOrders x L (comovingExit w (closingPulse c t z hz) L b))
    (hFull : ∀ {d}, closing c d → CappedOrders x L (comovingExit w d L b) →
      ∀ m > (0:ℝ), ∃ q > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
        ∀ v z : x.H.E, Graph (x.F.energy.power q) v z →
          x.F.energy.graphBound m (comovingExit w d L b n v) (C*‖z‖))
    {d : History} (hd : closing c d) :
    CappedOrders x L (comovingExit w d L b) := by
  have hIdle (t : ℝ) : CappedOrders x L
      (fun n => comoving x (L n) (unitaryOp (x.wait (L n*t)))) := by
    have hz : Annular (amplitude c.hbar (0:Label)) :=
      (idleHistory_closing c t).1 (0,t) (by simp [idleHistory])
    have eq (n : ℕ) : exitRun w (closingPulse c t 0 hz) (L n) (b n) = x.wait (L n*t) :=
      LinearIsometryEquiv.ext (closingList_exit_idlePulse w hz (amplitude_zero_label c.hbar) _ _)
    have h := hPulse t 0 hz
    unfold comovingExit at h
    simpa only [eq] using h
  induction hn : d.length using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rcases d with _ | ⟨⟨z,T⟩, d⟩
    · have eq (n : ℕ) : exitRun w [] (L n) (b n) = x.wait (L n*0) := by
        ext v
        rw [closingList_exit_nil, mul_zero, physical_wait_zero]
      unfold comovingExit
      simpa only [eq] using hIdle 0
    rcases d with _ | ⟨⟨u,t⟩,tail⟩
    · have eq (n : ℕ) : exitRun w [(z,T)] (L n) (b n) = x.wait (L n*T) :=
        LinearIsometryEquiv.ext (closingList_exit_singleton w hd _ _)
      unfold comovingExit
      simpa only [eq] using hIdle T
    · have hz := hd.1 (z,T) (by simp)
      let e := closingRest c T z hz u t tail
      have he : closing c e := closingRest_closing hz hd
      have hlt : e.length < n := by
        rw [← hn]
        simp only [e, closingRest, List.length_cons]
        omega
      have hc := ih e.length hlt he rfl
      apply ((hPulse T z hz).comp_with_order hc hL (hFull he hc)).of_phase
        (fun n => closingListWeylAngle c T z hz u (L n) (b n))
      filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hLn v
      exact physicalColumn_peel w T z hz u t tail hLn (b n) v

/-- The shifted estimate is used once on the high incident projection
of each suffix. The orders on the moving ball compose with arbitrarily
small slack even for an arbitrarily long fixed list. -/
theorem closingList_orders_of_pulses (w : Field x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hPulse : ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
      CappedOrders x L (comovingExit w (closingPulse c t z hz) L b))
    (hShift : ∀ {d}, closing c d → ∀ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ShiftedWord x.F.energy (exitRun w d (L n) (b n)) (countScale L b n) m
        (C * (L n)^(m/4)))
    {d : History} (hd : closing c d) :
    CappedOrders x L (comovingExit w d L b) ∧ OutgoingOrders x (comovingExit w d L b) := by
  have hCap : CappedOrders x L (comovingExit w d L b) := by
    refine closingList_capped_of_pulses w hL hPulse ?_ hd
    intro e he cap m hm
    exact ⟨5*m/3, by positivity,
      outgoingOrders_of_cap_and_shift w e S hF hL hb cap (hShift he) m hm⟩
  exact ⟨hCap, outgoingOrders_of_cap_and_shift w d S hF hL hb hCap (hShift hd)⟩

/-- The only pulse inputs are comparisons on finite incident cuts and
graph estimates on growing cuts. The phase of the norm proof is used at
every order, and the unrestricted incident order stays exactly 5m/3. -/
theorem closingList_outgoing_of_pulses (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hPulse : ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {r : Amp},
      Canonical.ReturnWave e (closingPulse c t z hz) r →
      ∃ γ, ClosingListNormOnCaps w (closingPulse c t z hz) r L b γ ∧
        CappedOrders x L (rareReturnOutgoingActual w (closingPulse c t z hz) L b γ))
    (hShift : ∀ {d}, closing c d → ∀ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ShiftedWord x.F.energy (exitRun w d (L n) (b n)) (countScale L b n) m
        (C * (L n)^(m/4)))
    {d : History} (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave e d r) :
    ∃ γ, ∀ m : ℝ, 0 ≤ m →
      ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v := by
  obtain ⟨γ,hNorm⟩ := closingList_norm_of_pulses w e S hF L b hL hb
    (fun t z hz _ h => (hPulse t z hz h).imp fun _ h' => h'.1) hd hr
  have hCap (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
      CappedOrders x L (comovingExit w (closingPulse c t z hz) L b) := by
    obtain ⟨r₁, hr₁⟩ := returnWave_of_closing e _ (closingPulse_closing c t z hz)
    obtain ⟨θ, _, hθ⟩ := hPulse t z hz hr₁
    exact hθ.of_phase (fun n => -θ n) (Eventually.of_forall fun _ _ => rfl)
  have hActual := (closingList_orders_of_pulses w S hF hL hb hCap hShift hd).2
  refine ⟨γ, rareReturn_outgoing_of_actual_bounds w d r L b γ ?_
    (rareReturn_outgoing_ordinary_integer_of_returnWave d L b hL hb S hF hr)
    (fun _ v _ => hNorm v)⟩
  intro m hm
  obtain ⟨C,hC,h⟩ := hActual m hm
  exact ⟨C,hC,h.mono fun n hn v z hz => graphBound_cis (-γ n) (hn v z hz)⟩

end QG.Scalar.Dynamics.Radiation

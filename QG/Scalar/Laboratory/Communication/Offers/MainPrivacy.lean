import QG.Scalar.Laboratory.Communication.Offers.HeldPrivacy
import QG.Scalar.Laboratory.Communication.Offers.HoldingReadout

/-! The main residual also controls the installed holding-station
comparison. Its blank stock is the same comparison stock after the
literal gate evolution and working gauge. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Witness Recognition
open private trialFlag_sub_normSq from QG.Scalar.Laboratory.Communication.Offers.TrialChecked

private theorem mainPrivacy_eqOn_checked {H : Hilbert} {γ : Type} (D : Columns H γ)
    (S : Set γ) (P : Op H) (hP : ∀ b u, P (D.V b u) = if b ∈ S then D.V b u else 0)
    (F G : Op H) (h : ∀ b ∈ S, ∀ u, F (D.V b u) = G (D.V b u))
    (u : H.E) (hu : P u = u) : F u = G u := by
  have he : F.comp P = G.comp P := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨b,v⟩
    change F (P (D.V b v)) = G (P (D.V b v))
    rw [hP]
    split_ifs with hb
    · exact h b hb v
    · rw [map_zero, map_zero]
  have hAt := DFunLike.congr_fun he u
  change F (P u) = G (P u) at hAt
  simpa only [hu] using hAt

namespace Equipment

variable {c : Constants} {x : Realized c} {w : Field x} {S ε : ℝ} {n : ℕ}
  {s : Program} {y : Means (StageIndex n)} {J : Unitary x.H x.H}

variable (E : Equipment w S n) (install : Program → State x.H)

local notation "App" => E.apparatus install

/-- The same main comparison implies the exact quarter-station column
comparison, using the transformed blank stock and the original ready flag. -/
theorem mainHoldingColumns
    (C : Canonical.Timing.Circle E.D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hDiv : 4 ∣ n) {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hw : s.writer = true) (hr : reached s = false)
    (hAccept : s.accept = true) (σ : State x.H) (P : Op x.H)
    (hP : ∀ b u, P (E.D.V b u) = if MainReadVacant s b then E.D.V b u else 0)
    (hStock : ∀ m, P (σ.vec m) = σ.vec m) (δ : ℝ)
    (hδ : 2 * Real.sqrt (mainDatedResidual ((App).openAt s t) s
      (mainReadPressed E.D s G S a J) σ (a-t)) ≤ δ) :
    E.StationColumnComparison install s t a δ (n/4) (inFrame ((G (a/S)).trans J) σ) := by
  let o := (App).openAt s t
  let H := (App).station (n/4)
  let hH : live H := E.station_live install _
  let U := (G (a/S)).trans J
  let σ' := inFrame U σ
  let T := mainReadPressed E.D s G S a J
  let W (l : Lab.Letter) := QG.Scalar.Laboratory.labPressedWriter (App).modes.toColumns H hH l
  obtain ⟨Q, hQ⟩ := QG.Scalar.Laboratory.labOccupationCheck_exists (App).modes {b | ∀ t j, b (H t j) = 0}
  have hVac (m : ℕ) : Q (σ'.vec m) = σ'.vec m := by
    exact mainPrivacy_eqOn_checked E.D.toColumns {b | MainReadVacant s b} P hP
      (Q.comp (unitaryOp U)) (unitaryOp U) (fun b hb v => by
        change Q (J (G (a/S) (E.D.V b v))) = J (G (a/S) (E.D.V b v))
        exact mainRead_gauged_vacancy E.D hJ H hQ _
          (mainRead_held_columns C E.hS E.hn hDiv ht ha hG hInit hw hr b hb.1 v (0,0)).1)
      _ (hStock m)
  have hGauge (l : Lab.Letter) (v : x.H.E) :
      J (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns H hH l v) = W l (J v) := by
    have h := QG.Scalar.Laboratory.labWorkingGauge_writer hJ H W (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns H hH)
      (fun i b u => QG.Scalar.Laboratory.labPressedWriter_apply E.modes.toColumns H hH i b u)
      (fun i b u => QG.Scalar.Laboratory.labPressedWriter_apply E.D.toColumns H hH i b u) l
    have hAt := DFunLike.congr_fun h (J v)
    rw [carryAt] at hAt
    exact hAt
  have hWrite (i : Lab.Letter) (m : ℕ) : T i (σ.vec m) = W i (σ'.vec m) := by
    exact mainPrivacy_eqOn_checked E.D.toColumns {b | MainReadVacant s b} P hP
      (T i).toContinuousLinearMap ((W i).toContinuousLinearMap.comp (unitaryOp U))
      (fun b hb v => by
        change T i (E.D.V b v) = W i (J (G (a/S) (E.D.V b v)))
        rw [mainReadPressed_apply,
          (mainRead_held_columns C E.hS E.hn hDiv ht ha hG hInit hw hr b hb.1 v i).2]
        exact hGauge i _) _ (hStock m)
  obtain ⟨V, hV⟩ := QG.Scalar.Laboratory.labFlagWait_exists o.split (x.wait ((a-t) * c.length))
  refine ⟨Q, V, hQ, hVac, hV, ?_⟩
  convert hδ using 3
  unfold mainDatedResidual
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun m => ?_
  simp only [hAccept, ite_true]
  change ‖V (o.supply.enter i (o.supply.stock.vec m)) - o.split.pair (W i (σ'.vec m)) (ket none)‖ ^ 2 = _
  rw [o.branches, map_add, hV, hV, ← hWrite]
  have hz : o.split.pair 0 (ket (some i)) = 0 := (pairWith o.split (ket (some i))).map_zero
  rw [← add_zero (o.split.pair (T i (σ.vec m)) (ket none)), ← hz, trialFlag_sub_normSq, sub_zero]

/-- The precontact privacy conclusion for the original opening and full
installed terminal read ball, from the same dated residual as the flags. -/
theorem mainPrivacy_of_residual
    (C : Canonical.Timing.Circle E.D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hDiv : 4 ∣ n) {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hLong : s.trial = .long) (hw : s.writer = true)
    (hr : reached s = false) (hAccept : s.accept = true) (σ : State x.H) (P : Op x.H)
    (hP : ∀ b u, P (E.D.V b u) = if MainReadVacant s b then E.D.V b u else 0)
    (hStock : ∀ m, P (σ.vec m) = σ.vec m) (δ : ℝ)
    (hδ : 2 * Real.sqrt (mainDatedResidual ((App).openAt s t) s
      (mainReadPressed E.D s G S a J) σ (a-t)) ≤ δ) :
    RestrictedPrivacy (((App).openAt s t).localOutput (a-t))
      (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed :=
  E.holdingPrivacy_of_dated_columns install s hLong t a δ _
    (E.mainHoldingColumns install C hDiv ht ha hG hInit hJ hw hr hAccept σ P hP hStock δ hδ)

end Equipment
end QG.Scalar.Measurements.Laboratory

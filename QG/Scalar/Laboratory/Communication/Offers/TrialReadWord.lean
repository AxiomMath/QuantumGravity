import QG.Scalar.Laboratory.Communication.Offers.TrialReadGate

/-! Coherent matrix entries for an addressed word and for a vacant read port. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private labTerminal_pressed_entry from QG.Scalar.Laboratory.Controls.LabTerminalCoherent
open private inclusion_entry coherentWordIso_ket from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}
  {read : Channel x.H (Register Report)}

theorem trial_oneWord_entry (i j : Lab.Letter) (B : Op (Register Report)) :
    ⟪ket i, oneWord B (ket j)⟫_ℂ = ⟪ket (recorded .first i), B (ket (recorded .first j))⟫_ℂ := by
  rw [← QG.Scalar.Laboratory.labOneWordChannel_pull, QG.Scalar.Laboratory.labOneWordChannel, inclusion_entry,
    coherentWordIso_ket, coherentWordIso_ket]

theorem trial_blankWord_entry (i j : Lab.Letter) (B : Op (Register Report)) :
    ⟪ket i, blankWord B (ket j)⟫_ℂ =
      ev (ket (recorded .first (0,0))) B * ⟪ket i, ket j⟫_ℂ := by
  simp only [blankWord, smul_apply, one_apply_eq_self,
    inner_smul_right]

theorem trialRead_word_gauged (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (I : Rails (StageIndex n)) (hI : live I) (W : Writers (StageIndex n))
    (hQ : Terminal A I W true read)
    {b d : StageIndex n → ℕ} (hb : ∀ t j, b (I t j) = 0) (hd : ∀ t j, d (I t j) = 0)
    (i j : Lab.Letter) (u v : D.rem.E) (B : Op (Register Report)) :
    ⟪J (D.V (pressed I i b) u), read.pull B (J (D.V (pressed I j d) v))⟫_ℂ =
      ⟪ket i, oneWord B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  rw [hR, hR, trial_oneWord_entry, ← J.inner_map_map (D.V b u) (D.V d v), hR, hR]
  exact labTerminal_pressed_entry hI hQ b d hb hd i j (R u) (R v) B

/-- If both output occupations are vacant on the measured port, the
quantum reader contributes one constant report and retains every spectator. -/
theorem trialRead_blank_gauged (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (I : Rails (StageIndex n)) (W : Writers (StageIndex n)) (hQ : Terminal A I W true read)
    {b d : StageIndex n → ℕ} (hb : ∀ t j, b (I t j) = 0) (hd : ∀ t j, d (I t j) = 0)
    (hReportB : quantumRead I b = recorded .first (0,0))
    (hReportD : quantumRead I d = recorded .first (0,0))
    (u v : D.rem.E) (B : Op (Register Report)) :
    ⟪J (D.V b u), read.pull B (J (D.V d v))⟫_ℂ =
      ev (ket (recorded .first (0,0))) B * ⟪J (D.V b u), J (D.V d v)⟫_ℂ := by
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  simp only [hR]
  have h := hQ b d (R u) (R v) B
  simp only [ite_true, hReportB, hReportD] at h
  have hSome : recorded .first (0,0) ≠ none := by simp [recorded]
  simp only [ite_eq_left (show True ∧ recorded .first (0,0) ≠ none ∧ recorded .first (0,0) ≠ none
    from ⟨trivial, hSome, hSome⟩)] at h
  have hKeep : (∀ i, i ∉ range (Function.uncurry I) → b i = d i) ↔ b = d := by
    constructor
    · intro he
      funext i
      by_cases hi : i ∈ range (Function.uncurry I)
      · obtain ⟨⟨p,q⟩, rfl⟩ := hi
        exact (hb p q).trans (hd p q).symm
      · exact he i hi
    · rintro rfl i _
      rfl
  rw [h, if_congr hKeep rfl rfl]
  split_ifs with he
  · subst d
    rw [LinearIsometry.inner_map_map]
    rfl
  · rw [A.orthogonal _ _ he, mul_zero]

/-- Offer the word on station zero or one and read the coherent word
at station one throughout the standby entry window. -/
theorem trialRead_standby (hz : z.port = .standby) (hLocal : z.local)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool) {t a : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (ha : |a - z.whenRead S n .entry| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : Terminal A (StageLayout.station 1) ((StageLayout.wiring n).memories z.site) true read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainRailVacant b) (hd : MainRailVacant d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := trialReadPressed D (StageLayout.station (if direct then 1 else 0))
      (StageLayout.station_live _) G S t a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, oneWord B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  dsimp only
  rw [trialReadPressed_apply, trialReadPressed_apply,
    (gatePart_trial_standby_basis C hz hLocal hS hn direct ht ha hG hInit hb u i).2.2.1,
    (gatePart_trial_standby_basis C hz hLocal hS hn direct ht ha hG hInit hd v j).2.2.1]
  exact trialRead_word_gauged hJ _ (StageLayout.station_live 1) _ hQ
    (hb.station 1) (hd.station 1) i j u v B

end QG.Scalar.Measurements.Laboratory

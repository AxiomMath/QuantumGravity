import QG.Scalar.Laboratory.Communication.Offers.TrialReadMemory
import QG.Scalar.Laboratory.Communication.Offers.TrialReadRecord
import QG.Scalar.Laboratory.Communication.Offers.TrialPaired

/-! The native paired read with both independent gates, on the exact
quantum or record channel specified by the calibration. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing QG.Scalar.Records Recognition
open private wordCoefficient classicalTerminalOccupation from QG.Scalar.Laboratory.Controls.LabTerminalClassical
open private labSupplyColumn labSupplyColumn_apply from QG.Scalar.Laboratory.Controls.LabOpeningSupply
open private basisWordIso isoFromKet_ket from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}
  {read : Channel x.H (Register Report)}

theorem trialPairedSource_live (n : ℕ) (z : Check) (direct : Bool) :
    live (trialPairedSource n z direct) := by
  cases direct
  · exact StageLayout.rail_live _
  · exact (StageLayout.joins z.site).2.1 .entry

private theorem trialRead_column_inner {H : Hilbert}
    (T : Lab.Letter → Iso H H) (hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => H.E) T)
    (u v : H.E) (f g : (Register Lab.Letter).E) :
    ⟪labSupplyColumn T u f, labSupplyColumn T v g⟫_ℂ = ⟪f,g⟫_ℂ * ⟪u,v⟫_ℂ := by
  let M := labSupplyColumn T u
  let N := labSupplyColumn T v
  have hMN : M.adjoint.comp N = ⟪u,v⟫_ℂ • (1 : Op (Register Lab.Letter)) := by
    apply op_ext_ket
    intro i j
    rw [comp_apply, adjoint_inner_right, smul_apply, one_apply_eq_self, inner_smul_right]
    change ⟪labSupplyColumn T u (ket i), labSupplyColumn T v (ket j)⟫_ℂ = _
    rw [labSupplyColumn_apply, labSupplyColumn_apply, trialOrthogonalWriter_inner T hT, mul_comm]
  have h := congrArg (fun B : Op (Register Lab.Letter) => ⟪f, B g⟫_ℂ) hMN
  simp only [comp_apply, adjoint_inner_right, smul_apply, one_apply_eq_self, inner_smul_right] at h
  exact h.trans (mul_comm _ _)

private theorem trialRead_wordBasis_ext (s : Program) {Q R : Op (Register Lab.Letter)}
    (h : ∀ i j, ⟪basisWord s i, Q (basisWord s j)⟫_ℂ =
      ⟪basisWord s i, R (basisWord s j)⟫_ℂ) : Q = R := by
  let V := basisWordIso s
  have hV : Function.Surjective V := LinearMap.injective_iff_surjective.mp V.injective
  have hKet (i : Lab.Letter) : V (ket i) = basisWord s i := isoFromKet_ket _ _ _
  have he : sandwich V.toContinuousLinearMap Q = sandwich V.toContinuousLinearMap R := by
    apply op_ext_ket
    intro i j
    rw [sandwichEntry, sandwichEntry]
    change ⟪V (ket i), Q (V (ket j))⟫_ℂ = ⟪V (ket i), R (V (ket j))⟫_ℂ
    rw [hKet, hKet]
    exact h i j
  apply ContinuousLinearMap.ext
  intro g
  obtain ⟨g, rfl⟩ := hV g
  apply ext_inner_left ℂ
  intro f
  obtain ⟨f, rfl⟩ := hV f
  have hh := congrArg (fun B : Op (Register Lab.Letter) => ⟪f, B g⟫_ℂ) he
  rw [sandwichEntry, sandwichEntry] at hh
  exact hh

private theorem trialRead_idealWord_basis (s : Program) (k : Use)
    (hw : s.writer = true) (hc : s.coherent = false) (hk : k ≠ .entry)
    (j : Lab.Letter) (B : Op (Register Report)) :
    idealWord s k B (basisWord s j) = ev (ket (recorded k j)) B • basisWord s j := by
  have hWriter : s.writer := hw
  have hCoherent : ¬ s.coherent := by simp [hc]
  rw [idealWord, ite_eq_right (fun h => h.1 hWriter),
    ite_eq_right (not_or.mpr ⟨hCoherent, hk⟩), sum_apply]
  simp only [smul_apply, outer, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single j]
  · rw [orthonormal_iff_ite.mp (QG.Scalar.Laboratory.labBasisWord_orthonormal s), ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [(QG.Scalar.Laboratory.labBasisWord_orthonormal s).inner_eq_zero hi, zero_smul, smul_zero]
  · simp

private theorem trialRead_enabled_entries {H : Hilbert} (s : Program) (k : Use)
    (T : Lab.Letter → Iso H H) (hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => H.E) T)
    (read : Channel H (Register Report)) (B : Op (Register Report)) (u v : H.E)
    (hw : s.writer = true) (hc : s.coherent = false) (hk : k ≠ .entry)
    (hQ : ∀ j, read.pull B (labSupplyColumn T v (basisWord s j)) =
      ev (ket (recorded k j)) B • labSupplyColumn T v (basisWord s j))
    (i j : Lab.Letter) :
    ⟪T i u, read.pull B (T j v)⟫_ℂ = ⟪ket i, idealWord s k B (ket j)⟫_ℂ * ⟪u,v⟫_ℂ := by
  let M := labSupplyColumn T u
  let N := labSupplyColumn T v
  have hOp : M.adjoint.comp ((read.pull B).comp N) = ⟪u,v⟫_ℂ • idealWord s k B := by
    apply trialRead_wordBasis_ext s
    intro l m
    simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right]
    change ⟪labSupplyColumn T u (basisWord s l), read.pull B (labSupplyColumn T v (basisWord s m))⟫_ℂ = _
    rw [hQ, inner_smul_right, trialRead_column_inner T hT, trialRead_idealWord_basis s k hw hc hk,
      inner_smul_right]
    ac_rfl
  have he := congrArg (fun B : Op (Register Lab.Letter) => ⟪ket i, B (ket j)⟫_ℂ) hOp
  simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right, M, N] at he
  rw [labSupplyColumn_apply T u i, labSupplyColumn_apply T v j] at he
  exact he.trans (mul_comm _ _)

/-- At every paired date the physical channel has the canonical matrix
entries. The entry is always quantum. The later quantum and record
channels use the two original, independent write switches. -/
theorem trialRead_paired (hz : z.port = .paired)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t a : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : if z.site.coherent ∨ k = .entry then
      Terminal A ((StageLayout.wiring n).port z.site k) ((StageLayout.wiring n).memories z.site) true read
      else records A ((StageLayout.wiring n).memories z.site) read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainRailVacant b) (hd : MainRailVacant d)
    (hRecords : TrialRecordsVacant z d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := trialReadPressed D (trialPairedSource n z direct) (trialPairedSource_live n z direct) G S t a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, wanted z.site z.second k B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let I := trialPairedSource n z direct
  let hI : live I := trialPairedSource_live n z direct
  let T := trialReadPressed D I hI G S t a J
  let M := (StageLayout.wiring n).port z.site
  let W := (StageLayout.wiring n).memories z.site
  have hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => x.H.E) T :=
    trialReadPressed_orthogonal D I hI G S t a J
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  by_cases he : k = .entry
  · subst k
    have hQ' : Terminal A (M .entry) W true read := by simpa only [or_true, ite_true] using hQ
    have hColumn (l : Lab.Letter) (b : StageIndex n → ℕ) (hb : MainRailVacant b) (u : D.rem.E) :
        T l (D.V b u) = J (D.V (pressed (M .entry) l b) u) := by
      rw [trialReadPressed_apply]
      exact congrArg J
        (gatePart_trial_paired_entry_basis C hz hS hn direct ht ha hG hInit hb u l).2.2.1
    rw [hColumn i b hb u, hColumn j d hd v]
    simp only [wanted, ite_true]
    exact trialRead_word_gauged hJ _ ((StageLayout.joins z.site).2.1 _) W hQ'
      (hb.port z.site .entry) (hd.port z.site .entry) i j u v B
  by_cases hc : z.site.coherent = true
  · have hQ' : Terminal A (M k) W true read := by simpa only [hc, true_or, ite_true] using hQ
    let p := trialPairedLayer z k
    have hWant : wanted z.site z.second k = if p = k then Canonical.Timing.oneWord else blankWord := by
      cases k <;> cases hw : z.site.writer <;> cases hs : z.second <;>
        simp [wanted, p, trialPairedLayer, hc, hw, hs]
    have hColumn (l : Lab.Letter) (b : StageIndex n → ℕ) (hb : MainRailVacant b) (u : D.rem.E) :
        T l (D.V b u) = J (D.V (pressed (M p) l b) u) := by
      rw [trialReadPressed_apply,
        (gatePart_trial_paired_coherent hz hc C hS hn direct ht ha hG hInit hb u l).2.1]
    rw [hWant]
    exact trialRead_portWord z.site p k hJ hQ' T hT i j b d hb hd u v B
      (hColumn i b hb u) (hColumn j d hd v)
  have hc' : z.site.coherent = false := Bool.eq_false_of_not_eq_true hc
  have hQ' : records A W read := by simp only [hc', Bool.false_eq_true, false_or, ite_eq_right he] at hQ; exact hQ
  let second := k == .second
  let k' := if second && z.second then Use.second else .first
  have hK : k = (if second then .second else .first) := by cases k <;> simp_all [second]
  have hk' : k' ≠ .entry := by unfold k'; split_ifs <;> decide
  have hWant : wanted z.site z.second k B = idealWord z.site k' B := by
    cases k with
    | entry => exact (he rfl).elim
    | first => simp [wanted, hc', second, k']
    | second => cases hs : z.second <;> simp [wanted, hc', second, k', hs]
  rw [hWant]
  by_cases hw : z.site.writer = true
  · refine trialRead_enabled_entries z.site k' T hT read B (D.V b u) (D.V d v) hw hc' hk' ?_ i j
    intro l
    have hDate : |a - z.whenRead S n (if second then .second else .first)| ≤ window S n := by
      rwa [← hK]
    obtain ⟨hEvolve, hReport⟩ := gatePart_trial_paired_classical_enabled hz hc' hw C hS hn direct ht
      second hDate hG hInit hd hRecords v l
    let output (r : Lab.Letter) := classicalTerminalOccupation W (second && z.second) l (pressed (M .entry) r d)
    have hColumn : labSupplyColumn T (D.V d v) (basisWord z.site l) =
        ∑ r, wordCoefficient z.site l r • J (D.V (output r) v) := by
      calc
        _ = J (trialColumnAt G S t a (∑ r, wordCoefficient z.site l r • D.V (pressed I r d) v)) := by
          change labSupplyColumn T (D.V d v) (∑ r, wordCoefficient z.site l r • ket r) = _
          simp only [trialColumnAt, map_sum, map_smul]
          apply Finset.sum_congr rfl
          intro r _
          rw [labSupplyColumn_apply T (D.V d v) r]
          exact congrArg (fun w : x.H.E => wordCoefficient z.site l r • w)
            (trialReadPressed_apply D I hI G S t a J r d v)
        _ = _ := by rw [hEvolve, map_sum]; simp only [map_smul, output, M, W]
    rw [hColumn, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smul, trialRecords_gauged_apply W hQ' hJ,
      show readPair W (output r) = recorded k' l from hReport r, smul_comm]
  · have hw' : z.site.writer = false := Bool.eq_false_of_not_eq_true hw
    obtain ⟨_, hColumn, hReport⟩ := gatePart_trial_paired_classical_disabled hz hc' hw' C hS hn direct ht
      ha hG hInit hd hRecords v j
    have h : read.pull B (T j (D.V d v)) =
        ev (ket (some (none,none))) B • T j (D.V d v) := by
      rw [show T j (D.V d v) = J (D.V (pressed (M .entry) j d) v) by
        rw [trialReadPressed_apply, hColumn], trialRecords_gauged_apply W hQ' hJ, hReport]
    rw [h, inner_smul_right, trialOrthogonalWriter_inner T hT, idealWord,
      ite_eq_left ⟨hw, hk'⟩, smul_apply, one_apply_eq_self, inner_smul_right, mul_assoc]

end QG.Scalar.Measurements.Laboratory

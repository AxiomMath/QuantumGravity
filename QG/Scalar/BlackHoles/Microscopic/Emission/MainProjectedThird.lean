import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockOmitted
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreLimit
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! Third absolute moments under the actual stationary main-list transition
for Volume V, `sp:V:walk-drift` and `sp:V:statmom`. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.MainProjectedThird

open QG.Scalar.Evaporation
open TerminalWalkScore AutonomousMomentTransport AutonomousMomentBudget
open MainMassReference MainMassDrift MainMassTruncation MainWordGaussian MainWordTemperature MainWordRelative
open MainWordBlock
open private words mem_words sum_words_one sourceLevel projectedInnovation_scale expectation_const
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private transition_nonneg transition_ofReal_total from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private surprisal_nonneg transitionMean_partition transitionMean_abs_le
  projectedInnovation_third_le integrated_mono
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private def retained (g : Gates F d) (m : ℕ) (x C : ℝ) : Finset IdleLaw.Word :=
  (words g m).filter (Clipped d x 2 C m)

private theorem complementMean_le (g : Gates F d) {m : ℕ}
    (hstat : m ∈ stationaryUsed d) (hm : main d m)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {a x B : ℝ} (ha : 0 < a)
    (hlo : a ≤ d.low) (hx : IdleLaw.mass s m / s.2.1 ∈ Icc x 2) :
    transitionMean g m (fun w => if w ∉ retained g m x (B / a) then (1 : ℝ) else 0) ≤
      (upperDebitProbability g m s.2.1 (B * length₂ s)).toReal := by
  have hcompare :
      ENNReal.ofReal (transitionMean g m
        (fun w => if w ∉ retained g m x (B / a) then (1 : ℝ) else 0)) ≤
        upperDebitProbability g m s.2.1 (B * length₂ s) := by
    unfold transitionMean upperDebitProbability
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => by
      simp only [smul_eq_mul]; split_ifs <;> simp [transition_nonneg g m w])]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (ENNReal.sum_le_tsum _)
    by_cases hkeep : w ∈ retained g m x (B / a)
    · simp [hkeep]
    · have hp := (mem_words g hstat w).mp hw
      have hpart : part w (mainBins d) := by
        rw [mainBins_eq_allocated g.slots hM hL hm]
        exact (stationaryTransition_ordinary (Or.inl hm) hp).2
      have hcount : (B / a) * length₂ s < (wordCount d w : ℝ) :=
        lt_of_not_ge (fun hc => hkeep (Finset.mem_filter.mpr
          ⟨hw, hm, hx, hpart, hc, (stationaryTransition_charge hp).1⟩))
      have he : a * ((B / a) * length₂ s) = B * length₂ s := by field_simp
      have hdebit : B * length₂ s < scaledDebit s s.2.1 w := by
        rw [← he]
        exact (mul_lt_mul_of_pos_left hcount ha).trans_le (count_le_scaledDebit hM hL hlo hpart)
      simp [hkeep, upperDebitIndicator, hdebit]
  have hfinite : upperDebitProbability g m s.2.1 (B * length₂ s) ≠ ⊤ := by
    have hle : upperDebitProbability g m s.2.1 (B * length₂ s) ≤ 1 := by
      unfold upperDebitProbability
      refine (ENNReal.tsum_le_tsum (g := fun w => ENNReal.ofReal (transition g m w)) fun w => ?_).trans ?_
      · unfold upperDebitIndicator
        split_ifs <;> simp
      · rw [transition_ofReal_total g m]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hnonneg : 0 ≤ transitionMean g m
      (fun w => if w ∉ retained g m x (B / a) then (1 : ℝ) else 0) := by
    unfold transitionMean
    refine Finset.sum_nonneg fun w _ => ?_
    simp only [smul_eq_mul]
    split_ifs <;> simp [transition_nonneg g m w]
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono hfinite hcompare

private theorem centeredThird_le_rawThird (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    (row : Fin 2 → ℝ) :
    transitionMean g m (fun a => |projectedInnovation g row m a| ^ 3) ≤
      8 * transitionMean g m (fun a => |rawProjection s row (transition g m) a| ^ 3) := by
  have hj := (convexOn_pow (𝕜 := ℝ) 3).map_sum_le
    (t := words g m) (w := transition g m)
    (p := fun a => |rawProjection s row (transition g m) a|)
    (fun a _ => transition_nonneg g m a) (sum_words_one g hm) (fun a _ => show _ ∈ Ici (0 : ℝ) from mem_Ici.mpr (abs_nonneg _))
  have hmean := transitionMean_abs_le g m (rawProjection s row (transition g m))
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hmean 3
  exact (projectedInnovation_third_le g hm row).trans (by
    change (transitionMean g m (fun a => |rawProjection s row (transition g m) a|)) ^ 3 ≤ transitionMean g m (fun a => |rawProjection s row (transition g m) a| ^ 3) at hj
    change |projectionMean g m row| ^ 3 ≤ _ at hpow
    linarith only [hpow.trans hj])

private theorem support_le_exp (g : Gates F d) {m : ℕ} (hstat : m ∈ stationaryUsed d)
    (hm : main d m) {H K : ℝ} (hH : d.high ≤ H) (hK : (d.list.card : ℝ) ≤ K)
    (hJ : 0 ≤ binCountCap H K) (hM : 4 ≤ s.2.1) (hL : 1 ≤ length₂ s)
    (hLM : length₂ s ≤ s.2.1) (hJM : 16 * binCountCap H K ≤ s.2.1) :
    (wordSupportCard g m : ℝ) ≤ Real.exp (s.2.1 ^ 4 / 4) := by
  let M := s.2.1
  let L := length₂ s
  let J := binCountCap H K
  have hMp : 0 < M := by linarith
  have hLp : 0 < L := by linarith
  have hπ := show 1 < Real.pi by linarith only [Real.pi_gt_three]
  have hmass : (m : ℝ) * (2 * Real.pi / (M * L)) ≤ 2 * M := hm.2
  have hmBound : (m : ℝ) ≤ M ^ 2 * L := by
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hMp hLp)] at hmass
    have hmπ := mul_le_mul_of_nonneg_left hπ.le (show 0 ≤ (m : ℝ) from Nat.cast_nonneg _)
    nlinarith only [hmass, hmπ]
  have hbase : (m : ℝ) + 1 ≤ M ^ 4 := calc
    _ ≤ M ^ 2 * L + 1 := by gcongr
    _ ≤ M ^ 3 + 1 := by rw [pow_succ M 2]; gcongr
    _ ≤ 2 * M ^ 3 := by
      linarith only [one_le_pow₀ (show 1 ≤ M by linarith) (n := 3)]
    _ ≤ M ^ 4 := by
      rw [pow_succ M 3, mul_comm (M ^ 3) M]
      gcongr
      linarith
  have hcard := mainBins_card_le d hMp hL hH hK
  have hsup := Nat.cast_le (α := ℝ) |>.mpr
    (wordSupportCard_le_occupationBox g hstat (Or.inl hm))
  rw [mainBins_eq_allocated g.slots hMp hLp hm] at hcard
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hsup
  refine hsup.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [Real.log_pow]
  have hlog : Real.log ((m : ℝ) + 1) ≤ 4 * M := calc
    _ ≤ Real.log (M ^ 4) := Real.log_le_log (by positivity) hbase
    _ = 4 * Real.log M := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * M := by linarith only [Real.log_le_sub_one_of_pos hMp]
  change ((g.slots.I m).card : ℝ) * Real.log ((m : ℝ) + 1) ≤ M ^ 4 / 4
  calc
    _ ≤ (J * L) * (4 * M) :=
      mul_le_mul hcard hlog (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (mul_nonneg hJ hLp.le)
    _ ≤ (J * M) * (4 * M) := by gcongr
    _ = (16 * J) * (M ^ 2 / 4) := by ring
    _ ≤ M * (M ^ 2 / 4) := mul_le_mul_of_nonneg_right hJM (by positivity)
    _ ≤ M ^ 4 / 4 := by
      have hpow := le_self_pow₀ (show 1 ≤ M by linarith) (show 2 ≠ 0 by decide)
      nlinarith only [mul_le_mul_of_nonneg_right hpow (sq_nonneg M)]

private theorem budget_le_constant (g : Gates F d) {m : ℕ} (hm : main d m)
    (row : Fin 2 → ℝ) {D : ℝ} (hD : 0 ≤ D) (hrow : ∀ i, |row i| ≤ D)
    (hM : 4 ≤ s.2.1) (hlog : 4 ≤ Real.log s.2.1) (hLM : length₂ s ≤ s.2.1)
    (hs : 0 ≤ spacing s)
    (hcard : (wordSupportCard g m : ℝ) ≤ Real.exp (s.2.1 ^ 4 / 4)) :
    projectionTailBudget g m row 3 (s.2.1 ^ 4) (11 * Real.exp (-4 * length₂ s)) ≤
      6129 * D ^ 3 := by
  let M := s.2.1
  let L := length₂ s
  have hMp : 0 < M := by linarith
  have hL : 0 ≤ L := sq_nonneg _
  have hM₁ : 1 ≤ M := by linarith
  have hdebit₀ : 0 ≤ debitBound s m row := mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hs)
  have hdebit : debitBound s m row ≤ D * (2 * M) := by
    unfold debitBound
    exact mul_le_mul (hrow 0) hm.2 (mul_nonneg (Nat.cast_nonneg _) hs) hD
  have hML : M ^ 4 ≤ Real.exp L := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    have h := mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log M by linarith)
    simpa [L, length₂, pow_two] using h
  have hMe : M ≤ Real.exp L := (le_self_pow₀ hM₁ (by decide)).trans hML
  have hOne : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have hlow : debitBound s m row + |row 1| * M ^ 4 ≤ 3 * D * Real.exp L := by
    calc
      _ ≤ D * (2 * M) + D * M ^ 4 :=
        add_le_add hdebit (mul_le_mul_of_nonneg_right (hrow 1) (by positivity))
      _ ≤ D * (2 * Real.exp L) + D * Real.exp L := by gcongr
      _ = _ := by ring
  have hhigh : debitBound s m row + |row 1| ≤ 3 * D * Real.exp L := by
    calc
      _ ≤ D * (2 * M) + D * 1 := by simpa using add_le_add hdebit (hrow 1)
      _ ≤ D * (2 * Real.exp L) + D * Real.exp L := by gcongr
      _ = _ := by ring
  have hExp : Real.exp (3 * L - M ^ 4 / 4) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hMpow : 12 * M ≤ M ^ 4 := calc
      _ ≤ M * (4 ^ 3 : ℝ) := by linarith
      _ ≤ M * M ^ 3 := by gcongr
      _ = _ := by ring
    linarith only [hLM, hMpow]
  have hlowExp : Real.exp (3 * L + -4 * L) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hlow₀ := pow_le_pow_left₀ (add_nonneg hdebit₀
    (mul_nonneg (abs_nonneg (row 1)) (by positivity : 0 ≤ M ^ 4))) hlow 3
  have hhigh₀ := pow_le_pow_left₀ (add_nonneg hdebit₀ (abs_nonneg (row 1))) hhigh 3
  have htail : (wordSupportCard g m : ℝ) * (216 * Real.exp (-M ^ 4 / 2)) ≤
      216 * Real.exp (-M ^ 4 / 4) := calc
    _ ≤ Real.exp (M ^ 4 / 4) * (216 * Real.exp (-M ^ 4 / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
  unfold projectionTailBudget
  change (debitBound s m row + |row 1| * M ^ 4) ^ 3 * (11 * Real.exp (-4 * L)) +
    (debitBound s m row + |row 1|) ^ 3 *
      ((wordSupportCard g m : ℝ) * ((2 * (3 : ℝ)) ^ 3 * Real.exp (-M ^ 4 / 2))) ≤ _
  norm_num only [show (2 * (3 : ℝ)) ^ 3 = 216 by norm_num]
  calc
    _ ≤ (3 * D * Real.exp L) ^ 3 * (11 * Real.exp (-4 * L)) +
        (3 * D * Real.exp L) ^ 3 * (216 * Real.exp (-M ^ 4 / 4)) :=
      add_le_add (mul_le_mul_of_nonneg_right hlow₀ (by positivity))
        (mul_le_mul hhigh₀ htail (by positivity) (by positivity))
    _ = 297 * D ^ 3 * Real.exp (3 * L + -4 * L) +
        5832 * D ^ 3 * Real.exp (3 * L - M ^ 4 / 4) := by
      rw [show Real.exp (3 * L + -4 * L) = (Real.exp L) ^ 3 * Real.exp (-4 * L) by
        rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num]
      rw [show Real.exp (3 * L - M ^ 4 / 4) = (Real.exp L) ^ 3 * Real.exp (-M ^ 4 / 4) by
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; norm_num; ring]
      ring
    _ ≤ _ := by
      calc
        _ ≤ 297 * D ^ 3 * 1 + 5832 * D ^ 3 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hlowExp (by positivity))
            (mul_le_mul_of_nonneg_left hExp (by positivity))
        _ = _ := by ring

private theorem retainedThird_le (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    (row : Fin 2 → ℝ) (x C : ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hcap : ∀ a ∈ retained g m x C, |rawProjection s row (transition g m) a| ≤ U) :
    (∑ a ∈ retained g m x C, transition g m a * |rawProjection s row (transition g m) a| ^ 3) ≤ U ^ 3 := by
  have hsub : retained g m x C ⊆ words g m := Finset.filter_subset _ _
  have hprob : ∑ a ∈ retained g m x C, transition g m a ≤ 1 := by
    rw [← sum_words_one g hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => transition_nonneg g m a)
  calc
    _ ≤ ∑ a ∈ retained g m x C, transition g m a * U ^ 3 :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hcap a ha) 3) (transition_nonneg g m a)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (pow_nonneg hU 3) hprob

/-- Under fixed compact main design bounds and a bounded row, the exact
conditional third absolute moment is at most a uniform multiple of the
cube of the physical contact length, simultaneously at every main level.
The count-clip complement is charged using its original transition mass. -/
theorem mainProjectedThird_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K D : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M₀ T : ℝ, 0 ≤ T ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → x ≤ d.x₀ →
      d.list ⊆ modes → (d.list.card : ℝ) ≤ K → ∀ (g : Gates F d) {m : ℕ}, main d m →
      ∀ row : Fin 2 → ℝ, (∀ i, |row i| ≤ D) →
        transitionMean g m (fun w => |projectedInnovation g row m w| ^ 3) ≤ T * length₂ s ^ 3 := by
  let βlo := ρ * x
  let βhi := 4 * rmax
  have hβlo : 0 < βlo := mul_pos hρ hx
  have hβband : 2 * βlo ≤ βhi := by
    have h := mul_le_mul hr hx2 hx.le (hρ.le.trans hr)
    dsimp only [βlo, βhi]
    linarith only [h]
  have hH₀ := ha.le.trans haH
  obtain ⟨B, hB, Mclip, hclip⟩ := main_clippedDebit_uniform ρ a x H K hρ ha hx hH₀ hK
  let C := B / a
  have hC : 0 ≤ C := div_nonneg hB.le ha.le
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes
    (q := 2 * H) (mul_pos hx ha)
  obtain ⟨Mrel, hrel⟩ := transition_relative_uniform_largeMass βlo βhi a H K C τ ρ rmax x
    hβlo (by linarith only [hβlo, hβband]) ha haH hK hC hτ hρ hx
  let A := max 0 (relativeConstant βlo βhi a H K C τ rmax)
  let S := max 0 (floorExponent βlo βhi a H K C τ)
  let J := binCountCap H K
  have hA : 0 ≤ A := le_max_left _ _
  have hS : 0 ≤ S := le_max_left _ _
  have hJ : 0 ≤ J := by unfold J binCountCap; positivity
  have hsize := (Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop (max 1 (2 * A)))).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨Msize, hsize⟩ := eventually_atTop.1
    (hsize.and (eventually_ge_atTop (max 4 (16 * J))))
  let U := D * (H * C + (S + 1))
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨max (max Mclip Mrel) Msize, 8 * (U ^ 3 + 6129 * D ^ 3), by positivity, ?_⟩
  intro s hMs d hrate₀ hrate₁ hlo hhi hdx hmodes hcard g m hm row hrow
  let M := s.2.1
  let L := length₂ s
  have ⟨⟨hsizeM, hlog⟩, hMsize⟩ := hsize M ((le_max_right _ _).trans hMs)
  have hM₄ : 4 ≤ M := (le_max_left _ _).trans hMsize
  have hMp : 0 < M := by linarith
  have hM₁ : 1 ≤ M := by linarith
  have hlog₁ : 1 ≤ Real.log M := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hlog₁
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hMp hLp)
  have hgrow : max 1 (2 * A) * L ^ 2 ≤ M := by
    rw [Real.exp_log hMp, le_div_iff₀ (by positivity : 0 < Real.log M ^ 4)] at hsizeM
    simpa only [L, length₂, ← pow_mul] using hsizeM
  have hLM : L ≤ M := calc
    _ ≤ L ^ 2 := le_self_pow₀ hL (by decide)
    _ ≤ max 1 (2 * A) * L ^ 2 := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    _ ≤ M := hgrow
  let ε := A * (L ^ 2 / M ^ 2)
  have hε : ε ≤ 1 / 2 := by
    have he := (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * A)) (sq_nonneg L)).trans hgrow
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hMp)]
    have hM₂ : M ≤ M ^ 2 := le_self_pow₀ hM₁ (by decide)
    linarith only [he.trans hM₂]
  have hstat : m ∈ stationaryUsed d := Or.inr (Or.inl hm)
  have hmass : IdleLaw.mass s m / M ∈ Icc x 2 :=
    ⟨(le_div_iff₀ hMp).mpr ((mul_le_mul_of_nonneg_right hdx hMp.le).trans hm.1),
      (div_le_iff₀ hMp).mpr hm.2⟩
  have hβ : nominalTemperature d m ∈ Icc (2 * βlo) βhi := by
    unfold nominalTemperature nativeCenter
    change 2 * βlo ≤ (2 * d.rate * IdleLaw.mass s m) / M ∧
      (2 * d.rate * IdleLaw.mass s m) / M ≤ βhi
    rw [mul_div_assoc]
    constructor
    · have h := mul_le_mul hrate₀ hmass.1 hx.le (hρ.le.trans hrate₀)
      dsimp only [βlo]
      linarith only [h]
    · have h := mul_le_mul hrate₁ hmass.2 (hx.le.trans hmass.1) (hρ.le.trans hr)
      dsimp only [βhi]
      linarith only [h]
  have htr (i : Bin) (hi : i ∈ mainBins d) : τ ≤ binTransmission s F m i := by
    obtain ⟨hiMode, hk⟩ := (mem_mainBins_iff d hMp hLp i).mp hi
    have hkl := hlo.trans hk.1
    have hz : IdleLaw.mass s m / M * scaledFrequency s i.2 ∈ Icc (x * a) (2 * H) :=
      ⟨mul_le_mul hmass.1 hkl ha.le (hx.le.trans hmass.1),
        mul_le_mul hmass.2 (hk.2.trans hhi) (ha.le.trans hkl) (by norm_num)⟩
    unfold binTransmission
    rw [show IdleLaw.mass s m * IdleLaw.mass s i.2 =
      IdleLaw.mass s m / M * scaledFrequency s i.2 by
        unfold scaledFrequency
        rw [← mul_assoc, div_mul_cancel₀ _ hMp.ne']]
    exact htrans i.1 (hmodes hiMode) _ hz
  have hcap (w : IdleLaw.Word) (hw : w ∈ retained g m x C) :
      |rawProjection s row (transition g m) w| ≤ U * L := by
    obtain ⟨hwpos, _, _, hwpart, hwcount, _⟩ := Finset.mem_filter.mp hw
    let q := mainLikelihood g m w (nominalTemperature d m)
    have hfloor := mainLikelihood_floor g hMp hL hm hwpart hβlo ha hτ
      ⟨by linarith only [hβ.1, hβlo], hβ.2⟩ hlo hhi hcard hwcount (fun i hi => Or.inr (htr i hi))
    have hq : 0 < q := (Real.exp_pos _).trans_le hfloor
    have hlogq : -Real.log q ≤ S * L := by
      have h := Real.log_le_log (Real.exp_pos _) hfloor
      rw [Real.log_exp] at h
      exact (by linarith only [h] : -Real.log q ≤ floorExponent βlo βhi a H K C τ * L).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hLp.le)
    have hratio := hrel (((le_max_right Mclip Mrel).trans (le_max_left _ _)).trans hMs)
      d hrate₀ hrate₁ hlo hhi hcard hdx g hm hβ hwpart hwcount (fun i hi => Or.inr (htr i hi))
    have hpq : |transition g m w - q| ≤ ε * q := by
      have he : |transition g m w / q - 1| ≤ ε := hratio.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      rwa [← div_self hq.ne', ← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq] at he
    have hdiff := (abs_le.mp (relativeWordLaw_surprisal hq hε hpq).2).2
    have hsurp : -Real.log (transition g m w) ≤ (S + 1) * L := by
      have hε' : 2 * ε ≤ 1 := by linarith
      rw [add_mul, one_mul]
      linarith only [hdiff, hlogq, hε', hL]
    have hsurp₀ := surprisal_nonneg g hstat hwpos
    have hdebit := (mainDebit_le hMp hLp hH₀ hhi hwpart hwcount).trans
      (div_le_self (by positivity : 0 ≤ H * C * L) hM₁)
    unfold rawProjection
    refine (abs_add_le _ _).trans ?_
    have hdebitAbs : |-(index w : ℝ) * spacing s| = IdleLaw.mass s (index w) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hs.le]
      rfl
    rw [abs_mul (row 0), abs_mul (row 1), abs_of_nonneg hsurp₀, hdebitAbs]
    calc
      _ ≤ D * (H * C * L) + D * ((S + 1) * L) := add_le_add
        (mul_le_mul (hrow 0) hdebit (mul_nonneg (Nat.cast_nonneg _) hs.le) hD)
        (mul_le_mul (hrow 1) hsurp hsurp₀ hD)
      _ = _ := by unfold U; ring
  have htail := (hclip (((le_max_left Mclip Mrel).trans (le_max_left _ _)).trans hMs)
    d hrate₀ hlo hdx hhi hcard g m hm).1
  have hbad : transitionMean g m (fun w => if w ∉ retained g m x C then (1 : ℝ) else 0) ≤
      11 * Real.exp (-4 * L) :=
    (complementMean_le g hstat hm hMp hLp ha hlo hmass).trans
      (by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
        rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 11 * Real.exp (-4 * length₂ s))] at h
        exact h)
  have hJbound : 16 * J ≤ M := (le_max_right _ _).trans hMsize
  have hcardExp := support_le_exp g hstat hm hhi hcard hJ hM₄ hL hLM hJbound
  have hv : 1 ≤ M ^ 4 := one_le_pow₀ hM₁
  have hthird : transitionMean g m (fun w => |rawProjection s row (transition g m) w| ^ 3) ≤
      (U * L) ^ 3 + 6129 * D ^ 3 := by
    rw [transitionMean_partition g m (Finset.filter_subset _ _ :
      retained g m x C ⊆ words g m)]
    exact add_le_add (retainedThird_le g hstat row x C (mul_nonneg hU hLp.le) hcap)
      ((rawProjection_bad_moment_le g hs.le hstat row (retained g m x C)
        (show 0 < (3 : ℕ) by decide) hv hbad).trans
        (budget_le_constant g hm row hD hrow hM₄ hlog hLM hs.le hcardExp))
  refine (centeredThird_le_rawThird g hstat row).trans ?_
  calc
    _ ≤ 8 * ((U * L) ^ 3 + 6129 * D ^ 3) := mul_le_mul_of_nonneg_left hthird (by norm_num)
    _ ≤ 8 * ((U * L) ^ 3 + (6129 * D ^ 3) * L ^ 3) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))) (by norm_num)
    _ = _ := by ring

open AutonomousScoreLimit (Cut)

/-- The part of the original integrated third moment whose actual source
is in the main band. Path weights, centering, and surprisal are unchanged. -/
def mainThird (W : Cut F) : ℝ :=
  ∑ j ∈ Finset.range W.steps, expectation W.domain W.gates W.steps W.initial (fun w =>
    let l := sourceLevel W.initial j w
    if main W.mesh l then
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3)
    else 0)

/-- The exact original path contribution of contacts sourced outside
the main band. -/
def offMainThird (W : Cut F) : ℝ :=
  ∑ j ∈ Finset.range W.steps, expectation W.domain W.gates W.steps W.initial (fun w =>
    let l := sourceLevel W.initial j w
    if main W.mesh l then 0 else
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3))

theorem integratedThird_eq_main_add_offMain (W : Cut F) :
    integratedThird W.domain W.gates W.row W.steps W.initial = mainThird W + offMainThird W := by
  simp only [integratedThird, mainThird, offMainThird, expectation, smul_eq_mul, ← Finset.sum_add_distrib,
    ← mul_add]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

private theorem mainThird_le (W : Cut F) {K C : ℝ} (hC : 0 ≤ C)
    (hcount : (W.steps : ℝ) * W.contactLength ≤ K * W.radius ^ 2)
    (hthird : ∀ j < W.steps, ∀ l ≤ W.initial, l ∈ stationaryUsed W.mesh → main W.mesh l →
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3) ≤
        C * (W.contactLength / W.radius) ^ 3) :
    mainThird W ≤ K * C * W.contactLength ^ 2 / W.radius := by
  have hr := W.radius_pos
  have hL := W.contactLength_nonneg
  let cap := C * (W.contactLength / W.radius) ^ 3
  have hcap : 0 ≤ cap := by unfold cap; positivity
  have hlocal := integrated_mono W.domain W.gates W.steps W.initial W.initial_mem
    (f := fun j l => if main W.mesh l then
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3)
      else 0)
    (k := fun _ _ => cap) (by
      intro j hj l hl hstat
      split_ifs with hm
      · exact hthird j hj l hl hstat hm
      · exact hcap)
  calc
    _ ≤ (W.steps : ℝ) * cap := by
      simpa only [mainThird, expectation_const W.domain W.gates W.steps W.initial W.initial_mem,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlocal
    _ = ((W.steps : ℝ) * W.contactLength) * (C * W.contactLength ^ 2 / W.radius ^ 3) := by
      dsimp only [cap]
      field_simp
    _ ≤ (K * W.radius ^ 2) * (C * W.contactLength ^ 2 / W.radius ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

private theorem scale_third (g : Gates F d) (m : ℕ) (row : Fin 2 → ℝ) (t : ℝ) :
    transitionMean g m (fun w => |projectedInnovation g (fun i => t * row i) m w| ^ 3) =
      |t| ^ 3 * transitionMean g m (fun w => |projectedInnovation g row m w| ^ 3) := by
  simp only [projectedInnovation_scale, abs_mul, mul_pow, transitionMean, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The main-band part of the integrated third moment costs at most `Kstep * T * L^2 / R`
on the actual path. Contacts outside the main band retain their exact original
contribution. -/
theorem cutIntegratedThird_main_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K D : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M₀ T : ℝ, 0 ≤ T ∧ ∀ W : Cut F, M₀ ≤ W.setting.2.1 →
      ρ ≤ W.mesh.rate → W.mesh.rate ≤ rmax → a ≤ W.mesh.low → W.mesh.high ≤ H →
      x ≤ W.mesh.x₀ → W.mesh.list ⊆ modes → (W.mesh.list.card : ℝ) ≤ K →
      W.contactLength = length₂ W.setting →
      (∀ j < W.steps, ∀ i, |W.radius * W.row j i| ≤ D) →
      ∀ Kstep : ℝ, (W.steps : ℝ) * W.contactLength ≤ Kstep * W.radius ^ 2 →
      mainThird W ≤ Kstep * T * W.contactLength ^ 2 / W.radius ∧
        integratedThird W.domain W.gates W.row W.steps W.initial ≤
          Kstep * T * W.contactLength ^ 2 / W.radius + offMainThird W := by
  obtain ⟨M₀, T, hT, hlocal⟩ := mainProjectedThird_uniform F modes ρ rmax a H x K D
    hρ hr ha haH hx hx2 hK hD
  refine ⟨M₀, T, hT, ?_⟩
  intro W hM hrate₀ hrate₁ hlo hhi hdx hmodes hcard hlength hrow Kstep hcount
  have hmain := mainThird_le W hT hcount (by
    intro j hj l _ _ hm
    have hbound := hlocal hM W.mesh hrate₀ hrate₁ hlo hhi hdx hmodes hcard W.gates hm
      (fun i => W.radius * W.row j i) (hrow j hj)
    rw [scale_third, abs_of_pos W.radius_pos, ← hlength] at hbound
    apply (mul_le_mul_iff_of_pos_left (pow_pos W.radius_pos 3)).mp
    refine hbound.trans_eq ?_
    field_simp [W.radius_pos.ne'])
  exact ⟨hmain, (integratedThird_eq_main_add_offMain W).trans_le
    (add_le_add hmain le_rfl)⟩

end QG.Scalar.Microscopic.MainProjectedThird

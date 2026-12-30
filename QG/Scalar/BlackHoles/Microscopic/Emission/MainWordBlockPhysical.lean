import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlock
import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordFrozen

/-! Relative comparison on retained blocks of the original main-list walk. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.AutonomousMomentBudget
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open MainMassReference MainWordTemperature MainWordGaussian MainWordRelative MainWordFrozen
open QG.Scalar.Barriers
open private index_eq_cavity_sum from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- For the original fixed main list, the clipped count controls the
literal physical debit in one visit. -/
theorem mainDebit_le (hM : 0 < s.2.1) (hL : 0 < length₂ s) {khi C : ℝ}
    (hkhi : 0 ≤ khi) (hhigh : d.high ≤ khi) {a : IdleLaw.Word}
    (ha : part a (mainBins d)) (hc : (wordCount d a : ℝ) ≤ C * length₂ s) :
    IdleLaw.mass s (index a) ≤ khi * C * length₂ s / s.2.1 := by
  calc
    _ = ∑ i : mainBins d, IdleLaw.mass s i.val.2 * (a i.val : ℝ) := by
      simp only [IdleLaw.mass]
      rw [index_eq_cavity_sum ha, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    _ ≤ ∑ i : mainBins d, (khi / s.2.1) * (a i.val : ℝ) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [le_div_iff₀ hM, mul_comm]
      exact ((mem_mainBins_iff d hM hL i.val).mp i.property).2.2.trans hhigh
    _ = (khi / s.2.1) * (wordCount d a : ℝ) := by
      rw [← Finset.mul_sum, wordCount, Nat.cast_sum]
      congr 1
      exact Finset.sum_coe_sort (mainBins d) (fun i : Bin => (a i : ℝ))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (div_nonneg hkhi hM.le)).trans_eq (by ring)

private theorem nominalTemperature_eq (d : Mesh s) (m : ℕ) :
    nominalTemperature d m = 2 * d.rate * (IdleLaw.mass s m / s.2.1) := by
  unfold nominalTemperature nativeCenter
  ring

/-- The fixed product in the occupation comparison is the nominal temperature of the actual
conditional word law. -/
theorem mainLikelihood_nominal_eq_frozenWordWeight (g : Gates F d) (hM : 0 < s.2.1)
    (m : ℕ) (a : IdleLaw.Word) :
    mainLikelihood g m a (nominalTemperature d m) = frozenWordWeight g m a := by
  unfold mainLikelihood frozenWordWeight
  rw [nominalTemperature_eq]
  congr 1
  field_simp

/-- Precisely the main-list strings for which the local law can be
replaced. The block never freezes the source in this predicate. -/
def Clipped (d : Mesh s) (xlo xhi C : ℝ) (m : ℕ) (a : IdleLaw.Word) : Prop :=
  main d m ∧ IdleLaw.mass s m / s.2.1 ∈ Icc xlo xhi ∧
    part a (mainBins d) ∧ (wordCount d a : ℝ) ≤ C * length₂ s ∧ index a ≤ m

/-- On compact main bands with a fixed finite mode family, the original
conditional transitions compared with the initial independent product
pay a uniform squared-logarithm price. The term linear in block length
is the local cavity-law replacement. The term quadratic in block length
is the change of both transmission and inverse temperature along the
actual path. -/
theorem eventually_clippedMainBlock
    (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi klo khi ρ rateMax K C : ℝ) (hxlo : 0 < xlo) (hxhi : xlo ≤ xhi)
    (hklo : 0 < klo) (hkhi : klo ≤ khi) (hρ : 0 < ρ) (hrate : ρ ≤ rateMax)
    (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ M₀ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        klo ≤ d.low → d.high ≤ khi → xlo ≤ d.x₀ →
        ρ ≤ d.rate → d.rate ≤ rateMax → d.list ⊆ modes → (d.list.card : ℝ) ≤ K →
        ∀ (g : Gates F d) (n m : ℕ), main d m → IdleLaw.mass s m / s.2.1 ∈ Icc xlo xhi →
          let ref := frozenWordWeight g m
          let kept := Along (Clipped d xlo xhi C) n m
          let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / s.2.1 ^ 2)
          (∀ w : WordPath n, kept w →
            0 < pathWeight g n m w ∧ 0 < frozenWeight ref w ∧
              |pathSurprisal g n m w - (-Real.log (frozenWeight ref w))| ≤ δ) ∧
          (∀ event : WordPath n → Prop,
            (∑' w, if event w ∧ kept w then
              ENNReal.ofReal |pathWeight g n m w - frozenWeight ref w| else 0) ≤
              ENNReal.ofReal (Real.exp δ - 1) *
                (∑' w : WordPath n, ENNReal.ofReal (frozenWeight ref w))) := by
  let βlo := ρ * xlo
  let βhi := 2 * rateMax * xhi
  have hβlo : 0 < βlo := mul_pos hρ hxlo
  have hβband : 2 * βlo ≤ βhi := by
    have h := mul_le_mul hrate hxhi hxlo.le (hρ.le.trans hrate)
    dsimp only [βlo, βhi]
    linarith only [h]
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes
    (q := xhi * khi) (mul_pos hxlo hklo)
  obtain ⟨τ', D, hτ', hD, hlip⟩ := mainLikelihood_nominal_log_abs_sub_le_fixedModes F modes
    xlo xhi klo khi ρ rateMax hxlo hxhi hklo hρ hrate
  let A := max 0 (relativeConstant βlo βhi klo khi K C τ rateMax)
  let P := max 0 (logMassCoefficient (2 * ρ * xlo) βhi klo khi rateMax τ' D)
  let J := binCountCap khi K
  let B := P * (2 * J + C) * (khi * C)
  have hA : 0 ≤ A := le_max_left _ _
  have hP : 0 ≤ P := le_max_left _ _
  have hkhi₀ := hklo.le.trans hkhi
  have hJ : 0 ≤ J := by unfold J binCountCap; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨M₁, hm₁⟩ := transition_relative_uniform_largeMass βlo βhi klo khi K C τ ρ rateMax xlo
    hβlo (by linarith) hklo hkhi hK hC hτ hρ hxlo
  have hsize := (Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop (2*A))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨M₂, hm₂⟩ := eventually_atTop.1 (hsize.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max M₁ M₂, A, B, hA, hB, ?_⟩
  intro s hM₀ d hlo hhi hdx hrateLo hrateHi hmodes hcard g n m hm hx
  let M := s.2.1
  let L := length₂ s
  have ⟨⟨hsizeM, hlog⟩, hM₁⟩ := hm₂ M ((le_max_right _ _).trans hM₀)
  have hM := zero_lt_one.trans_le hM₁
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hLp := zero_lt_one.trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hLp)
  let ε := A * (L ^ 2 / M ^ 2)
  let ζ := B * n * (L ^ 2 / M ^ 2)
  have hε : ε ≤ 1 / 2 := by
    rw [Real.exp_log hM, le_div_iff₀ (by positivity : 0 < Real.log M ^ 4)] at hsizeM
    have hM₂ : M ≤ M ^ 2 := le_self_pow₀ hM₁ (by decide)
    have h' : (2 * A) * L ^ 2 ≤ M := by
      simpa only [L, length₂, ← pow_mul] using hsizeM
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hM)]
    linarith only [h'.trans hM₂]
  have hβ (j : ℕ) (hj : IdleLaw.mass s j / M ∈ Icc xlo xhi) :
      nominalTemperature d j ∈ Icc (2 * βlo) βhi := by
    rw [nominalTemperature_eq]
    refine ⟨?_, ?_⟩
    · dsimp only [βlo]
      have h := mul_le_mul hrateLo hj.1 hxlo.le (hρ.le.trans hrateLo)
      linarith only [h]
    · dsimp only [βhi]
      have h := mul_le_mul hrateHi hj.2 (hxlo.le.trans hj.1) (hρ.le.trans hrate)
      linarith only [h]
  have htr (j : ℕ) (hj : IdleLaw.mass s j / M ∈ Icc xlo xhi) (i : Bin) (hi : i ∈ mainBins d) :
      τ ≤ binTransmission s F j i := by
    obtain ⟨hiMode, hk⟩ := (mem_mainBins_iff d hM hLp i).mp hi
    have hkl := hlo.trans hk.1
    have hz : IdleLaw.mass s j / M * scaledFrequency s i.2 ∈ Icc (xlo*klo) (xhi*khi) :=
      ⟨mul_le_mul hj.1 hkl hklo.le (hxlo.le.trans hj.1),
        mul_le_mul hj.2 (hk.2.trans hhi) (hklo.le.trans hkl) (hxlo.le.trans hxhi)⟩
    unfold binTransmission
    rw [show IdleLaw.mass s j * IdleLaw.mass s i.2 =
      IdleLaw.mass s j / M * scaledFrequency s i.2 by
        unfold scaledFrequency
        rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']]
    exact htrans i.1 (hmodes hiMode) _ hz
  have hpositive (j : ℕ) (hj : main d j) (hxj : IdleLaw.mass s j / M ∈ Icc xlo xhi)
      (a : IdleLaw.Word) (ha : part a (mainBins d)) (hc : (wordCount d a : ℝ) ≤ C * L) :
      0 < mainLikelihood g j a (nominalTemperature d j) :=
    (Real.exp_pos _).trans_le (mainLikelihood_floor g hM hL hj ha hβlo hklo hτ
      ⟨by linarith only [(hβ j hxj).1, hβlo], (hβ j hxj).2⟩
      hlo hhi hcard hc (fun i hi => Or.inr (htr j hxj i hi)))
  let q j a := mainLikelihood g j a (nominalTemperature d j)
  let good j a := Clipped d xlo xhi C j a ∧
    |IdleLaw.mass s j - IdleLaw.mass s m| ≤ (n : ℝ) * (khi * C * L / M)
  have hstep : ∀ j a, good j a → 0 < q j a ∧ 0 < frozenWordWeight g m a ∧
      |transition g j a / q j a - 1| ≤ ε ∧
      |Real.log (q j a) - Real.log (frozenWordWeight g m a)| ≤ ζ := by
    rintro j a ⟨⟨hj, hxj, ha, hc, _⟩, hchange⟩
    rw [← mainLikelihood_nominal_eq_frozenWordWeight g hM]
    refine ⟨hpositive j hj hxj a ha hc, hpositive m hm hx a ha hc, ?_, ?_⟩
    · exact (hm₁ ((le_max_left _ _).trans hM₀) d hrateLo hrateHi hlo hhi hcard hdx
        g hj (hβ j hxj) ha hc (fun i hi => Or.inr (htr j hxj i hi))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have h := hlip d hM hLp hlo hhi hrateLo hrateHi hmodes g hj hm hxj hx ha
      have hsizeA : 2 * ((mainBins d).card : ℝ) + (wordCount d a : ℝ) ≤ (2 * J + C) * L := by
        rw [add_mul, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (mainBins_card_le d hM hL hhi hcard) (by norm_num)) hc
      have hu : |IdleLaw.mass s j / M - IdleLaw.mass s m / M| ≤
          (n : ℝ) * (khi * C * L / M) / M := by
        rw [← sub_div, abs_div, abs_of_pos hM]
        exact div_le_div_of_nonneg_right hchange hM.le
      refine h.trans ?_
      calc
        _ ≤ P * ((2 * J + C) * L) * ((n : ℝ) * (khi * C * L / M) / M) := by
          calc
            _ ≤ P * (2 * ((mainBins d).card : ℝ) + (wordCount d a : ℝ)) *
                |IdleLaw.mass s j / M - IdleLaw.mass s m / M| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                (abs_nonneg _)
            _ ≤ _ := by gcongr
        _ = ζ := by unfold ζ B; ring
  have hgood (w : WordPath n) (hw : Along (Clipped d xlo xhi C) n m w) : Along good n m w :=
    along_with_initialMassBound (by positivity) hs.le
      (fun j a hj => ⟨hj.2.2.2.2, mainDebit_le hM hLp hkhi₀ hhi hj.2.2.1 hj.2.2.2.1⟩) hw
  have heq : (n : ℝ) * (2 * ε + ζ) = (n : ℝ) * (2 * A + B * n) * (L ^ 2 / M ^ 2) := by
    unfold ε ζ
    ring
  refine ⟨fun w hw => ?_, fun event => ?_⟩
  · obtain ⟨hp, hq, _, hlog⟩ := pathSurprisal_sub_frozen g q _ good hε hstep (hgood w hw)
    exact ⟨hp, hq, heq ▸ hlog⟩
  · rw [← heq]
    refine le_trans ?_ (retainedVariation_le g q _ good hε hstep n m event)
    apply ENNReal.tsum_le_tsum
    intro w
    split
    · rename_i h
      rw [ite_eq_left ⟨h.1, hgood w h.2⟩]
    · exact zero_le

end QG.Scalar.Microscopic.MainWordBlock

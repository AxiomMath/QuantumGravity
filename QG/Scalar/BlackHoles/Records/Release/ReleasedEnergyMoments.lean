import QG.Scalar.BlackHoles.Records.Release.ReleasedLowMass
import QG.Spectral.Continuous

/-! Centered regular-energy moments on the original occupied release blocks. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding blockVector
open QG.Canonical.BH (blockVector)
open QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven ContinuousLinearMap
open scoped Classical ENNReal Topology

namespace QG.Scalar.Records

open private boundedSmul from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private def releaseEnergyWeight (R : ℝ) (j n : ℕ) : ℝ → ℂ :=
  (Icc (r j / 2) (2 * r j)).indicator fun e => ((min (R / 50) |e - R| ^ n : ℝ) : ℂ)

/-- The bounded centered-energy power on the original left spectral band.
Its clip is the distance from the launch energy to the release cutoff. -/
def releaseEnergyMoment (R : ℝ) (j n : ℕ) : Op (B.clock.H j) :=
  (B.clock.join j).left.pull (B.clock.data.C.bounded (releaseEnergyWeight R j n))

private theorem releaseEnergyWeight_borel (R : ℝ) (hR : 0 ≤ R) (j n : ℕ) :
    IsBoundedBorel (releaseEnergyWeight R j n) := by
  refine bbInd measurableSet_Icc ⟨by fun_prop, (R / 50) ^ n, ?_⟩
  intro e
  have hclip : 0 ≤ min (R / 50) |e - R| := le_min (by positivity) (abs_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hclip _)]
  exact pow_le_pow_left₀ hclip (min_le_left _ _) n

private theorem left_pull_mul {H K L : Hilbert} (G : Split H K L) (P Q : Op H) :
    G.left.pull (P * Q) = G.left.pull P * G.left.pull Q := by
  apply onTotal (QG.Witness.pairTotal G)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, Split.first]

/-- The clipped centered-energy moment has a uniform operator-norm ceiling
on every installed dyad. -/
theorem releaseEnergyMoment_norm_le (R : ℝ) (hR : 0 ≤ R) (j n : ℕ) :
    ‖releaseEnergyMoment B R j n‖ ≤ (R / 50) ^ n := by
  apply (QG.Witness.pullNorm (B.clock.join j).left.toOperation _).trans
  refine boundedNorm _ (releaseEnergyWeight_borel R hR j n) (by positivity) ?_
  intro e
  by_cases he : e ∈ Icc (r j / 2) (2 * r j)
  · rw [releaseEnergyWeight, indicator_of_mem he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_min (by positivity) (abs_nonneg _)) _)]
    exact pow_le_pow_left₀ (le_min (by positivity) (abs_nonneg _)) (min_le_left _ _) n
  · rw [releaseEnergyWeight, indicator_of_notMem he, norm_zero]
    positivity

/-- A sharp lower-energy cut of the original joined block costs the
reciprocal squared spectral separation at each fixed moment order. -/
theorem releaseLowEnergy_sq_le_moment (R : ℝ) (hR : 0 < R) (j n : ℕ)
    (v : (B.clock.H j).E) :
    ‖releaseLowEnergy B R j v‖ ^ 2 ≤
      ‖releaseEnergyMoment B R j n v‖ ^ 2 / (R / 50) ^ (2 * n) := by
  let S := Icc (r j / 2) (2 * r j) ∩ Iio (49 * R / 50)
  let D := B.clock.data.C
  let G := B.clock.join j
  let Q := G.left.pull (D.P S)
  let g := releaseEnergyWeight R j n
  let M := G.left.pull (D.bounded g)
  let gap := (R / 50) ^ n
  have hGap : 0 < gap := by dsimp only [gap]; positivity
  have hS : MeasurableSet S := measurableSet_Icc.inter measurableSet_Iio
  have hg : IsBoundedBorel g := releaseEnergyWeight_borel R hR.le j n
  have he : ind S * g = (gap : ℂ) • ind S := by
    funext e
    by_cases hh : e ∈ S
    · have hband : e ∈ Icc (r j / 2) (2 * r j) := hh.1
      have hlt : e < 49 * R / 50 := hh.2
      have hsep : R / 50 ≤ |e - R| := by
        rw [abs_of_neg (by linarith : e - R < 0)]
        linarith
      simp [ind, hh, g, releaseEnergyWeight, hband, min_eq_left hsep, gap]
    · simp [ind, hh]
  have hcomp : Q (M v) = (gap : ℂ) • Q v := by
    have hD : D.P S * D.bounded g = (gap : ℂ) • D.P S := by
      ext u
      rw [mul_apply_eq_comp, ← boundedInd D hS, boundedMul D (indBB hS) hg, he, smul_apply]
      exact boundedSmul D _ (indBB hS) u
    change (G.left.pull (D.P S) * G.left.pull (D.bounded g)) v = _
    rw [← left_pull_mul, hD, map_smul, smul_apply]
  have hQ : ‖Q‖ ≤ 1 := by
    refine (QG.Witness.pullNorm G.left.toOperation _).trans ?_
    rw [← boundedInd D hS]
    refine boundedNorm _ (indBB hS) zero_le_one ?_
    intro e
    by_cases he : e ∈ S <;> simp [ind, he]
  have hle := Q.le_of_opNorm_le hQ (M v)
  rw [hcomp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGap] at hle
  change ‖Q v‖ ^ 2 ≤ ‖M v‖ ^ 2 / _
  rw [show (R / 50) ^ (2 * n) = gap ^ 2 by
    dsimp only [gap]
    rw [← pow_mul, Nat.mul_comm 2 n]]
  apply (le_div_iff₀ (pow_pos hGap _)).mpr
  have hs := pow_le_pow_left₀ (mul_nonneg hGap.le (norm_nonneg _)) hle 2
  rw [one_mul, mul_pow, mul_comm] at hs
  exact hs

private theorem releaseEnergyMoment_sq_le_comparison (R : ℝ) (hR : 0 ≤ R)
    (j n : ℕ) (u v : (B.clock.H j).E) :
    ‖releaseEnergyMoment B R j n u‖ ^ 2 ≤ 2 * ‖releaseEnergyMoment B R j n v‖ ^ 2 +
      (2 * (R / 50) ^ (2 * n)) * ‖u - v‖ ^ 2 := by
  let M := releaseEnergyMoment B R j n
  let a := (R / 50) ^ n
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hdiff : ‖M (u - v)‖ ≤ a * ‖u - v‖ := by
    apply (M.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right (releaseEnergyMoment_norm_le B R hR j n) (norm_nonneg _)
  have htri : ‖M u‖ ≤ ‖M v‖ + a * ‖u - v‖ := by
    rw [show M u = M v + M (u - v) by rw [← map_add, add_sub_cancel]]
    exact (norm_add_le _ _).trans (add_le_add_right hdiff _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  change ‖M u‖ ^ 2 ≤ _
  rw [show (R / 50) ^ (2 * n) = a ^ 2 by rw [Nat.mul_comm, pow_mul]]
  nlinarith only [hsq, sq_nonneg (‖M v‖ - a * ‖u - v‖)]

/-- Squared block approximation errors carry only a fixed polynomial cost
in the clipped moment sum. This estimate uses the original joined block
spaces on both sides and allows comparison families with infinitely many
blocks. -/
theorem releaseEnergyMoment_sum_le_comparison (R : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (u v : (j : {j : ℕ // B.clock.s.floor ≤ j}) → (B.clock.H j).E) :
    (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal (‖releaseEnergyMoment B R j n (u j)‖ ^ 2)) ≤
      2 * (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal (‖releaseEnergyMoment B R j n (v j)‖ ^ 2)) +
        ENNReal.ofReal (2 * (R / 50) ^ (2 * n)) * (∑' j, ENNReal.ofReal (‖u j - v j‖ ^ 2)) := by
  classical
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  convert ENNReal.ofReal_le_ofReal (releaseEnergyMoment_sq_le_comparison B R hR j n (u j) (v j)) using 1
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (show 0 ≤ 2 * (R / 50) ^ (2 * n) by positivity)]
  norm_num

/-- A regular-energy moment budget on comparison profiles suffices on
the literal occupied letters if the same profiles approximate the original
blocks to arbitrary inverse powers in squared Hilbert norm. -/
theorem arrival_releaseEnergyMoment_eventually_of_comparison
    (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (hComparison : ∀ n N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      ∃ v : (j : {j : ℕ // B.clock.s.floor ≤ j}) → (B.clock.H j).E,
        (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
          (‖releaseEnergyMoment B R j n (v j)‖ ^ 2)) ≤ ENNReal.ofReal (R / 4) ∧
        (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
          (‖blockVector B.clock j (arrival A i R h (ket k)) - v j‖ ^ 2)) ≤
          ENNReal.ofReal ((R ^ N)⁻¹)) :
    ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseEnergyMoment B R j n (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
        ENNReal.ofReal R := by
  intro n
  filter_upwards [eventually_ge_atTop (2 : ℝ), hComparison n (2 * n + 1)] with R hLarge hComp
  intro h k
  have hR : 0 < R := by linarith
  obtain ⟨v, hMoment, hDifference⟩ := hComp h k
  refine (releaseEnergyMoment_sum_le_comparison B R hR.le n _ v).trans ?_
  calc
    _ ≤ 2 * ENNReal.ofReal (R / 4) +
        ENNReal.ofReal (2 * (R / 50) ^ (2 * n)) * ENNReal.ofReal ((R ^ (2 * n + 1))⁻¹) := by
      gcongr
    _ ≤ ENNReal.ofReal (R / 2) + ENNReal.ofReal (R / 2) := by
      have hhalf : 2 * ENNReal.ofReal (R / 4) = ENNReal.ofReal (R / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      rw [hhalf]
      gcongr
      rw [← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (pow_pos hR _), pow_succ, ← mul_assoc, div_mul_eq_mul_div]
      have hpower : (R / 50) ^ (2 * n) ≤ R ^ (2 * n) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hR2 : 2 ≤ R ^ 2 / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        nlinarith only [hLarge, sq_nonneg (R - 2)]
      calc
        _ ≤ 2 * R ^ (2 * n) := mul_le_mul_of_nonneg_left hpower (by norm_num)
        _ ≤ R ^ 2 / 2 * R ^ (2 * n) := mul_le_mul_of_nonneg_right hR2 (by positivity)
        _ = _ := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A single polynomial ceiling for each fixed-order centered moment
gives arbitrary inverse powers of the original occupied projection sum. -/
theorem arrival_releaseLowEnergy_eventually_of_letter_moments
    (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (hMoment : ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseEnergyMoment B R j n (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
        ENNReal.ofReal R) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseLowEnergy B R j (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
        ENNReal.ofReal ((R ^ m)⁻¹) := by
  intro m
  let n := m + 1
  filter_upwards [eventually_ge_atTop (2500 : ℝ), hMoment n] with R hLarge hBound
  intro h k
  have hR : 0 < R := by linarith
  let C : ℝ := (R / 50) ^ (2 * n)
  have hC : 0 < C := by dsimp only [C]; positivity
  let ι := {j : ℕ // B.clock.s.floor ≤ j}
  let moment (j : ι) :=
    ‖releaseEnergyMoment B R j n (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2
  calc
    _ ≤ ∑' j : ι, ENNReal.ofReal (moment j / C) := by
      apply ENNReal.tsum_le_tsum
      intro j
      exact ENNReal.ofReal_le_ofReal (releaseLowEnergy_sq_le_moment B R hR j n _)
    _ = (∑' j : ι, ENNReal.ofReal (moment j)) * ENNReal.ofReal C⁻¹ := by
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (show 0 ≤ moment _ from sq_nonneg _),
        ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal C⁻¹ := by
      gcongr
      exact hBound h k
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hR.le, ← div_eq_mul_inv]
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div, div_le_div_iff₀ hC (pow_pos hR _), one_mul, ← pow_succ']
      change R ^ n ≤ C
      rw [show C = ((R / 50) ^ 2) ^ n by exact pow_mul _ _ _]
      apply pow_le_pow_left₀ hR.le _ n
      rw [div_pow]
      apply (le_div_iff₀ (by norm_num)).mpr
      rw [_root_.sq R, show (50 : ℝ) ^ 2 = 2500 by norm_num]
      exact mul_le_mul_of_nonneg_left hLarge hR.le

/-- On the literal admitted load, the physical-mass tail is rapid on
the whole incident unit ball given the centered regular-energy moments
of the three occupied letters. -/
theorem arrival_release_lowMass_eventually_of_letter_moments
    (A : QG.Canonical.BH.Occupation B) (i : Bool)
    (hMoment : ∀ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : {j : ℕ // B.clock.s.floor ≤ j}, ENNReal.ofReal
        (‖releaseEnergyMoment B R j n (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤
        ENNReal.ofReal R) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      B.Y.μ (loadTime R) (arrival A i R h v) {l | M l < 9 * R / 10} ≤
        ENNReal.ofReal ((R ^ m)⁻¹) :=
  arrival_release_lowMass_eventually_of_letter_energy B A i
    (arrival_releaseLowEnergy_eventually_of_letter_moments B A i hMoment)

end QG.Scalar.Records

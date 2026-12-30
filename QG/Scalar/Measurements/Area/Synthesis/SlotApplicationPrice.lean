import QG.Scalar.Measurements.Area.Synthesis.SlotDeterministic
import QG.Scalar.Measurements.Area.Synthesis.SlotCounts

/-! Polynomial bounds on the geometric clipping box and the maximum
real vertex exponent. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.Synthesis

set_option maxHeartbeats 1200000 in
theorem slot_application_caps {ι : Type} [Fintype ι] {k n q : ℕ} {a R : ℝ}
    (hq : 1 ≤ q) (ha : 16 ≤ a) (hk : (k : ℝ) ≤ a) (hd : (Fintype.card ι : ℝ) ≤ a^q)
    (hn : (n : ℝ) ≤ a^q) (hR : R ≤ a^q) (hR₀ : 0 ≤ R) :
    2 * slotDeterministicClip ι k n a R ≤ a^(38*q+9 : ℕ) ∧
      slotDeterministicVertexCap (Fintype.card ι) (slotDeterministicClip ι k n a R)
        (2*(Fintype.card ι : ℝ)) ≤ a^(38*q+9 : ℕ) := by
  let t := a^q
  let d : ℝ := Fintype.card ι
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have hAt : a ≤ t := le_self_pow₀ ha₁ (by omega)
  have ht : 1 ≤ t := ha₁.trans hAt
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hd₀ : 0 ≤ d := by positivity
  have hKt : (k : ℝ) ≤ t := hk.trans hAt
  have hMono {m j : ℕ} (hm : m ≤ j) : t^m ≤ t^j := pow_le_pow_right₀ ht hm
  have h28 : t^2 ≤ t^18 := hMono (by decide)
  have h38 : t^3 ≤ t^18 := hMono (by decide)
  have h48 : t^4 ≤ t^18 := hMono (by decide)
  have h18 : t ≤ t^18 := by simpa only [pow_one] using hMono (show 1 ≤ 18 by decide)
  have h08 : 1 ≤ t^18 := one_le_pow₀ ht
  have hLog₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLog : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [hh]
  have h16 : a^16*R ≤ t^17 := by
    calc
      _ ≤ t^16*t := by gcongr
      _ = _ := by ring
  have h9 : a^9*R ≤ t^18 := by
    calc
      _ ≤ t^9*t := by gcongr
      _ = t^10 := by ring
      _ ≤ _ := hMono (by decide)
  have hD16 : d*(a^16*R) ≤ t^18 := by
    calc
      _ ≤ t*t^17 := by gcongr
      _ = _ := by ring
  have hK16 : (k : ℝ)*(a^16*R) ≤ t^18 := by
    calc
      _ ≤ t*t^17 := by gcongr
      _ = _ := by ring
  have hKN : (k : ℝ)*n ≤ t^2 := by
    simpa only [pow_two] using (mul_le_mul hKt hn (by positivity : (0 : ℝ) ≤ n) ht₀)
  have hD2 : d^2 ≤ t^2 := pow_le_pow_left₀ hd₀ hd 2
  have hK2 : (k : ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by positivity) hKt 2
  have hKN2 : ((k : ℝ)*n)^2 ≤ t^4 := by
    calc
      _ ≤ (t^2)^2 := pow_le_pow_left₀ (by positivity) hKN 2
      _ = _ := by ring
  have hKND : (k : ℝ)*n*d ≤ t^3 := by
    calc
      _ ≤ t^2*t := by gcongr
      _ = _ := by ring
  have hLogK : (k : ℝ)*Real.log 2 ≤ t := by
    simpa only [mul_one] using mul_le_mul hKt hLog hLog₀ ht₀
  have hBase : slotRawPriceBase (Fintype.card ι) k n a R ≤ 30*t^18 := by
    dsimp only [slotRawPriceBase]
    linarith only [hd.trans h18, hD16, hKN.trans h28, hKt.trans h18, hLogK.trans h18,
      hK16, h9, h08]
  have hTarget : slotTargetPrice k ≤ 25*t^18 := by
    dsimp only [slotTargetPrice]
    linarith only [hK2.trans h28, hKt.trans h18, h08]
  have hLinear : (Fintype.card (SlotJetData.LinearLabel ι k n) : ℝ) ≤ 15*t^18 := by
    rw [SlotJetData.linearLabel_card]
    push_cast
    change 2*d + d^2 + 3*(k : ℝ)*n + (k : ℝ)*n*d + 2*((k : ℝ)*n)^2 + 4*(k : ℝ) + 2 ≤ _
    linarith only [hd.trans h18, hD2.trans h28, hKN.trans h28, hKND.trans h38, hKN2.trans h48,
      hKt.trans h18, h08]
  have hWick : (Fintype.card (SlotJetData.WickLabel ι k n) : ℝ) ≤ 2*t^18 := by
    rw [SlotJetData.wickLabel_card]
    push_cast
    linarith only [hd.trans h18, hKN.trans h28]
  let clip := slotDeterministicClip ι k n a R
  have hClip : clip ≤ 2^14*t^18 := by
    have hA2 := (pow_le_pow_left₀ ha₀ hAt 2).trans h28
    dsimp only [clip, slotDeterministicClip, slotClipRadius]
    linarith only [h08, hd.trans h18, hBase, hTarget, hA2, hLinear, hWick]
  have hClip₀ : 0 ≤ clip := by
    dsimp [clip, slotDeterministicClip, slotClipRadius, slotTargetPrice, slotRawPriceBase]
    positivity
  have hPrice : 2^33*t^38 ≤ a^(38*q+9 : ℕ) := by
    calc
      _ ≤ a^9*t^38 := mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ)^33 ≤ 16^9).trans
        (pow_le_pow_left₀ (by norm_num) ha 9)) (pow_nonneg ht₀ _)
      _ = _ := by
        rw [show 38*q+9 = q*38+9 by omega, pow_add, pow_mul]
        exact mul_comm _ _
  refine ⟨?_, ?_⟩
  · calc
      2 * clip ≤ 2^15*t^18 := by linarith only [hClip]
      _ ≤ 2^33*t^38 := by
        have hh := hMono (show 18 ≤ 38 by decide)
        have hp := pow_nonneg ht₀ 38
        linarith only [hh, hp]
      _ ≤ _ := hPrice
  · have hPoly : 4*d + 16*d^2 ≤ 20*t^2 := by
      have h1 := hd.trans (show t ≤ t^2 by simpa only [pow_one] using hMono (show 1 ≤ 2 by decide))
      linarith only [h1, hD2]
    calc
      slotDeterministicVertexCap (Fintype.card ι) clip (2*d) = (4*d+16*d^2)*clip^2 := by
        dsimp only [slotDeterministicVertexCap]
        ring
      _ ≤ (20*t^2)*(2^14*t^18)^2 := by gcongr
      _ = (20*2^28)*t^38 := by ring
      _ ≤ 2^33*t^38 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht₀ _)
      _ ≤ _ := hPrice

end QG.Scalar.Measurements.Area.Synthesis

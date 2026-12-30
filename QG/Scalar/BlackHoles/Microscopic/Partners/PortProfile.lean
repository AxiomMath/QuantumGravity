import QG.ScalarModel.BlackHoles.Stationary
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets

/-! The actual even slot profile with its square partition on the
whole frequency axis. The profile sits strictly inside the mesh window. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Binding (receiptPacketProfile receiptPacketProfile_smooth
  receiptPacketProfile_tsupport receiptPacketProfile_sq_add_shift)

namespace QG.Scalar.Microscopic

open private receiptAngle from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets

private def portStart (ε : ℝ) := -(1 + ε / 2) / 2

/-- Period one with a transition of width `ε/2`, centered at zero. -/
def portProfile (ε : ℝ) := receiptPacketProfile (portStart ε) 1 (ε / 2)

private theorem receiptAngle_complement {e : ℝ} (he : e ≠ 0) (x : ℝ) :
    receiptAngle e (e - x) = Real.pi / 2 - receiptAngle e x := by
  have hx : (e - x) / e = 1 - x / e := by field_simp
  have hsub : 1 - (1 - x / e) = x / e := sub_sub_cancel 1 _
  unfold receiptAngle Real.smoothTransition
  rw [hx, hsub, add_comm (expNegInvGlue (1 - x / e))]
  have hd := (Real.smoothTransition.pos_denom (x / e)).ne'
  generalize hq : expNegInvGlue (x / e) = q at *
  generalize hp : expNegInvGlue (1 - x / e) = p at *
  field_simp [hd]
  ring

theorem portProfile_even {ε : ℝ} (hε : 0 < ε) : Function.Even (portProfile ε) := by
  intro t
  let a := portStart ε
  let e := ε / 2
  have he : e ≠ 0 := by positivity
  have h₁ : -t - a = e - (t - a - 1) := by dsimp [a, e, portStart]; ring
  have h₂ : -t - a - 1 = e - (t - a) := by dsimp [a, e, portStart]; ring
  change receiptPacketProfile a 1 e (-t) = receiptPacketProfile a 1 e t
  rw [receiptPacketProfile, receiptPacketProfile, h₂, h₁,
    receiptAngle_complement he, receiptAngle_complement he, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub]
  ring

theorem portProfile_tsupport {ε : ℝ} (hε : 0 < ε) :
    tsupport (portProfile ε) ⊆ Ioo (-(1 + ε) / 2) ((1 + ε) / 2) := by
  rw [portProfile, receiptPacketProfile_tsupport one_pos (by positivity)]
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := ht
  unfold portStart at ht₁ ht₂
  exact ⟨by linarith, by linarith⟩

private theorem portProfile_sq_sum_period {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1/4)
    {k : ℝ} (hk : k ∈ Ico (portStart ε) (portStart ε + 1)) :
    HasSum (fun i : ℤ => portProfile ε (k + i) ^ 2) 1 := by
  let a := portStart ε
  let e := ε / 2
  have he : 0 < e := by positivity
  have he' : e < 1 := by dsimp [e]; linarith
  have hsum : portProfile ε k ^ 2 + portProfile ε (k + 1) ^ 2 = 1 := by
    simpa only [portProfile, div_one] using
      receiptPacketProfile_sq_add_shift he he'.le (show k ∈ Icc a (a + 1) from ⟨hk.1, hk.2.le⟩)
  rw [← hsum]
  apply ((hasSum_ite_eq (0 : ℤ) (portProfile ε k ^ 2)).add
    (hasSum_ite_eq (1 : ℤ) (portProfile ε (k + 1) ^ 2))).congr_fun
  intro i
  rcases eq_or_ne i 0 with rfl | hi₀
  · norm_num
  rcases eq_or_ne i 1 with rfl | hi₁
  · norm_num
  have hout : portProfile ε (k + i) = 0 := by
    by_contra h
    have hh := subset_tsupport _ (show k + i ∈ Function.support (portProfile ε) from h)
    change k + i ∈ tsupport (receiptPacketProfile a 1 e) at hh
    rw [receiptPacketProfile_tsupport one_pos he] at hh
    by_cases hi : i ≤ (-1 : ℤ)
    · have hle : (i : ℝ) ≤ -1 := by exact_mod_cast hi
      linarith only [hh.1, hk.2, hle]
    · have hge : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      linarith only [hh.2, hk.1, hge, he']
  simp [hi₀, hi₁, hout]

theorem portProfile_sq_sum {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (t : ℝ) :
    HasSum (fun i : ℤ => portProfile ε (t + i) ^ 2) 1 := by
  let a := portStart ε
  let n := ⌊t - a⌋
  let k := t - (n : ℝ)
  have hk : k ∈ Ico a (a + 1) := by
    refine ⟨?_, ?_⟩
    · dsimp [k, n]
      linarith [Int.floor_le (t - a)]
    · dsimp [k, n]
      linarith [Int.lt_floor_add_one (t - a)]
  have h := (Equiv.addRight n).hasSum_iff.mpr (portProfile_sq_sum_period hε₀ hε₁ hk)
  apply h.congr_fun
  intro i
  change _ = portProfile ε (k + ((i + n : ℤ) : ℝ)) ^ 2
  rw [Int.cast_add]
  congr 2
  dsimp [k]
  ring

/-- Install the explicit time profile for any permitted canonical list
and scalar mesh parameters. -/
def stationaryMesh (s : IdleLaw.Setting) (I : Finset ModeIndex)
    (low high x₀ rate ε C A partner : ℝ)
    (h : Driven.completeLines I ∧ 0 < low ∧ low < high ∧ x₀ ∈ Ioo 0 (1/2) ∧
      rate ∈ Ioo 0 (4 * Real.pi) ∧ ε ∈ Ioo 0 (1/4) ∧ 1 < C ∧ 8 * Real.pi + 2 < A ∧
      0 < partner ∧ partner ≤ C * r s.1 ^ (2/5 : ℝ)) : Mesh s where
  list := I
  low := low
  high := high
  x₀ := x₀
  rate := rate
  ε := ε
  C := C
  A := A
  partner := partner
  allowed := h
  port := portProfile ε
  profile := ⟨fun n => receiptPacketProfile_smooth _ _ _ n,
    portProfile_even h.2.2.2.2.2.1.1, portProfile_tsupport h.2.2.2.2.2.1.1,
    portProfile_sq_sum h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2⟩

end QG.Scalar.Microscopic

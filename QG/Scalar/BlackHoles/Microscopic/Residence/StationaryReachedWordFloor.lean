import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

/-! Lower frequency bounds on the actual emitted words of the prescribed
ordinary and terminal vacuum columns. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic

open private floor_price from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {g : Gates F d}

/-- Every occupied bin of a positive ordinary vacuum transition has a
uniform inverse-mass floor. Main lists use the prescribed band edge,
and the low lists use their rounded scaled-frequency estimate. -/
theorem stationaryTransition_ordinary_floor (hR : 0 < s.2.1)
    (hL : 10 * Real.pi ≤ length₂ s) {a x₀ : ℝ}
    (ha : a ≤ d.low) (hx : 0 < x₀) (hx' : x₀ ≤ d.x₀)
    {m : ℕ} {ν : IdleLaw.Word} (hm : main d m ∨ lowRange d m)
    (hν : 0 < transition g m ν) {i : Bin} (hi : i ∈ ν.support) :
    min (x₀ * a) (1 / 20) / (2 * s.2.1) ≤ IdleLaw.mass s i.2 := by
  have hL' : 0 < length₂ s := (by positivity : 0 < 10 * Real.pi).trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL')
  have hM : IdleLaw.mass s m ≤ 2 * s.2.1 := by
    rcases hm with hm | hm
    · exact hm.2
    · exact hm.2.le.trans (mul_le_mul_of_nonneg_right
        (d.allowed.2.2.2.1.2.le.trans (by norm_num)) hR.le)
  have hf := stationaryList_scaledFrequency_ge g.slots hR hL ha hx hx' i
    ((stationaryTransition_ordinary hm hν).2 hi)
  exact (div_le_iff₀ (by positivity)).mpr (hf.trans (by
    rw [mul_comm (IdleLaw.mass s i.2)]
    exact mul_le_mul_of_nonneg_right hM (mul_nonneg (Nat.cast_nonneg _) hs.le)))

/-- The lower member of each terminal pair carries at least two fifths
of the lower adjacent pair sum. The same floor holds for the upper member. -/
theorem stationaryTerminal_word_floor (hs : 0 < spacing s)
    {m : ℕ} {ν : IdleLaw.Word} (hν : terminal d m ν)
    {i : Bin} (hi : i ∈ ν.support) :
    (2 / 5 : ℝ) * IdleLaw.mass s (m / (terminalSize d / 2)) ≤ IdleLaw.mass s i.2 := by
  obtain ⟨_, a, b, hpairs, rfl⟩ := hν
  let n := terminalSize d / 2
  by_cases hq : m / n = 0
  · change (2 / 5 : ℝ) * IdleLaw.mass s (m / n) ≤ IdleLaw.mass s i.2
    rw [hq]
    simp only [IdleLaw.mass, Nat.cast_zero, zero_mul, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hs.le
  have hq' : 0 < ((m / n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hp (j : Fin n) : ((m / n : ℕ) : ℝ) ≤ (a j : ℝ) + b j := by
    have h := (hpairs j).1.1
    rw [floor_price, Int.cast_natCast] at h
    exact_mod_cast h
  have hsum (j : Fin n) : 0 < ((a j + b j : ℕ) : ℝ) := by
    push_cast
    exact hq'.trans_le (hp j)
  have hmA (j : Fin n) : (2 / 5 : ℝ) * (m / n : ℕ) ≤ (a j : ℝ) := by
    have h := (le_div_iff₀ (hsum j)).mp (hpairs j).2.1
    push_cast at h
    linarith [hp j]
  have hmB (j : Fin n) : (2 / 5 : ℝ) * (m / n : ℕ) ≤ (b j : ℝ) := by
    have h := (div_le_iff₀ (hsum j)).mp (hpairs j).2.2
    push_cast at h
    linarith [hp j]
  have hsum' : ∑ j : Fin n, (Finsupp.single (monopole, a j) 1 +
      Finsupp.single (monopole, b j) 1 : IdleLaw.Word) i ≠ 0 := by
    simpa only [Finsupp.finsetSum_apply] using (Finsupp.mem_support_iff.mp hi)
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum'
  have hj' : i = (monopole, a j) ∨ i = (monopole, b j) := by
    by_contra! hn
    exact hj (by simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hn.1, Finsupp.single_eq_of_ne hn.2])
  have hb : (2 / 5 : ℝ) * (m / n : ℕ) ≤ (i.2 : ℝ) := by
    rcases hj' with rfl | rfl
    · exact hmA j
    · exact hmB j
  simpa only [IdleLaw.mass, mul_assoc] using mul_le_mul_of_nonneg_right hb hs.le

/-- The canonical terminal pair fit gives an order-one floor, uniform in
the terminal level and every occupied line of a fitted word. -/
theorem stationaryTerminal_canonical_floor (G : StationaryContactData d)
    {K : ℝ} (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K) (ht : 1 ≤ Real.log s.2.1)
    {m : ℕ} (hm : boundary d m) {ν : IdleLaw.Word} (hν : terminal d m ν)
    {i : Bin} (hi : i ∈ ν.support) :
    (9 / 50 : ℝ) / K ≤ IdleLaw.mass s i.2 := by
  let t := Real.log s.2.1
  let n := terminalSize d / 2
  let q := m / n
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hn : (n : ℝ) ≤ K * t := by
    have hn' : n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ := by simp [n, t, terminalSize]
    rw [hn']
    refine (Nat.ceil_lt_add_one (show 0 ≤ d.A * d.C ^ 2 * t / 2 by positivity)).le.trans ?_
    calc
      d.A * d.C ^ 2 * t / 2 + 1 ≤ d.A * d.C ^ 2 * t / 2 + t := by gcongr
      _ = (1 + d.A * d.C ^ 2 / 2) * t := by ring
      _ ≤ K * t := mul_le_mul_of_nonneg_right hK ht₀.le
  have hn₀ : 0 < n := (G.terminal_fit m hm).1
  have hq₀ : 0 < q := (by decide : 0 < 60).trans_le (G.terminal_fit m hm).2.1
  have hmq : m ≤ 2 * n * q := by
    have he : q * n + m % n = m := by simpa only [q, Nat.mul_comm] using Nat.div_add_mod m n
    have hnq : n ≤ q * n := calc
      n = 1 * n := (Nat.one_mul n).symm
      _ ≤ q * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hq₀)
    have hrem := Nat.mod_lt m hn₀
    calc
      m = q * n + m % n := he.symm
      _ ≤ q * n + n := by omega
      _ ≤ q * n + q * n := Nat.add_le_add_left hnq _
      _ = 2 * n * q := by ring
  have hmin : (9/10 : ℝ) * t ≤ IdleLaw.mass s m := by
    have h := hm.1
    change (0.9 : ℝ) * d.C * Real.sqrt (t ^ 2) ≤ IdleLaw.mass s m at h
    rw [Real.sqrt_sq ht₀.le] at h
    calc
      (9/10 : ℝ) * t ≤ (9/10 : ℝ) * d.C * t := by
        have hc := d.allowed.2.2.2.2.2.2.1.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 9/10)) ht₀.le
      _ ≤ _ := by convert h using 1; ring
  have hM : IdleLaw.mass s m ≤ 2 * (n : ℝ) * IdleLaw.mass s q := by
    have hcast : (m : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) := by exact_mod_cast hmq
    unfold IdleLaw.mass
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcast G.spacing_pos.le
  have hq : (9/10 : ℝ) / (2*K) ≤ IdleLaw.mass s q := by
    have hqnonneg : 0 ≤ IdleLaw.mass s q := mul_nonneg (Nat.cast_nonneg _) G.spacing_pos.le
    have hh : (9/10 : ℝ) * t ≤ (2*K * IdleLaw.mass s q) * t := calc
      _ ≤ IdleLaw.mass s m := hmin
      _ ≤ 2 * (n : ℝ) * IdleLaw.mass s q := hM
      _ ≤ 2 * (K*t) * IdleLaw.mass s q := by gcongr
      _ = _ := by ring
    exact (div_le_iff₀ (by positivity)).mpr (by
      simpa only [mul_comm (IdleLaw.mass s q)] using le_of_mul_le_mul_right hh ht₀)
  calc
    (9 / 50 : ℝ) / K = (2 / 5 : ℝ) * ((9 / 10 : ℝ) / (2 * K)) := by ring
    _ ≤ (2 / 5 : ℝ) * IdleLaw.mass s q := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ IdleLaw.mass s i.2 := stationaryTerminal_word_floor G.spacing_pos hν hi

end QG.Scalar.Microscopic

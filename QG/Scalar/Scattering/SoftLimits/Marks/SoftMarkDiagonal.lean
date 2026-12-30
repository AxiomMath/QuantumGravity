import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCut
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkMass
import QG.Scalar.Scattering.DatedPackets.DatedLowerRemainder
import QG.Scalar.Scattering.Clustering.FastConversionSplice

/-! On the two sharp diagonal channels the single inserted derivative
has twelve budget powers. The opposite floors force the small invariant
mass before the odd angular bands are summed. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical ActiveBands
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private floor_wave from QG.Scalar.Scattering.DatedPackets.DatedLegFloor

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {p : Packets x} {A : CollisionData}
    {d : ActiveBands.Data} {ϑ : LogMass.Cutoff} {B : ℝ} {a : ℕ → ℝ}

private theorem softMark_floor_free_zero (hF : x.F = S.fock c.hbar) {R : ℝ} {u : x.H.E}
    (hu : datedLegFloor S R u = 0) (t : ℝ) :
    datedLegFloor S R (x.F.free t u) = 0 := by
  rw [hF]
  apply S.ext
  intro m
  filter_upwards [free_wave S c.hbar t m u, floor_wave S R m u,
    floor_wave S R m ((S.fock c.hbar).free t u), Fields.wave_zero S m] with k hf hk hw hz
  rw [hu,hz,Pi.zero_apply] at hk
  rw [hw,hz,Pi.zero_apply,hf]
  split
  · rename_i h
    rw [ite_eq_left h] at hk
    rw [← hk,smul_zero]
  · rfl

private theorem softMark_mass_window (c : Constants) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), let b := datedBudget a
      (Real.exp 1)^2 * (4 * (c.hbar * a^4 * b^5)) ≤ (b^8)^2 := by
  let K := (Real.exp 1)^2 * 4 * c.hbar
  have hK : 0 < K := by dsimp [K]; positivity [c.quantum]
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT (inv_pos.mpr hK)] with a ha hs b
  have ha₀ := ha.1
  have hb : 0 ≤ b := Real.rpow_nonneg ha₀.le _
  have he : a^3 ≤ b^11 := by
    rw [show b = a ^ (19/100:ℝ) from rfl, ← Real.rpow_mul_natCast ha₀.le,
      ← Real.rpow_natCast a 3]
    exact Real.rpow_le_rpow_of_exponent_ge ha₀ ha.2 (by norm_num)
  have hsmall : K*a ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs.2 hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  calc
    _ = K*a*(a^3*b^5) := by dsimp only [K]; ring
    _ ≤ a^3*b^5 := mul_le_of_le_one_left (by positivity) hsmall
    _ ≤ b^11*b^5 := mul_le_mul_of_nonneg_right he (pow_nonneg hb _)
    _ = _ := by ring

/-- The count-two and count-three estimates are uniform in the
free origin, sharp columns and dilation on a common tail. -/
theorem softMark_diagonal (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ C ≥ (0:ℝ), ∀ᶠ l in atTop, ∀ (n : ℕ), n ≤ 1 → ∀ {u v : x.H.E},
      boundedEnergy x (datedBudget (a l)^5) u → boundedEnergy x (datedBudget (a l)^5) v →
      x.F.number.P {((2+n : ℕ) : ℝ)} u = u → x.F.number.P {((2+n : ℕ) : ℝ)} v = v →
      datedLegFloor S (a l ^ 4) u = u → datedLegFloor S (a l ^ 4) v = 0 →
      FastFlowSmallPair L.insert (C*datedBudget (a l)^12*‖u‖*‖v‖) u v := by
  obtain ⟨η,hη,K,hK,hprice⟩ := softMark_mass_price p d A ϑ
  obtain ⟨ε,hε,H,hH,hsplice⟩ := fastConversion_splice L hp h
  let w (k : ℕ) : ℝ := 1/((k:ℝ)+1)^2
  have hw : Summable w := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [w, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  have hw₀ : 0 ≤ ∑' k, w k := tsum_nonneg fun k => by dsimp [w]; positivity
  refine ⟨H+K*(∑' k, w k),by positivity,?_⟩
  filter_upwards [datedBudget_window ha c (lt_min hη hε),ha.eventually (softMark_mass_window c)]
    with l hb hm n hn u v hu hv hnu hnv hfu hfv t y hy
  let b := datedBudget (a l)
  obtain ⟨hb₀,hb₁,hbe,_⟩ := hb
  obtain ⟨hbη,hbε⟩ := le_min_iff.mp hbe
  let U := x.F.free t u
  let V := x.F.free t v
  have hU := lowerClock_free_boundedEnergy t hu
  have hV := lowerClock_free_boundedEnergy t hv
  let f (k : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (width d (2*k+1))) (block d A c (2*k+1) 2 2)) n U V
  let cost := K*b^12*‖U‖*‖V‖
  have hbound (k : ℕ) : ‖f k‖ ≤ cost * w k := by
    dsimp only [f]
    rw [softMark_mass_cut p ϑ (width_bounds d _) n _ hF (by positivity : 0 ≤ (a l)^4) (pow_nonneg hb₀.le 5) (pow_nonneg hb₀.le 8) hm hV
      (datedLegFloor_free hF hfu t) (softMark_floor_free_zero hF hfv t)]
    refine (hprice hb₀ hb₁ hbη k n hn hU hV).trans_eq ?_
    dsimp only [cost,w,b]
    ring
  have hmajor := hw.hasSum.mul_left cost
  have hsum := (Summable.of_norm_bounded hmajor.summable hbound).hasSum
  have hnorm := hsum.norm_le_of_bounded hmajor hbound
  have he := hsplice (pow_pos hb₀ 5) hbε n hn hU hV (fastSharp_free hnu t)
    (fastSharp_free hnv t) y hy _ hsum
  have hpow : (b^5)^3 ≤ b^12 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hb₀.le hb₁ (by decide)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he hnorm).trans ?_)
  calc
    _ ≤ H*b^12*‖U‖*‖V‖ + cost*(∑' k, w k) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hH) (norm_nonneg _)) (norm_nonneg _)) le_rfl
    _ = _ := by dsimp only [cost,U,V,b]; rw [free_norm,free_norm]; ring

end QG.Scalar.Scattering

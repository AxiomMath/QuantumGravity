import QG.Scalar.Scattering.LateTime.Groups.LateDegreePrice
import QG.Scalar.Scattering.LowerClock.LateHighBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialAdjustedLocal

/-! Only high ordinary degrees can reach a test above the enlarged
occupation cut. Pay for this tail at the input energy, even if the
original physical gate is much larger. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass Fields

open private rareReturn_band_sum_fixedCount rareReturn_cut_preservesCount
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialBandRate
open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {d : Data} {ϑ : Cutoff} {B : ℝ}

private theorem late_ordinary_tail (d : Data) (ϑ : Cutoff)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hprice : LateOrdinaryRows p A) (N k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹) →
      ∀ (M : ℕ) (u v : x.H.E), finiteCount x N u →
        x.F.number.P (Iic ((N+(k+2):ℕ):ℝ)) v = 0 →
        ‖LowerClock.band p A ϑ d 0 M (LowerClock.cut x B M u) (LowerClock.cut x B M v)‖ ≤
          C * B^k * ‖u‖ * ‖v‖ := by
  let F (r : ℕ) := Real.exp (-(r : ℝ))
  let W (n : ℕ) := (2:ℝ)^n * (Fintype.card (Spins n) : ℝ)
  let C := c.vertex^k * occupationRadialBound ϑ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity [vertex_pos c,occupationRadialBound_nonneg ϑ]
  let Q := (∑' r, F r) * (∑' s, F s) * ∑ n ∈ Finset.range (N+1), W n
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact mul_nonneg (mul_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _)
      (tsum_nonneg fun _ => Real.exp_nonneg _)) (Finset.sum_nonneg fun _ _ => by
        dsimp only [W]; positivity)
  refine ⟨Q*C, mul_nonneg hQ hC, ?_⟩
  intro B hB M u v hu hv
  let U := LowerClock.cut x B M u
  let V := LowerClock.cut x B M v
  let L := C * B^k * ‖U‖ * ‖V‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hB.1]
  have hsmall : c.vertex * B ≤ 1 := by
    have h := hB.2.trans_le (min_le_right _ _)
    rw [← one_div] at h
    exact (mul_comm _ _).trans_le ((lt_div_iff₀ (vertex_pos c)).mp h).le
  refine (rareReturn_band_sum_fixedCount p d A ϑ hA hS hrows hB 0 M N u v hu F W
    (fun _ => Real.exp_nonneg _) (fun _ => by dsimp only [W]; positivity)
    Real.summable_exp_neg_nat hL ?_).trans ?_
  swap
  · calc
      _ = Q * C * B^k * ‖U‖ * ‖V‖ := by dsimp only [L,Q]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (lowerClock_cut_contract B M u)
        (by positivity [hB.1])) (lowerClock_cut_contract B M v) (norm_nonneg _)
        (by positivity [hB.1])
  intro r s n hr hs
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  dsimp only
  have hpos : 0 ≤ F (2+a) * F (2+b) * W n * L := by dsimp only [F,W]; positivity
  by_cases hi : N < 2+a+n
  · have hz := (finiteCount_iff N U).mp (rareReturn_cut_preservesCount B M hu) (2+a+n) hi
    rw [lowerClock_lifted_zero_left p hr hs ϑ (w := some (width d 0))
      (width_bounds d 0) (ActiveBands.block d A c 0 (2+a) (2+b)) n U V hz (lowerClock_ordinarySections p A hrows ϑ a b n M hB.1 u v),
      norm_zero]
    exact hpos
  by_cases ho : 2+b+n ≤ N+(k+2)
  · have hz : x.F.wave (2+b+n) V =ᵐ[volume] 0 := late_high_wave hv _ ho
    rw [lowerClock_band_lift_zero_right p A ϑ d 0 hr hs n U V hz
      (lowerClock_ordinarySections p A hrows ϑ b a n M hB.1 v u),norm_zero]
    exact hpos
  exact late_degree_price d ϑ n M k hprice (by omega) (by omega) hB.1 hsmall u v

/-- The adjusted derivative on any finite input count has an arbitrary
power gain against the entire upper occupation tail of a core test. -/
theorem late_high_tail (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hprice : LateOrdinaryRows p A) (N k : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ u : collisionCoreSubmodule x, boundedEnergy x h u → finiteCount x N u →
        ∀ v : collisionCoreSubmodule x, x.F.number.P (Iic ((N+(k+2):ℕ):ℝ)) v = 0 →
          ‖⟪(v:x.H.E), G.op u⟫_ℂ‖ ≤ C * h^k * ‖(u:x.H.E)‖ * ‖(v:x.H.E)‖ := by
  obtain ⟨C,hC,htail⟩ := late_ordinary_tail d ϑ hA hS hrows hprice N k
  obtain ⟨E,hE,hexists⟩ := exists_lowerClockGatedOperator p A ϑ d hA hS hrows
  let r := 2 * Real.exp 1
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨min E B / r,div_pos (lt_min hE G.energy.1) hr,C*r^k,by positivity,?_⟩
  intro h hh u hE₀ hu v hv
  let b := r*h
  have hb : b ≤ min E B := by simpa only [b,mul_comm r h] using (le_div_iff₀ hr).mp hh.2
  have hlt : Real.exp 1 * h < b := by
    dsimp only [b,r]
    linarith [mul_pos (Real.exp_pos (1 : ℝ)) hh.1]
  obtain ⟨H⟩ := hexists b ⟨mul_pos hr hh.1,hb.trans (min_le_left _ _)⟩
  rw [rareReturn_adjusted_eq_lowerThreshold G H hh.1.le
    (hlt.trans_le (hb.trans (min_le_right _ _))) hlt u hE₀]
  let M := max N v.property.choose
  have hu' : finiteCount x M u := finiteCount_mono (le_max_left _ _) hu
  have hv' : finiteCount x M v :=
    finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
  rw [← (H.entry M u v hu' hv').tsum_eq,tsum_eq_single 0]
  · exact (htail H.energy M u v hu hv).trans_eq (by unfold b; rw [mul_pow]; ring)
  intro j hj
  exact late_high_band p d A ϑ hA hS hrows H.energy (by omega) M hu hv j hj

end QG.Scalar.Scattering

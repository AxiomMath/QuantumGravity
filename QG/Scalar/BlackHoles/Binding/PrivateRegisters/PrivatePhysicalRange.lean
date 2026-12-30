import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateKineticInput
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateParityShell
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingPrice
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDoubleMarker
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStage

/-! The large subspace before the common digit compression. The chart,
residual, parity and whole-configuration error all refer to the original
physical Bose wave with its two possible marker layouts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Binding.PrivatePhysicalRange

open QG.Canonical.BindingRanges (scale)
open QG.Canonical.MovingProduct (Cell)
open PressureFillingOccupationLocalization (test)
open PrivateStage (loss cost)
open PrivateDoubleMarker (Marked)

variable {radius : Radius} {c : Constants} (x : Realized c)
    (p : Body.Calibration radius) {C τ r : ℝ} {k : ℕ}

/-- The calibration constant is common to all stages. -/
def Price (C τ : ℝ) (a : Cell) : Prop :=
  ∀ D : ℝ, 0 ≤ D → |D - MovingFilling.target p a| ≤ a.scale ^ (-1+2*τ : ℝ) →
    |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5/3+2*τ : ℝ) ∧
    Body.charge p true (a.scale * D) ∈ Icc 0 (4*a.scale)

theorem common_price (hτ : τ ≤ 1/2048) :
    ∃ C : ℝ, 3 ≤ C ∧ ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex → Price p C τ a := by
  obtain ⟨C, _, first, h⟩ := PrivateMovingPrice.uniform_price p hτ
  refine ⟨max 3 C,le_max_left _ _,first,?_⟩
  intro a ha D hD hw
  obtain ⟨he,hb⟩ := h a ha D hD hw
  have hs : 0 ≤ a.scale := pow_nonneg (Nat.cast_nonneg _) _
  exact ⟨he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs _)), hb⟩

/-- Retain the literal length in the undilated physical position read. -/
structure Chart (c : Constants) (a : Cell) where
  n : ℕ
  l : ℕ
  ℓ : ℝ
  pos : 0 < ℓ
  lengths : 1/2*a.scale*c.length ≤ ℓ ∧ ℓ ≤ a.scale*c.length
  degree : (n : ℝ) ≤ a.scale^3
  secondary : l ≤ 3

def Localized (C τ r : ℝ) (k : ℕ) {a : Cell} (A : Chart c a) (v : x.H.E) : Prop :=
  Marked x p a C τ A.n A.l v ∧
    ‖test x A.pos r (A.n+A.l+3) v‖ ≤ 1/a.scale^k * ‖v‖

/-- The source for a moving digit, with the log rank kept before any
compression against the moments and the physical energy mesh. -/
structure Source (C τ r : ℝ) (k : ℕ) (a : Cell) where
  chart : Chart c a
  space : Submodule ℂ x.H.E
  finite : FiniteDimensional ℂ space
  rank : (4*Real.pi - 3*loss k) * a.scale^2 ≤ Real.log (Module.finrank ℂ space : ℝ)
  fit : cost k a.scaleIndex < Module.finrank ℂ space
  read : ∀ v ∈ space, Localized x p C τ r k chart v

private theorem rank_after {m D D' : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hsize : Real.log 2 / loss k ≤ (scale m)^2)
    (hD : (4*Real.pi - 2*loss k) * (scale m)^2 ≤ Real.log D)
    (hD' : D ≤ 2*D') :
    (4*Real.pi - 3*loss k) * (scale m)^2 ≤ Real.log D' := by
  have hs : 0 < scale m := pow_pos (Nat.cast_pos.mpr hm) _
  have hd : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.log_zero] at hD
    exact (mul_pos (PrivateStage.rate_pos hk) (sq_pos_of_pos hs)).not_ge hD
  have hd' : 0 < D' := by omega
  have hcomp : Real.log D ≤ Real.log 2 + Real.log D' := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    exact Real.log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hD')
  linarith only [hD,hcomp,(div_le_iff₀ (PrivateStage.loss_pos hk)).mp hsize]

private theorem tail_rate {a D : ℝ} (ha : 0 < a) (h : 3*D*(D+6)^4 ≤ a) (k : ℕ) :
    3*D*(D+6)^4/a^(k+1) ≤ 1/a^k := by
  calc
    _ ≤ a / a^(k+1) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 1400000 in
/-- At a fixed stage the same collar and scale threshold work for
every nonempty momentum cell and both orientations. -/
theorem eventually_source (hk : 0 < k) (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 3 ≤ C)
    {start : ℕ} (hprice : ∀ a : Cell, start ≤ a.scaleIndex → Price p C τ a) :
    ∃ r : ℝ, 0 < r ∧ r < dagger radius.b ∧ ∃ first : ℕ, ∀ a : Cell,
      first ≤ a.scaleIndex → Nonempty (Source x p C τ r k a) := by
  obtain ⟨b,r,hb,hbr,hr,hRate⟩ := PrivateStage.inner_collar p hk
  have hhalf : 0 < (1/2 : ℝ) := by norm_num
  have hτ8 : τ ≤ 1/8 := hτ'.trans (by norm_num)
  obtain ⟨K,hK,i,hS⟩ := PrivateKineticInput.eventually_kinetic_input x p (C := C)
    hb hhalf (by norm_num) (PrivateStage.loss_pos hk) hτ hbr (k+1+8)
  obtain ⟨B,_,hB⟩ := PrivateMarkerRead.eventually_marker x false hτ hτ8 hhalf (hb.trans hbr) (k+1+8)
  obtain ⟨A,_,hA⟩ := PrivateMarkerRead.eventually_marker x true hτ hτ8 hhalf (hb.trans hbr) (k+1+8)
  obtain ⟨j,hbands⟩ := MovingFilling.uniform_bands p
  let D := max 1 (max (2*K) (max B A))
  have hD : 1 ≤ D := le_max_left _ _
  have hKD : 2*K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hKD' : K ≤ D := by linarith
  have hBA : max B A ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have hs2 := (tendsto_pow_atTop (n := 2) (by decide)).comp hs
  refine ⟨r,hb.trans hbr,hr,?_⟩
  suffices ∀ᶠ m : ℕ in atTop, ∀ a : Cell, a.scaleIndex = m → Nonempty (Source x p C τ r k a) by
    obtain ⟨f,hf⟩ := eventually_atTop.mp this
    exact ⟨f,fun a ha => hf a.scaleIndex ha a rfl⟩
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop start, eventually_ge_atTop i,
    eventually_ge_atTop j, hs.eventually hB, hs.eventually hA,
    hs.eventually_ge_atTop K, hs.eventually_ge_atTop (3*D*(D+6)^4),
    hs2.eventually_ge_atTop (Real.log 2 / loss k), PrivateStage.eventually_fits hk]
    with m h10 hp hi hj hB hA hsize htail hlog hfit a he
  subst m
  have hband := hbands a hj
  have ha := hband.scale
  obtain ⟨n,ℓ,hℓ,S,hfinite,hRank,hLen,hn,hInput⟩ := hS a hi (hprice a hp)
  let : FiniteDimensional ℂ S := hfinite
  have h0 : 0 ≤ K / a.scale^(k+1+8) := by positivity
  obtain ⟨e,T,hfiniteT,hST,hT⟩ := PrivateParityShell.select x S
    (PrivateMarkedLayout.base p c a C τ (n := n)) hℓ h0 hInput
  let : FiniteDimensional ℂ T := hfiniteT
  let H : Hilbert := { E := T }
  let U : Iso H x.H := T.subtypeₗᵢ
  have hU : ∀ v, PrivateDoubleMarker.Input x p a C τ e n (U v) := by
    intro v
    obtain ⟨hr,hoff,hbase,_⟩ := hT v v.property
    exact ⟨hr,hoff,hbase⟩
  have hExt : ∀ v, ‖test x hℓ r n (U v)‖ ≤ D/a.scale^(k+1+8) * ‖U v‖ := by
    intro v
    refine (hT v v.property).2.2.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hKD (by positivity)
  have hnD := hn.trans (mul_le_mul_of_nonneg_right hKD' (sq_nonneg _))
  obtain ⟨l,hl,W,hW⟩ := PrivateDoubleMarker.install x p a hband h10 hτ hτ' hC
    hB.some hA.some e U hU hℓ hLen.1 hD hnD (k+1)
    (div_le_div_of_nonneg_right ((le_max_left B A).trans hBA) (by positivity))
    (div_le_div_of_nonneg_right ((le_max_right B A).trans hBA) (by positivity)) hExt
  have hn3 : (n:ℝ) ≤ a.scale^3 := by
    refine hn.trans ((mul_le_mul_of_nonneg_right hsize (sq_nonneg _)).trans_eq ?_)
    change a.scale * a.scale^2 = _
    ring
  have hRank' : (4*Real.pi - 2*loss k) * a.scale^2 ≤ Real.log (Module.finrank ℂ S : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hRate]) (sq_nonneg _)).trans hRank
  have hrange : Module.finrank ℂ W.toLinearMap.range = Module.finrank ℂ T :=
    LinearMap.finrank_range_of_inj W.injective
  refine ⟨⟨⟨n,l,ℓ,hℓ,hLen,hn3,hl⟩, W.toLinearMap.range, inferInstance, ?_, ?_, ?_⟩⟩
  · rw [hrange]
    exact rank_after (m := a.scaleIndex) hk (by omega) hlog hRank' hST
  · rw [hrange]
    exact hfit _ _ hRank' hST
  · rintro _ ⟨v,rfl⟩
    exact ⟨(hW v).1,(hW v).2.trans (mul_le_mul_of_nonneg_right
      (tail_rate ha htail k) (norm_nonneg _))⟩


end QG.Scalar.Binding.PrivatePhysicalRange

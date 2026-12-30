import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryLift
import QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-! Sharp powers at each fixed arity in a compressed Taylor product. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private lowerClock_zeroSlot_bound from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_slotBound_of_absolute from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private scaleLogBound from QG.Scalar.Scattering.Collision.Generators.FullHardStationary

variable {c : Constants} {x : Realized c} {m l n : ℕ} {B Y : ℝ}

theorem late_zero_lift (p : Packets x) {K : KernelRS (2+m) (2+l)}
    (hK : K = 0) (hY : 0 ≤ Y) : ∃ H : LateLift p K B n, H.price ≤ Y := by
  subst K
  exact ⟨⟨0,le_rfl,fun i j => lowerClock_slotBound_of_absolute p _ _ _ _
    (lowerClock_zeroSlot_bound p m l n _ i j)⟩,hY⟩

/-- At fixed active and spectator counts no power is spent on summing
over degrees. The ordinary lift pays the full degree minus two. -/
theorem late_ordinary_sharp (p : Packets x) (A : CollisionData) (d : Data) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ q : ℕ, ∀ᶠ B in 𝓝[>] (0 : ℝ),
      ∃ H : LateLift p (block d A c 0 (2+m) (2+l)) B n,
        H.price ≤ C * (B^(2+m+l) * (1+|Real.log B|)^q) := by
  by_cases hd : 5 ≤ 2+m+(2+l)
  · obtain ⟨C,hC,h⟩ := late_ordinary_degree m l hd
    let q := (2+m+l)*(2+m+(2+l))
    let V := c.vertex
    have hV : 0 < V := vertex_pos c
    let L := V^(2+m+l) * (1+|Real.log V|)^q
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    refine ⟨C*L,mul_nonneg hC hL,q,?_⟩
    filter_upwards [Ioc_mem_nhdsGT (div_pos one_pos hV),Ioc_mem_nhdsGT
      (mul_pos (planck_pos c) (Real.exp_pos (-(((n:ℝ)+2)^2))))] with B hB hg
    have he : gateActiveCap c B n = B := min_eq_left hg.2
    have hsmall : c.vertex * B ≤ 1 := (mul_comm _ _).trans_le ((le_div_iff₀ hV).mp hB.2)
    have hr := h p A B hB.1 hsmall
    rw [show 2+m+(2+l)-2 = 2+m+l by omega] at hr
    obtain ⟨H,hH⟩ := late_ordinary_lift (p := p) (A := A) (B := B)
      d n hd (by rw [he]; exact hr)
    refine ⟨H,?_⟩
    have hcard (k : ℕ) : (1:ℝ) ≤ Fintype.card (Spins k) := by
      exact_mod_cast Fintype.card_pos (α := Spins k)
    refine (le_mul_of_one_le_left H.nonneg (one_le_mul_of_one_le_of_one_le
      (hcard (2+m)) (hcard (2+l)))).trans (hH.trans ?_)
    change C * (V*B)^(2+m+l) * (1+|Real.log (V*B)|)^q ≤ _
    rw [mul_comm V B,mul_assoc C, mul_assoc C L]
    exact mul_le_mul_of_nonneg_left (scaleLogBound hV hB.1 q (2+m+l)) hC
  · refine ⟨0,le_rfl,0,Eventually.of_forall fun _ => ?_⟩
    apply late_zero_lift p _ (by rw [zero_mul])
    funext u v i j
    simp [ActiveBands.block,ordinary,hd]

end QG.Scalar.Scattering

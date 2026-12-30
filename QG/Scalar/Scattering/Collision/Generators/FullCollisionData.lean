import QG.Scalar.Scattering.Collision.Generators.FullCollisionClosure
import QG.Scalar.Scattering.Collision.Angular.ChargeSeed

/-! Joint choice of the solved charge, separating windows and ordinary radii. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- The degree-weighted budget controls every selected part of the ordinary lift. -/
def OrdinaryBandReserve {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData) :
    Prop :=
  ∀ (S : Set ℕ) (N : ℕ) (D : ℝ) (u v : x.H.E), 0 ≤ D →
    boundedEnergy x D u → boundedEnergy x D v →
    ‖liftElement p (higherOrdinaryBlock A c S) N u v‖ ≤
      (∑' d, ordinaryDegreeBudget (c.vertex * D) 0 S d) * ‖u‖ * ‖v‖

/-- Choose the charge and ordinary radii once, before inserting the mixed
adjustment. Any prescribed smooth adjustment leaves the solved reference
equation, separated supports, differentiated ceilings and the band reserve
available on the same data. -/
theorem exists_fullCollisionData (c : Constants) (T L : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      (∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m ^ 2 / c.hbar < T) ∧
      ∀ δ : Adjustment, WindowSeparation (adjusted A δ) c ∧
        OrderedChargeEquation c (adjusted A δ) ∧
        ∀ {x : Realized c} (p : Packets x),
          Ceilings p (adjusted A δ) ∧ FullCollisionCoreBounds p (adjusted A δ) ∧
            OrdinaryBandReserve p (adjusted A δ) := by
  let L' := min L (1 / 2)
  obtain ⟨B, hsep, hχ, hμ', hcontact, hg', hbump, hzero, hratio, hbudget,
    hsmall, hmass, hcharge⟩ := exists_solved_initial_collision c T L' hT
      (lt_min hL (by norm_num)) budget hb μ contact g hμ hg
  obtain ⟨R, hanti, hpos, hR, hsep', hbounds⟩ :=
    exists_collisionData_with_integrable_ordinary_lift B c hsep budget hb
  let A := withOrdinaryCeilings B R hanti hpos
  have hcap : max (A.R 5) A.Rs < L' := (max_le_max (hR 5).1 le_rfl).trans_lt hsmall
  refine ⟨A,hχ,hμ',hcontact,hg',hbump,hzero,hratio,fun n => (hR n).1.trans_lt (hbudget n),
    hcap.trans_le (min_le_left _ _), fun m hm h => hmass m hm
      (h.trans (max_le_max (hR 5).1 le_rfl)), fun δ => ?_⟩
  have hRs : A.Rs ≤ 1 / 2 :=
    ((le_max_right (A.R 5) A.Rs).trans_lt hcap).le.trans (min_le_right _ _)
  have hcharge' : OrderedChargeEquation c A := hcharge
  refine ⟨adjusted_windows A δ c hsep', orderedChargeEquation_adjusted c A δ hcharge', ?_⟩
  intro x p
  obtain ⟨hCeil, hOrd⟩ := hbounds p
  have hreserve : OrdinaryBandReserve p A :=
    fun S N D u v hD hu hv => ((hOrd S).2 N D u v hD hu hv).2
  refine ⟨hCeil, ⟨hratio, hRs, (hOrd univ).1, ?_⟩, hreserve⟩
  intro D hD
  refine ⟨∑' d, ordinaryDegreeBudget (c.vertex * D) 0 univ d,
    tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _),
    fun N u v hu hv => hreserve univ N D u v hD hu hv⟩

end QG.Scalar.Scattering

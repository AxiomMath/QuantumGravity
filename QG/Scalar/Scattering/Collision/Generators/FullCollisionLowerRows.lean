import QG.Scalar.Scattering.Collision.Generators.FullCollisionData
import QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows

/-! The same solved and adjusted collision data support both ordinary lower inputs. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Choose the degree ceiling before the solved charge and ordinary-band
construction. The subsequent smooth adjustment preserves those radii,
so the raw lower marginals and the degree reserve hold on the same data. -/
theorem exists_fullCollisionData_with_lowerOrdinaryRows
    (c : Constants) (T L : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1)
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
            OrdinaryBandReserve p (adjusted A δ) ∧ LowerOrdinaryRows p (adjusted A δ) := by
  obtain ⟨R, _, hRpos, hRbudget, hrows⟩ := exists_lowerOrdinaryRows_ceiling budget hb
  obtain ⟨A, hχ, hμA, hcontact, hgA, hbump, hzero, hratio, hAR, hsmall, hmass, hfull⟩ :=
    exists_fullCollisionData c T L hT hL R hRpos μ contact g hμ hg
  refine ⟨A, hχ, hμA, hcontact, hgA, hbump, hzero, hratio,
    fun n => (hAR n).trans_le (hRbudget n), hsmall, hmass, fun δ => ?_⟩
  obtain ⟨hsep, hcharge, hfull⟩ := hfull δ
  refine ⟨hsep, hcharge, fun p => ?_⟩
  obtain ⟨hceil, hcore, hreserve⟩ := hfull p
  exact ⟨hceil, hcore, hreserve, hrows (adjusted A δ) (fun n => (hAR n).le) p⟩

end QG.Scalar.Scattering

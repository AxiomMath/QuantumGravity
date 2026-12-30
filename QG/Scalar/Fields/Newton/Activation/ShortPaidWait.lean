import QG.Scalar.Fields.Newton.Activation.ShortPaidCost
import QG.Scalar.Fields.Newton.Activation.ShortPaidPhase
import QG.Scalar.Laboratory.Paths.PathMomentumValue

/-! The signed perturbation, four column comparisons and all meter bills
for one physical reset, chosen before the errors and the wait. -/

noncomputable section

open Filter
open scoped Topology ENNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition Witness QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Use the affine Newton opening for the coherent core, and the same
fitted values for the four perturbed residuals. The time in each reading
is the literal signed delay, including the perturbation. -/
theorem short_paid_wait {c : Constants} {x : Realized c} {f : Factors x} (hf : Assigned x f)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hs : x.F = S.fock c.hbar)
    (kicks : NewtonKicks w e) (upper : PathUpperCore x) (value : MomentumValue w S) (l : Layout) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a : ℝ → Path → ℝ,
      (∀ i, Tendsto (fun L => a L i) atTop (𝓝 (energy x l r i))) ∧
      ∀ R : Reset l r c, ∃ P : PathPaidReset w R,
        Canonical.Gate.GateLimit w R ∧
        ∀ (sizes : ℕ → ℝ) (h : ℕ → Path → Test) (b : ℕ → ℝ),
        ErrorClass sizes h b → ∀ T > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
          let L := sizes n
          let s := P.stored L p
          Canonical.Gate.PrefixCost s (h n) C ∧
          ∀ τ : ℝ, |τ| ≤ T →
            let t := τ / L + b n
            let σ := τ + L * b n
            Canonical.Paths.readingCost s (h n) t C ∧
            ∀ i : Path,
              let U := pathResetLoadChart S w l r L i
              let ρ := inFrame ((load w l r L (h n) i).trans U.symm) (P.stock L p)
              (inFrame x.J.symm (inFrame ((load w l r L (h n) i).trans (x.wait t))
                (P.stock L p))).mean x.F.energy ≤ ENNReal.ofReal (C * L) ∧
              ∑' j, ENNReal.ofReal
                (‖pathResetComovingWait S w l r L i σ (ρ.vec j) -
                  forward c.hbar σ (a L i) • ρ.vec j‖^2) ≤
                ENNReal.ofReal (((T+1) / c.hbar)^2 / L) := by
  obtain ⟨C₀,hC,form⟩ := upper.form
  filter_upwards [value.paths l,eventually_pathReset_opening_small e l,
    path_delta_eventually_neg x l c.gravity (path_cross_pos l) (path_delta_quartic_expansion x l)]
    with r hv hSmall hneg
  obtain ⟨a,centres,phase⟩ := short_paid_phase hf S A B hx hs hv
  refine ⟨a,centres,?_⟩
  intro R
  let P := pathPaidReset hf w R S A B hx hs hC form
  have loaded := P.loadedRms_of_openingGraph S A B hx hv.openingGraph
    (P.blankMoments_of_assigned hf S A B hx hs)
  have gate := P.gateLimit hf e kicks S A B hx hs hC form hneg.ne hSmall
    (P.waitPrice_of_loadedRms (ho.inverse (1/2) (by norm_num)) loaded)
  refine ⟨P,gate,?_⟩
  intro sizes h b herr T hT
  obtain ⟨C,hC',cost⟩ := short_paid_cost hf ho S A B hx hs upper hv.openingGraph P herr hT
  have delay : Tendsto (fun n => |sizes n * b n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp herr.2.1
  refine ⟨C,hC',?_⟩
  filter_upwards [cost,phase P sizes h b herr T hT,delay.eventually_lt_const zero_lt_one]
    with n budget control hb p L s
  refine ⟨(budget p).1,?_⟩
  intro τ hτ t σ
  have hL : 0 < L := by linarith only [p]
  have hσ : |σ| ≤ T+1 := (abs_add_le ..).trans (add_le_add hτ hb.le)
  have paid := (budget p).2 σ hσ
  have date : σ / sizes n = t := by
    change (τ + L * b n) / L = τ / L + b n
    rw [add_div,mul_div_cancel_left₀ _ hL.ne']
  rw [date] at paid
  exact ⟨paid.2,fun i => ⟨paid.1 i,control p i σ hσ⟩⟩

end QG.Scalar.Fields

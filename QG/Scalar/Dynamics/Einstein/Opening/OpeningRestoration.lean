import QG.Scalar.Dynamics.Einstein.Opening.OpeningRanges
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

/-! `sp:II:dy:hits` and `sp:II:relative`. To pass from the profiled arcs to the installed
word it suffices to restore the two meeting rows on the single sheared vacuum, in ordinary
norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- The remaining physical comparison, before the occupied factors. -/
def OpeningRestoration (V : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label},
    Tendsto L atTop atTop → (∀ n, 0 < L n) → Tendsto b atTop (𝓝 0) →
    ∀ ρ > (0:ℝ), (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧
      openingRadius W ρ (L n) < b n) →
    ∃ j : ℕ → ℕ, ∀ᶠ n in atTop,
      (L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) ∧
      ‖turnLaunch c V (L n) (b n • u n) -
        turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n)‖ ≤ L n ^ (-7/8:ℝ)

theorem opening_outer_of_restoration {V : Unitary completedHilbert completedHilbert}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hV : OpeningRestoration Y V) :
    OpeningOuter c V W := by
  intro m z L b u hL hp hb ρ hρ hu
  obtain ⟨j,hj⟩ := hV z hL hp hb ρ hρ hu
  have hr (n : ℕ) := (hu n).2.2
  have hUnit (n : ℕ) := And.intro (hu n).1
    (And.intro (hu n).2.1 ((opening_radius_pos W hρ (L n)).trans (hr n)))
  obtain ⟨_,g,_,_,hx,hRot,hT⟩ :=
    opening_raw_transfer Y hF hPay hδ ha z hL hp hb hUnit hρ hr (hj.mono fun _ h => h.1)
  obtain ⟨v,hCol,_,hErr⟩ :=
    opening_transfer_column hT z hL hb (fun n => ⟨(hu n).1,(hu n).2.1⟩)
  obtain ⟨B,hB,hGraph⟩ := hCol.price hL 16
  obtain ⟨K,_,hSize⟩ := hx.size 3
  obtain ⟨H,_,hWeight⟩ := hx.size 17
  intro σ _ τ hτ
  have hSmall := (hb.const_mul (Real.sqrt c.hbar * K)).eventually_lt_const
    (show Real.sqrt c.hbar * K * 0 < τ by rwa [mul_zero])
  have hOne := (hb.const_mul H).eventually_lt_const
    (show H * 0 < 1 by rw [mul_zero]; exact zero_lt_one)
  refine ⟨fun _ => 1,?_,?_⟩
  · intro ε hε
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [zero_add,abs_one]
    exact Real.one_le_rpow hn hε.le
  filter_upwards [hj,hErr,hGraph,hB (1/8) (by norm_num),hSize,hSmall,hWeight,hOne,
    hRot.close z hb hUnit 0 τ hτ,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/40)).comp hL).eventually_ge_atTop 2]
    with n hjn herr hg hPrice hs ht hw ho hn hTwo _
  obtain ⟨q,hq,hqN⟩ := hg.2
  refine ⟨g n 1,hx.valid n,hx.weighted n,hw.trans ho.le,?_,?_,v n,
    ⟨q,hq,hqN.trans ((le_abs_self _).trans (by simpa only [zero_add] using hPrice))⟩,?_⟩
  · exact (newton_energy_label c 2 (hx.valid n) (hx.weighted n 3)).2.trans
      ((mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans
        (by rw [← mul_assoc]; exact ht.le))
  · rwa [← xNorm_zero_eq_normAmp]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hjn.2 herr).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (hp n).le _)).trans_eq
      (by rw [Function.comp_apply,← Real.rpow_add (hp n)]; norm_num)

end QG.Scalar.Dynamics.Einstein

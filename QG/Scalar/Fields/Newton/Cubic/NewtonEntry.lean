import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Fields.Newton.Cubic.NewtonPreparedEnergy
import QG.Scalar.Fields.Newton.Cubic.ShortPathOpening
import QG.Scalar.Laboratory.Paths.PathKickCore

/-! The applied opening of Volume II on the common Newton and path inputs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The order-zero consequence of `sp:II:pre-expansion`, in free coordinates. The
finite-scale scalar is shared by all incident vectors. The input order is fixed on each
compact positive part before η and L. -/
def NewtonPreparedEntry (F : Factors x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) : Prop :=
  ∀ (z a : Label) (K : Set ℝ), IsCompact K →
    (∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
      xNorm 6 (energyData c (z + u • a)) < e.small) →
    ∀ b > (0 : ℝ), (∀ u ∈ K, x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small)) →
    ∃ m : ℕ, ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ K,
      let Q := newtonPrepared F A S B L (z + u • a)
      ∃ d : ℝ, |d - x.Q.cutoff.chart.energy (z + u • a)| ≤ η ∧
        ∀ v y, Graph ((S.jointEnergy c.hbar 1).power m) v y →
          ∃ r, Graph x.F.energy.operator (Q v) (L • Q r + (L^2*d) • Q v) ∧
            ‖r‖ ≤ L^(1/8 : ℝ) * ‖y‖

/-- The compact applied estimate gives the vacuum part of the Newton
opening with arbitrary relative accuracy. -/
theorem NewtonPreparedEntry.opening {F : Factors x} {e : Canonical.Background x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (h : NewtonPreparedEntry F e A S B) (hF : Assigned x F)
    (hx : x.θ.boundary = A.boundary S B) : NewtonPositiveOpening F e A S B := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  intro z a K hK hChart b hb hE η hη
  obtain ⟨m,hm⟩ := h z a K hK hChart b hb hE
  filter_upwards [hm η hη, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (7/8:ℝ))).eventually_lt_const hη]
    with L hStep hL hSmall u hu
  obtain ⟨d,hd,hApply⟩ := hStep u hu
  obtain ⟨r,hr,hrN⟩ := hApply _ _ (relativeEntry_vacuum_joint_graph S c.hbar m)
  refine ⟨d,r,hd,(newton_prepared_energy_graph hF A S B hFree hL _ _ _ _).mpr hr, ?_⟩
  rw [S.vac_norm, mul_one] at hrN
  refine hrN.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hSmall.le hL.le))
  rw [show (1/8:ℝ) = 1 + -(7/8) by norm_num, Real.rpow_add hL, Real.rpow_one]

/-- On each of the four nonzero loads the very same estimate supplies the centred graph on
arbitrary perturbed residuals at one higher order. -/
theorem NewtonPreparedEntry.path {F : Factors x} {e : Canonical.Background x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (h : NewtonPreparedEntry F e A S B) (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J) (l : Layout) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, QG.Scalar.Laboratory.PathOpeningGraph w S l r := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  filter_upwards [QG.Scalar.Laboratory.eventually_pathReset_opening_small e l, self_mem_nhdsWithin] with r hSmall hr
  apply short_path_opening_graph hF ho w e S A B hx hp hl l r (fun i => (hSmall i).2)
  intro i
  let z := jointLoad l r i
  have hChart : ∀ u ∈ ({0} : Set ℝ), smallData x.Q.cutoff.chart.radius (z + u • (0 : Label)) ∧
      xNorm 6 (energyData c (z + u • (0 : Label))) < e.small := fun u _ => by
    simpa only [smul_zero, add_zero] using hSmall i
  obtain ⟨b,hb,hE⟩ := newton_opening_chart_bounds e z 0 isCompact_singleton hChart
    (fun u _ => by simpa only [smul_zero, add_zero] using newton_joint_load_ne_zero l hr i)
  obtain ⟨m,hm⟩ := h z 0 {0} isCompact_singleton hChart b hb hE
  refine ⟨m, ?_⟩
  filter_upwards [hm 1 one_pos, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (1 + |x.Q.cutoff.chart.energy z|)] with ℓ hStep hℓ hLarge
  have h0 := hStep 0 rfl
  simp only [smul_zero, add_zero] at h0
  obtain ⟨d,hd,hApply⟩ := h0
  have hd' : |d| ≤ ℓ := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hd)).trans hLarge
  refine ⟨ℓ*d, ?_, fun v y hy => ?_⟩
  · rw [abs_mul, abs_of_pos hℓ, pow_two]
    exact mul_le_mul_of_nonneg_left hd' hℓ.le
  · obtain ⟨a,ha,haN⟩ := hApply v y hy
    refine ⟨_, (newton_prepared_energy_graph hF A S B hFree hℓ z v a d).mpr ha, ?_⟩
    rw [add_sub_cancel_right, LinearIsometryEquiv.norm_map]
    exact haN

end QG.Scalar.Fields

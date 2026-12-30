import QG.Scalar.Laboratory.Paths.PathWaitLoaded
import QG.Scalar.Laboratory.Resets.PathResetResidualMoments

/-! A single centred generator estimate on the comoving residual suffices for Theorem 7. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness
open private prefixDensity_eq from QG.Scalar.Laboratory.Paths.PathLoadPrices

variable {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    {w : Field x} {R : Reset l r c}

/-- Only the first unscaled generator on the noiseless load chart is
needed. The fitted energy centre is independent of the residual column.
The domain loss is a fixed integer, allowed to depend on the path. -/
def PathOpeningGraph (w : Field x) (S : Sectors x.H) (l : Layout) (r : ℝ) : Prop :=
  ∀ i : Path, ∃ m : ℕ, ∀ᶠ L : ℝ in atTop, ∃ a : ℝ, ∀ v y : x.H.E,
    Graph ((S.jointEnergy c.hbar 1).power m) v y →
      let u := pathResetLoadChart S w l r L i v
      ∃ z, Graph x.D.energy.operator u z ∧ ‖z - a • u‖ ≤ Real.sqrt (Real.sqrt L) * ‖y‖

/-- Joint moments on the comoving field of the original endpoint blank. -/
def PathPaidReset.blankMoments (P : PathPaidReset w R) (S : Sectors x.H) : Prop :=
  ∀ m : ℕ, ∀ α > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p : 8 < L,
    ScalarModel.moment (S.jointEnergy c.hbar 1)
      (inFrame ((S.scaling L).trans x.J).symm (P.stock L p)) (2 * (m : ℝ)) ≤
        ENNReal.ofReal (L ^ α)

private theorem rms_on_comoving_density {m : ℕ} {a L : ℝ}
    (S : Sectors x.H) (U : Unitary x.H x.H) (ρ : State x.H)
    (bound : ∀ v y : x.H.E, Graph ((S.jointEnergy c.hbar 1).power m) v y →
      ∃ z, Graph x.D.energy.operator (U v) z ∧ ‖z - a • U v‖ ≤ Real.sqrt (Real.sqrt L) * ‖y‖)
    (moment : ScalarModel.moment (S.jointEnergy c.hbar 1) ρ (2 * (m : ℝ)) ≤
      ENNReal.ofReal (L ^ (1/2 : ℝ))) :
    appliesRms (inFrame U ρ) x.D.energy.operator a (Real.sqrt L) := by
  let E := S.jointEnergy c.hbar 1
  have hm : ScalarModel.moment E ρ (2 * (m : ℝ)) < ⊤ := moment.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨y, hy, hY⟩ := Fields.moment_power_vectors (S.joint_nonnegative c.quantum zero_le_one)
    ρ (2 * (m : ℝ)) hm
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hy
  choose z hz hzn using fun j => bound _ _ (hy j)
  refine ⟨z, hz, (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hzn j) 2)).trans ?_⟩
  simp_rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg L), ENNReal.ofReal_mul (Real.sqrt_nonneg L)]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖y j‖)
    hY.summable, hY.tsum_eq, ENNReal.ofReal_toReal hm.ne]
  refine (mul_le_mul' le_rfl moment).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), pow_two]

/-- The cut graph applies to the four exact residuals of the perturbed
loads. Their squared graph norms sum before the physical charge is taken. -/
theorem PathPaidReset.loadedRms_of_openingGraph
    (P : PathPaidReset w R) (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b)
    (graph : PathOpeningGraph w S l r) (blank : P.blankMoments S) :
    P.loadedRms := by
  intro sizes h delay herr
  refine ⟨1, zero_le_one, ?_⟩
  have hpaths (i : Path) : ∀ᶠ n in atTop, ∀ p : 8 < sizes n, ∃ a : ℝ,
      appliesRms (inFrame (load w l r (sizes n) (h n) i) (P.stock (sizes n) p))
        x.D.energy.operator a (1 * Real.sqrt (sizes n)) := by
    obtain ⟨m, hm⟩ := graph i
    have residual := pathReset_residualMoments_of_blank w S A b hc l r herr
      (fun n p => P.stock (sizes n) p) m
      (fun α hα => herr.1.eventually (blank m α hα)) (1/2) (by norm_num)
    filter_upwards [herr.1.eventually hm, residual] with n hn hprice p
    obtain ⟨a, ha⟩ := hn
    let U := pathResetLoadChart S w l r (sizes n) i
    let V := load w l r (sizes n) (h n) i
    let ρ := inFrame (V.trans U.symm) (P.stock (sizes n) p)
    have hρ : inFrame U ρ = inFrame V (P.stock (sizes n) p) := by
      apply prefixDensity_eq
      funext j
      exact U.apply_symm_apply _
    refine ⟨a, ?_⟩
    rw [one_mul]
    exact hρ ▸ rms_on_comoving_density S U ρ ha (hprice p i)
  filter_upwards [Filter.eventually_all.mpr hpaths] with n hn p i
  exact hn i p

/-- Alternative input at the full signed wait when the post-wait
joint graph is available directly. Only the second moment is consumed. -/
theorem PathPaidReset.waitPrice_of_jointMoment
    (P : PathPaidReset w R) (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    (wait : ∀ sizes h d, ErrorClass sizes h d → ∀ T > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (i : Path) (σ : ℝ), |σ| ≤ T + 1 →
        let U := pathResetLoadChart S w l r (sizes n) i
        let ρ := inFrame ((load w l r (sizes n) (h n) i).trans U.symm) (P.stock (sizes n) p)
        ScalarModel.moment (S.jointEnergy c.hbar 1)
          (inFrame (pathResetComovingWait S w l r (sizes n) i σ) ρ) 2 ≤
          ENNReal.ofReal (sizes n ^ 2)) : P.waitPrice := by
  intro sizes h d herr T hT
  obtain ⟨C, hC, price⟩ := pathExport_perturbedReachedCutMean w S hs A b hc l r
  have ht : Tendsto (fun n => |sizes n * d n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp herr.2.1
  refine ⟨C, hC, ?_⟩
  filter_upwards [wait sizes h d herr T hT, ht.eventually_lt_const zero_lt_one] with n hn hd p τ hτ i
  exact price (by linarith : 1 ≤ sizes n) i (P.stock (sizes n) p) (h n) τ (d n)
    (hn p i _ ((abs_add_le ..).trans (add_le_add hτ hd.le)))

end QG.Scalar.Laboratory

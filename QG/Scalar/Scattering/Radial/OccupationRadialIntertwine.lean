import QG.Scalar.Scattering.Radial.OccupationRadialPV
import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.Radial.FockSectorStrong

/-! The canonical rest-wave chart intertwines the realized radial carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem ae_occupationChart_cartesian (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {P : Shell (2+n) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ z ∂occupationLogMassProduct n, P (c.hbar⁻¹ • occupationLogMassShell ϑ z) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  have hp := hs.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  exact (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp

theorem ae_occupationRestWave_invariant_congr (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {u v : Sector (2+n)} (h : u =ᵐ[volume] v) :
    ∀ᵐ z ∂occupationLogMassProduct n, restWave ϑ z.1.1 z.1.2 (invariant c u) z.2 =
      restWave ϑ z.1.1 z.1.2 (invariant c v) z.2 := by
  filter_upwards [ae_occupationChart_cartesian c ϑ n h] with z hz
  unfold occupationLogMassShell at hz
  funext j
  simp only [restWave, transport, invariant, hz]

private theorem lintegral_lp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.ofReal_pow (norm_nonneg _)]

variable {H : Hilbert}

/-- Summing the product L² norms over spins recovers the Cartesian sector diagonal. -/
theorem occupationFockRestLp_sector_diag (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (v : H.E) :
    (sectorInner (F.wave (2+n) v) (F.wave (2+n) v)).re =
      ∑ i, ‖occupationFockRestLp c ϑ F n i v‖ ^ 2 := by
  let w := F.wave (2+n) v
  let hmeas (i : Spins (2+n)) := ((F.valid (2+n) v).1 i).aestronglyMeasurable.aemeasurable
  let g (k : Shell (2+n)) (i : Spins (2+n)) := (hmeas i).mk (fun p => w p i) k
  have hg (i : Spins (2+n)) : Measurable (fun k => g k i) := (hmeas i).measurable_mk
  have he : w =ᵐ[volume] g := by
    refine (ae_all_iff.2 fun i : Spins (2+n) => (hmeas i).ae_eq_mk).mono fun k hk => funext hk
  have hs : ∀ᵐ k ∂volume, SpinScreened k (g k) := by
    filter_upwards [he, (F.valid (2+n) v).2.2] with k hk hscreen
    rw [← hk]
    exact fun j i => hscreen i j
  have hp : ∀ᵐ z ∂occupationLogMassProduct n, ∀ i,
      occupationFockRestLp c ϑ F n i v z = restWave ϑ z.1.1 z.1.2 (invariant c g) z.2 i := by
    rw [ae_all_iff]
    intro i
    exact (occupationFockRestLp_ae c ϑ F n i v).trans
      ((ae_occupationRestWave_invariant_congr c ϑ n he).mono fun _ hz => congrFun hz i)
  have hm := lintegral_occupationRestWave_invariant_norm_sq c ϑ n hg hs
  have hcart : (∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖w k i‖ ^ 2)) =
      ENNReal.ofReal (sectorInner w w).re := by
    rw [sectorInner_diag_re, ofReal_integral_eq_lintegral_ofReal]
    · exact integrable_finsetSum _ fun i _ => Recognition.sqInt ((F.valid (2+n) v).1 i)
    · exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : (∫⁻ z, ENNReal.ofReal
      (∑ i, ‖occupationFockRestLp c ϑ F n i v z‖ ^ 2) ∂occupationLogMassProduct n) =
      ENNReal.ofReal (∑ i, ‖occupationFockRestLp c ϑ F n i v‖ ^ 2) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg ‖_‖)]
    rw [lintegral_finsetSum']
    · exact Finset.sum_congr rfl fun i _ => lintegral_lp_norm_sq (occupationFockRestLp c ϑ F n i v)
    · exact fun i _ => ((Lp.aestronglyMeasurable (occupationFockRestLp c ϑ F n i v)).norm.pow 2).aemeasurable.ennreal_ofReal
  apply (ENNReal.ofReal_eq_ofReal_iff (sectorInner_diag_nonneg w)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
  calc
    _ = ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖w k i‖ ^ 2) := hcart.symm
    _ = ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖g k i‖ ^ 2) :=
      lintegral_congr_ae (he.mono fun _ hk => congrArg (fun b : Spins (2+n) → ℂ =>
        ENNReal.ofReal (∑ i, ‖b i‖ ^ 2)) hk)
    _ = ∫⁻ z : OccupationLogMassSpace n, ENNReal.ofReal
        (∑ i, ‖restWave ϑ z.1.1 z.1.2 (invariant c g) z.2 i‖ ^ 2) ∂occupationLogMassProduct n := hm.symm
    _ = ∫⁻ z, ENNReal.ofReal
        (∑ i, ‖occupationFockRestLp c ϑ F n i v z‖ ^ 2) ∂occupationLogMassProduct n :=
      lintegral_congr_ae (hp.mono fun _ hz => by simp only [hz])
    _ = _ := hprod

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {width : ℕ → Option ℝ}

/-- The invariant packet of a realized vector supplies its raw product rest waves. -/
theorem occupationFockInvariantRest_memLp (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (v : H.E) (i : Spins (2+n)) :
    MemLp (fun z : OccupationLogMassSpace n =>
      restWave ϑ z.1.1 z.1.2 (invariant c (F.wave (2+n) v)) z.2 i) 2
      (occupationLogMassProduct n) :=
  memLp_occupationRestWave_of_ordered c ϑ n (ordered_cartesian_invariant_fock_wave c F n v) i

/-- The product radial output satisfies the rest screening condition in every active sector. -/
def OccupationRadialRestScreen (x : Realized c) (ϑ : Cutoff) (width : ℕ → Option ℝ) : Prop :=
  ∀ n v, ∀ᵐ z ∂occupationLogMassProduct n,
    SpinScreened z.1.2 (occupationRadialProductOutput ϑ (width (2+n))
      (invariant c (x.F.wave (2+n) v)) (occupationFockInvariantRest_memLp c ϑ x.F n v) z)

/-- The canonical rest-wave coordinate of the carrier equals the lifted product operator. -/
theorem occupationFockRestLp_carrier (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) (n : ℕ) (i : Spins (2+n)) (v : x.H.E) :
    occupationFockRestLp c ϑ x.F n i (T.op v) =
      radialProductOperator ((volume : Measure Space3).prod (occupationRestMeasure n))
        (radialWidthOperator ϑ (width (2+n))) (occupationFockRestLp c ϑ x.F n i v) := by
  let u := invariant c (x.F.wave (2+n) v)
  let a := occupationRadialProductOutput ϑ (width (2+n)) u (occupationFockInvariantRest_memLp c ϑ x.F n v)
  let r (p : Shell (2+n)) := radialReconstruct p (a (occupationLogMassCoordinates ϑ p))
  have hPV := (occupationRadialProduct_principal c ϑ (T.widthValid (2+n)) u
    (occupationFockInvariantRest_memLp c ϑ x.F n v)).2
  have hcart : x.F.wave (2+n) (T.op v) =ᵐ[volume] cartesian c r := by
    refine (T.wave (2+n) v).trans (hPV.mono fun k hk => ?_)
    funext j
    simp only [cartesian, hk, r, u, a]
  have hout : ∀ᵐ z ∂occupationLogMassProduct n, massShell (occupationLogMassShell ϑ z) := by
    apply (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae
    exact (ae_shell_massShell c (n := 2+n) (by omega)).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le
  have hchart : ∀ᵐ z ∂occupationLogMassProduct n,
      restWave ϑ z.1.1 z.1.2 (invariant c (x.F.wave (2+n) (T.op v))) z.2 = a z := by
    filter_upwards [ae_occupationChart_cartesian c ϑ n hcart, hout,
      ae_occupationLogMassProduct_restTotal n, hscreen n v] with z hcart hp hq hz
    let p := occupationLogMassShell ϑ z
    have hcoord : occupationLogMassCoordinates ϑ p = z := occupationLogMassCoordinates_shell ϑ z hq
    have hshape : restShape p = z.1.2 := congrArg (fun z : OccupationLogMassSpace n => z.1.2) hcoord
    have hv : invariant c (x.F.wave (2+n) (T.op v)) p = radialReconstruct p (a z) := by
      have hj : 0 < jac c p := by
        unfold jac
        refine Finset.prod_pos fun j _ => Real.sqrt_pos.2 ?_
        exact div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hp.1 j))) (pow_pos c.quantum _)
      funext j
      have hj' := congrFun hcart j
      change x.F.wave (2+n) (T.op v) (c.hbar⁻¹ • p) j = _ at hj'
      simp only [cartesian, smul_inv_smul₀ c.quantum.ne', r] at hj'
      rw [invariant, hj', mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')]
      change radialReconstruct p (a (occupationLogMassCoordinates ϑ p)) j = _
      rw [hcoord]
    have hh := restWave_radialReconstruct_at_total ϑ hp (hshape ▸ hz) hv
    change restWave ϑ (occupationLogMassCoordinates ϑ p).1.1 (occupationLogMassCoordinates ϑ p).1.2
      (invariant c (x.F.wave (2+n) (T.op v))) (occupationLogMassCoordinates ϑ p).2 = a z at hh
    exact hcoord ▸ hh
  have hinput : (occupationFockInvariantRest_memLp c ϑ x.F n v i).toLp _ =
      occupationFockRestLp c ϑ x.F n i v := by
    apply Lp.ext
    exact (occupationFockInvariantRest_memLp c ϑ x.F n v i).coeFn_toLp.trans
      (occupationFockRestLp_ae c ϑ x.F n i v).symm
  apply Lp.ext
  refine (occupationFockRestLp_ae c ϑ x.F n i (T.op v)).trans (hchart.mono fun z hz => ?_)
  refine (congrFun hz i).trans ?_
  unfold a occupationRadialProductOutput
  exact congrArg (fun f : RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure n)) =>
    radialProductOperator _ (radialWidthOperator ϑ (width (2+n))) f z) hinput

end QG.Scalar.Scattering

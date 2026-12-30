import QG.Scalar.Scattering.Radial.OccupationRadialBounds
import QG.Scalar.Scattering.Radial.OccupationRadialValid
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Uniform physical sector bounds for the canonical signed radial operator. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem occupationRadialTransform_memLp_norm (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    (∀ i, MemLp (fun k => cartesian c (Canonical.LogMass.transform ϑ width u) k i) 2 volume) ∧
      (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (Canonical.LogMass.transform ϑ width u) k i‖ ^ 2)) ≤
        ENNReal.ofReal (occupationRadialBound ϑ ^ 2) *
          ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖cartesian c u k i‖ ^ 2) := by
  let h := memLp_occupationRestWave_of_ordered c ϑ n hu
  let a := occupationRadialProductOutput ϑ width u h
  have ha (i : Spins (2+n)) : MemLp (fun z => a z i) 2 (occupationLogMassProduct n) :=
    Lp.memLp _
  have hs : ∀ᵐ z ∂occupationLogMassProduct n, SpinScreened z.1.2 (a z) :=
    occupationRadialProductOutput_screen ϑ width u h
      (occupationRestWave_screen_of_ordered c ϑ n hu)
  have ⟨hm, hnorm⟩ := occupationRadialReturn_cartesian_memLp_norm_sq c ϑ n ha hs
  have he : cartesian c (Canonical.LogMass.transform ϑ width u) =ᵐ[volume]
      cartesian c (occupationRadialReturn ϑ a) := by
    filter_upwards [(occupationRadialProduct_principal c ϑ hw u h).2] with k hk
    funext i
    simp only [cartesian, occupationRadialReturn, hk, a]
  refine ⟨fun i => MemLp.ae_eq (he.symm.mono fun k hk => congrFun hk i) (hm i), ?_⟩
  have hn :
      (∫⁻ k, ENNReal.ofReal (∑ i, ‖cartesian c (Canonical.LogMass.transform ϑ width u) k i‖ ^ 2)) =
        ∫⁻ z, ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2) ∂occupationLogMassProduct n :=
    (lintegral_congr_ae (he.mono fun k hk => by
      rw [hk])).trans hnorm
  rw [hn]
  exact lintegral_occupationRadialProductOutput_norm_sq_le c ϑ width hu

private theorem lintegral_sector_norm_sq_eq_diag {n : ℕ} {f : Sector n}
    (h : ∀ i, MemLp (fun k => f k i) 2 volume) :
    (∫⁻ k, ENNReal.ofReal (∑ i : Spins n, ‖f k i‖ ^ 2)) =
      ENNReal.ofReal (sectorInner f f).re := by
  rw [sectorInner_diag_re]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => (h i).integrable_norm_pow (by decide))
    (Eventually.of_forall fun k => Finset.sum_nonneg fun i _ => sq_nonneg ‖f k i‖)).symm

theorem occupationCartesianRadialTransform_diag_le (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {n : ℕ} {f : Sector (2+n)} (hf : Ordered f) :
    let g := cartesian c (Canonical.LogMass.transform ϑ width (invariant c f))
    (sectorInner g g).re ≤ occupationRadialBound ϑ ^ 2 * (sectorInner f f).re := by
  let u := invariant c f
  let g := cartesian c (Canonical.LogMass.transform ϑ width u)
  have he := ae_cartesian_invariant c f
  have hcd (i : Spins (2+n)) : MemLp (fun k => cartesian c u k i) 2 volume :=
    MemLp.ae_eq (he.symm.mono fun k hk => congrFun hk i) (hf.1 i)
  have hOrd : Ordered (cartesian c u) := by
    refine ⟨hcd, ?_⟩
    filter_upwards [he, hf.2] with k hk hsc
    rwa [hk]
  obtain ⟨hLp, hb⟩ := occupationRadialTransform_memLp_norm c ϑ hw hOrd
  have hin : (∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖cartesian c u k i‖ ^ 2)) =
      ∫⁻ k, ENNReal.ofReal (∑ i : Spins (2+n), ‖f k i‖ ^ 2) :=
    lintegral_congr_ae (he.mono fun k hk => by
      change ENNReal.ofReal (∑ i, ‖cartesian c u k i‖ ^ 2) = _
      rw [hk])
  rw [hin, lintegral_sector_norm_sq_eq_diag hLp, lintegral_sector_norm_sq_eq_diag hf.1,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg f))).mp hb

end QG.Scalar.Scattering

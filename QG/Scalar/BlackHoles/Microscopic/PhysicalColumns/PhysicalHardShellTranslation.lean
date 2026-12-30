import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShell
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingMountedCollar
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine

/-! The original restoration translates the hard coefficient in the
physical coordinates used by the interior graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ContDiff InnerProductSpace ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalHardShellTranslation

open PhysicalHardShellMean QG.Scalar.Records.SmoothOutgoingHard
open private cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine
open private phase_coefficient_smooth from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier
open private position_measurable from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingMountedCollar

def shift (X : Space3) : Shell 8 := fun _ => X

def restoredCoefficient (c : Constants) (b : Radius) (g : Shell 8 → ℝ)
    (X : Space3) (a : ℂ) (k : Shell 8) : ℂ :=
  a * (cis (-⟪X, Body.momentum c k⟫_ℝ) * ReferenceShell.coefficient c b g k)

private theorem shift_preserving (X : Space3) :
    MeasurePreserving (fun y : Shell 8 => y - shift X) volume volume :=
  by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-shift X)

private theorem position_integral_restored (c : Constants) (b : Radius) (g : Shell 8 → ℝ)
    (X : Space3) (a : ℂ) (y : Shell 8) :
    (((c.length/(2*Real.pi))^(3*(8:ℝ)/2:ℝ) : ℝ) : ℂ) *
      (∫ k, cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * restoredCoefficient c b g X a k) =
      a * ReferenceShell.position c b g (y - shift X) := by
  rw [show (3*(8:ℝ)/2:ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]
  have heq (k : Shell 8) :
      c.length * ∑ j, ⟪k j,(y - shift X) j⟫_ℝ =
        c.length * (∑ j, ⟪k j,y j⟫_ℝ) + -⟪X, Body.momentum c k⟫_ℝ := by
    simp only [Pi.sub_apply, shift, inner_sub_right, Finset.sum_sub_distrib, Body.momentum,
      real_inner_smul_right, inner_sum]
    rw [show (∑ j : Fin 8, ⟪X,k j⟫_ℝ) = ∑ j, ⟪k j,X⟫_ℝ from
      Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)]
    ring
  have hterm (k : Shell 8) :
      cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * restoredCoefficient c b g X a k =
        a * (cis (c.length * ∑ j, ⟪k j,(y-shift X) j⟫_ℝ) * ReferenceShell.coefficient c b g k) := by
    rw [heq, cis_add, restoredCoefficient]
    ring
  simp_rw [hterm, integral_const_mul]
  unfold ReferenceShell.position
  ring

theorem positionWave_of_integrable {c : Constants} {n : ℕ} {f u z : Shell n → ℂ}
    (hf : Integrable f) (hfp : MemLp f 2 volume) (hz : MemLp z 2 volume)
    (hu : f =ᵐ[volume] u)
    (hpos : ∀ y, (((c.length/(2*Real.pi))^(3*n/2:ℝ) : ℝ) : ℂ) *
      (∫ k, cis (c.length*∑ j, ⟪k j,y j⟫_ℝ)*f k) = z y) :
    IdleLaw.positionWave c u z := by
  refine ⟨fun _ => f, fun _ => ⟨hf,hfp⟩, hz, ?_, ?_⟩
  · have h : eLpNorm (f-u) 2 volume = 0 := by
      apply (eLpNorm_eq_zero_iff (by norm_num)).mpr
      exact hu.mono fun k hk => sub_eq_zero.mpr hk
    simp only [h]
    exact tendsto_const_nhds
  · have h : (fun y : Shell n => (((c.length/(2*Real.pi))^(3*n/2:ℝ) : ℝ) : ℂ) *
        (∫ k, cis (c.length*∑ j, ⟪k j,y j⟫_ℝ)*f k)) = z := funext hpos
    simp only [h, sub_self, eLpNorm_zero]
    exact tendsto_const_nhds

theorem positionWave_zero_of_ae {c : Constants} {n : ℕ} {u : Shell n → ℂ}
    (h : u =ᵐ[volume] 0) : IdleLaw.positionWave c u 0 :=
  positionWave_of_integrable (f := 0) (by simp) (by simp) (by simp) h.symm (by simp)

private theorem position_memLp {c : Constants} {b : Radius} {m τ C : ℝ} (hm : 0 < m)
    {g : Shell 8 → ℝ} (G : Centered c m τ C g) : MemLp (ReferenceShell.position c b g) 2 volume := by
  have haway (k : Shell 8) (hk : k ∈ tsupport g) (i : Fin 8) : k i ≠ 0 := by
    have h := (G.support k hk).1 i
    change m / 25 < frequency c (k i) ∧ _ at h
    intro hz
    rw [hz, frequency, norm_zero, mul_zero] at h
    linarith only [h.1, hm]
  refine (memLp_two_iff_integrable_sq_norm (position_measurable c b G.smooth.continuous.measurable).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero ?_)
  rw [position_integral_eq c b G.smooth G.compact haway, G.normalized]
  norm_num

/-- The actual restored scalar Fourier representative, for each coefficient
in the coherent hard factor. Both the spectral and position measures are volume. -/
theorem restored_positionWave {c : Constants} (x : Realized c) (b : Radius) {m τ C : ℝ}
    (hm : 0 < m) {g : Shell 8 → ℝ} (G : Centered c m τ C g) {v : x.H.E}
    (hv : ∀ᵐ k ∂volume, ∀ σ, x.F.wave 8 v k σ =
      if ∀ j, σ j = sc then ReferenceShell.coefficient c b g k else 0)
    (X : Space3) (a : ℂ) (σ : Spins 8) :
    IdleLaw.positionWave c (fun k => x.F.wave 8 (restore x 0 X (a • v)) k σ)
      (if ∀ j, σ j = sc then fun y => a * ReferenceShell.position c b g (y - shift X) else 0) := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have ha := S.wave_smul 8 a v
  have hrest := PhysicalRecoilMomentum.restore_wave_momentum X (a • v) 8
  by_cases hσ : ∀ j, σ j = sc
  · rw [ite_eq_left hσ]
    let f := restoredCoefficient c b g X a
    have hcont : Continuous f := by
      have hg := G.smooth.continuous
      unfold f restoredCoefficient ReferenceShell.coefficient Body.energy Body.momentum frequency cis
      fun_prop
    have hcomp : HasCompactSupport f := (((G.compact.comp_left (g := Complex.ofReal)
      Complex.ofReal_zero).mul_left (f := fun k => cis (b.b * Body.energy c k ^ 2 / 2))).mul_left
        (f := fun k => cis (-⟪X,Body.momentum c k⟫_ℝ))).mul_left (f := fun _ => a)
    refine positionWave_of_integrable (f := f) (hcont.integrable_of_hasCompactSupport hcomp)
      (hcont.memLp_of_hasCompactSupport hcomp) ?_ ?_ (position_integral_restored c b g X a)
    · exact ((position_memLp hm G).comp_measurePreserving (shift_preserving X)).const_smul a
    · filter_upwards [hv,ha,hrest] with k hk hka hkr
      have hκ : x.F.wave 8 (a • v) k σ = a * x.F.wave 8 v k σ := congrFun hka σ
      rw [hkr, hκ, hk, ite_eq_left hσ]
      unfold f restoredCoefficient
      ring
  · rw [ite_eq_right hσ]
    apply positionWave_zero_of_ae
    filter_upwards [hv,ha,hrest] with k hk hka hkr
    have hκ : x.F.wave 8 (a • v) k σ = a * x.F.wave 8 v k σ := congrFun hka σ
    rw [hkr, hκ, hk, ite_eq_right hσ]
    simp

/-- Restoration preserves the missing number sectors, including after a
coherent scalar coefficient. -/
theorem restored_positionWave_zero {c : Constants} (x : Realized c) {v : x.H.E}
    (X : Space3) (a : ℂ) (n : ℕ) (σ : Spins n)
    (hv : x.F.wave n v =ᵐ[volume] 0) :
    IdleLaw.positionWave c (fun k => x.F.wave n (restore x 0 X (a • v)) k σ) 0 := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply positionWave_zero_of_ae
  filter_upwards [hv,S.wave_smul n a v,PhysicalRecoilMomentum.restore_wave_momentum X (a • v) n]
    with k hk hka hkr
  have hκ : x.F.wave n (a • v) k σ = a * x.F.wave n v k σ := congrFun hka σ
  rw [hkr, hκ, hk]
  simp

/-- A common shift by less than half the positive relative collar leaves
the exterior squared mass controlled by the same original hard packet. -/
theorem shifted_exterior_le (c : Constants) (b : Radius) {m η : ℝ}
    (hm : 0 < m) (_hη : 0 < η) {g : Shell 8 → ℝ} {X : Space3} (hX : ‖X‖ ≤ η*m/2) :
    (∫⁻ y in {y : Shell 8 | ∃ j, (b.b+η)*m ≤ ‖y j‖},
      ENNReal.ofReal (‖ReferenceShell.position c b g (y - shift X)‖^2))
      ≤ ReferenceShell.collarTail c b m (η/2) g := by
  let E : Set (Shell 8) := {y | ∃ j, (b.b+η)*m ≤ ‖y j‖}
  let T : Set (Shell 8) := {y | ∃ j, η/2 ≤ |‖y j‖/m-b.b|}
  let W (y : Shell 8) := ENNReal.ofReal (‖ReferenceShell.position c b g y‖^2)
  have hsub : E ⊆ (fun y : Shell 8 => y - shift X) ⁻¹' T := by
    intro y hy
    obtain ⟨j,hj⟩ := hy
    refine ⟨j, le_trans ?_ (le_abs_self _)⟩
    have htri := norm_add_le (y j-X) X
    rw [sub_add_cancel] at htri
    have hfar : (b.b+η/2)*m ≤ ‖y j-X‖ := by nlinarith only [hj,htri,hX]
    have hh := (le_div_iff₀ hm).mpr hfar
    change η/2 ≤ ‖y j-X‖/m-b.b
    linarith only [hh]
  change (∫⁻ y in E, W (y-shift X)) ≤ ∫⁻ y in T, W y
  have hemb : MeasurableEmbedding (fun y : Shell 8 => y - shift X) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-shift X)).toMeasurableEquiv.measurableEmbedding
  exact (lintegral_mono_set hsub).trans_eq
    ((shift_preserving X).setLIntegral_comp_preimage_emb hemb W T)

end QG.Scalar.Microscopic.PhysicalHardShellTranslation

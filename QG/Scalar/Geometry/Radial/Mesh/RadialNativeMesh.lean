import QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
import QG.Boson.LabelDensity
import QG.Boson.Motion.Continuity

/-! Common mesh tails on compact actual native dilation and translation families. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

open private active_ratio real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private moving_scaling ampLp_of_ae from QG.Boson.Motion.Continuity

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem dilate_ampLp_dist {z w : Amp} (hz : Amplitude z) (hw : Amplitude w)
    (L : Ioi (0 : ℝ)) :
    dist (ampLp (dilate L w)) (ampLp (dilate L z)) = normAmp (z - w) := by
  have he : dilate L z - dilate L w = dilate L (z - w) := by
    funext k i
    simp only [dilate, Pi.sub_apply, mul_sub]
  rw [dist_comm, dist_eq_norm, ← ampLp_sub (dilate_valid L.property hz) (dilate_valid L.property hw),
    ampLp_norm (amplitude_sub (dilate_valid L.property hz) (dilate_valid L.property hw)),
    he, normAmp, normAmp, dilate_pair L.property]

/-- Positive native dilations of one valid amplitude are strongly
continuous in the Fourier Lebesgue one-particle norm. -/
theorem ampLp_dilate_continuous {w : Amp} (hw : Amplitude w) :
    Continuous (fun L : Ioi (0 : ℝ) => ampLp (dilate L w)) := by
  refine continuous_iff_continuousAt.mpr fun L => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨z, hNear⟩ := label_dense (h := 1) one_pos hw (show 0 < ε / 3 by positivity)
  let f := amplitude 1 z
  have hf : Amplitude f := amplitude_valid one_pos z
  have hDilate (M : Ioi (0 : ℝ)) := dilate_valid M.property hf
  have hL : ContinuousAt (fun M : Ioi (0 : ℝ) => ampLp (dilate M f)) L := by
    apply ampLp_of_ae hDilate (hDilate L)
    · exact fun M => (dilate_pair M.property f f).trans (dilate_pair L.property f f).symm
    · filter_upwards [ae_momentum_ne_zero] with k hk
      exact fun i => (moving_scaling hk z i L).tendsto
  obtain ⟨ρ, hρ, hDist⟩ := Metric.continuousAt_iff.mp hL (ε / 3) (by positivity)
  refine ⟨ρ, hρ, fun M hML => ?_⟩
  have ht := dist_triangle4 (ampLp (dilate M w)) (ampLp (dilate M f))
    (ampLp (dilate L f)) (ampLp (dilate L w))
  rw [dilate_ampLp_dist hf hw M, dist_comm (ampLp (dilate L f)), dilate_ampLp_dist hf hw L] at ht
  exact ht.trans_lt (by linarith [hDist hML])

private theorem native_amplitude_scalar (w : Amp) (L : ℝ) :
    scalar (L • dilate L w) = L • dilate L (scalar w) := by
  funext k i
  cases i <;> simp [scalar, dilate, Pi.smul_apply, Complex.real_smul]

private theorem native_dilation_continuous {w : Amp} (hw : Amplitude w) :
    Continuous (fun L : Icc (1 / 4 : ℝ) 4 => ampLp (scalar ((L : ℝ) • dilate L w))) := by
  let e (L : Icc (1 / 4 : ℝ) 4) : Ioi (0 : ℝ) :=
    ⟨L, lt_of_lt_of_le (by norm_num) L.property.1⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hD := (ampLp_dilate_continuous (amplitude_scalar_part hw)).comp he
  have hScale : Continuous (fun L : Icc (1 / 4 : ℝ) 4 => (L : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  refine (hScale.smul hD).congr fun L => ?_
  rw [native_amplitude_scalar w (L : ℝ), ← Complex.coe_smul,
    ampLp_smul _ (dilate_valid (e L).property (amplitude_scalar_part hw))]
  rfl

/-- Pointwise convergence of the stage mesh gives one common tail for
every actual active native dilation of the selected reference and
every translate in a fixed bounded physical ball. The tolerance is
fixed before the tail. -/
theorem continuation_active_native_mesh_tail (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (R₀ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ R, active R j → ∀ a ∈ closedBall (0 : Space3) R₀,
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume < ε := by
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let w := toAmp units (A.y t)
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  have hw := (continuation_scalar_reference_fourier A t).1
  have hf (L : I) : Amplitude (f L) :=
    real_amplitude_smul _ (dilate_valid (lt_of_lt_of_le (by norm_num) L.property.1) hw)
  filter_upwards [stage_project_uniform_on_bounded_translates S hconv f hf
    (native_dilation_continuous hw) R₀ ε hε] with j hj R hR a ha
  exact hj ⟨R / r j, active_ratio R j hR⟩ a ha

/-- A common index tail holds on all active stages at sufficiently
large outer scales. -/
theorem eventually_active_stage_of_eventually {p : ℕ → ℝ → Prop}
    (h : ∀ᶠ j in atTop, ∀ R, active R j → p j R) :
    ∀ᶠ R in atTop, ∀ j, active R j → p j R := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (4 * r j₀)] with R hR j hActive
  apply hj₀ j _ R hActive
  by_contra hlt
  have hRadius : r j ≤ r j₀ :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (lt_of_not_ge hlt))
  linarith [hActive.1]

/-- The active native order-seven taper budget and the fixed-ball
scalar mesh allowance hold on the same stage tail. -/
theorem continuation_active_native_band_mesh_tail (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (R₀ ε : ℝ) (hε : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ R, active R j →
      2 / s.band j * xNorm 7 (toEnergy units (scalar (native R j (A.y t)))) < d ∧
      ∀ a ∈ closedBall (0 : Space3) R₀,
        lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
          DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ ε / 2 := by
  let C := 2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t)
  have hBand := s.slow s.band (by simp)
  filter_upwards [hBand.1.eventually_ge_atTop (2 * C / d + 1),
    continuation_active_native_mesh_tail A t S hconv R₀ (ε / 2) (half_pos hε)] with j hj hMesh R hR
  refine ⟨?_, fun a ha => (hMesh R hR a ha).le⟩
  have hNorm := (continuation_active_native_fourier A t R j hR).2.2 7
  have hpos := hBand.2.2 j
  refine (mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ 2 / s.band j)).trans_lt ?_
  change 2 / s.band j * C < d
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  have h := (div_lt_iff₀ hd).mp (show 2 * C / d < s.band j by linarith)
  linarith

end QG.Scalar.Geometry

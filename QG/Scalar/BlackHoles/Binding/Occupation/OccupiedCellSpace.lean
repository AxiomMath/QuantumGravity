import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisAction
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

/-! Closed axis spaces at a fixed dyad and band, with a constant-profile embedding. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedCellSpace

open OccupiedAxisAction (rotation rotation_ae sign sign_ae)
open private cellEvent cellEvent_measurable restrictL restrictL_eq_zero_iff
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre
open private reverseAxis_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisAction

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) (a : Cell)

local notation "ν" => (μ.prod (volume : Measure ℝ))
local notation "V" => Lp x.H.E 2 ν

/-- The fibre vectors that vanish off the actual cell event. -/
def supported : Submodule ℂ V :=
  (restrictL (L := x.H) (μ := ν) (cellEvent a)ᶜ).ker

theorem mem_supported (v : V) : v ∈ supported x μ a ↔
    ∀ᵐ e ∂ν, v e ≠ 0 → e ∈ cellEvent a := by
  change restrictL (L := x.H) (cellEvent a)ᶜ v = 0 ↔ _
  rw [restrictL_eq_zero_iff, ae_restrict_iff' (cellEvent_measurable a).compl]
  apply eventually_congr
  exact ae_of_all _ fun e => by
    change (e ∉ cellEvent a → v e = 0) ↔ (v e ≠ 0 → e ∈ cellEvent a)
    tauto

theorem isClosed_supported : IsClosed (supported x μ a : Set V) :=
  (restrictL (L := x.H) (μ := ν) (cellEvent a)ᶜ).isClosed_ker

theorem rotation_mem_supported (g : VacancySO3) {v : V} (hv : v ∈ supported x μ a) :
    rotation x μ g v ∈ supported x μ a := by
  apply (mem_supported x μ a _).mpr
  filter_upwards [(mem_supported x μ a v).mp hv, rotation_ae x μ g v] with e he hrot hn
  apply he
  intro hzero
  exact hn (by rw [hrot, hzero, map_zero])

theorem sign_mem_supported (hrev : MeasurePreserving Front.reverse μ μ) {v : V}
    (hv : v ∈ supported x μ a) : sign x μ hrev v ∈ supported x μ a := by
  apply (mem_supported x μ a _).mpr
  have h := (reverseAxis_preserving μ hrev).quasiMeasurePreserving.ae ((mem_supported x μ a v).mp hv)
  filter_upwards [h, sign_ae x μ hrev v] with e he hsign hn
  change v (Front.reverse e.1, e.2) ≠ 0 → e ∈ cellEvent a at he
  apply he
  intro hzero
  exact hn (by rw [hsign, hzero, map_zero])

private theorem cellEvent_measure :
    ν (cellEvent a) = μ {q | q.1.1 = a.dyad} * (volume : Measure ℝ) a.band :=
  Measure.prod_prod {q : Front.Fine | q.1.1 = a.dyad} a.band

private theorem cellEvent_ne_top [IsFiniteMeasure μ] : ν (cellEvent a) ≠ ∞ := by
  rw [cellEvent_measure]
  exact ENNReal.mul_ne_top (measure_ne_top μ _) measure_Ico_lt_top.ne

private theorem cellEvent_pos (hpos : 0 < μ {q | q.1.1 = a.dyad}) (hb : a.band.Nonempty) :
    0 < ν (cellEvent a) := by
  rw [cellEvent_measure]
  have hband : 0 < (volume : Measure ℝ) a.band := by
    rw [Cell.band, Real.volume_Ico, ENNReal.ofReal_pos]
    exact sub_pos.mpr (Set.nonempty_Ico.mp hb)
  exact ENNReal.mul_pos hpos.ne' hband.ne'

private def indicator [IsFiniteMeasure μ] : x.H.E →ₗ[ℂ] V where
  toFun v := indicatorConstLp 2 (cellEvent_measurable a) (cellEvent_ne_top μ a) v
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' s v := by
    apply Lp.ext
    let d (w : x.H.E) := indicatorConstLp 2 (cellEvent_measurable a) (cellEvent_ne_top μ a) w
    filter_upwards [indicatorConstLp_coeFn (c := s • v) (p := 2) (hs := cellEvent_measurable a)
      (hμs := cellEvent_ne_top μ a),
      indicatorConstLp_coeFn (c := v) (p := 2) (hs := cellEvent_measurable a)
        (hμs := cellEvent_ne_top μ a), Lp.coeFn_smul s (d v)] with e h₁ h₂ h₃
    change d (s • v) e = (s • d v) e
    rw [h₁, h₃, Pi.smul_apply, h₂]
    by_cases he : e ∈ cellEvent a <;> simp [he]

private def scale : ℂ := ((Real.sqrt ((ν).real (cellEvent a)))⁻¹ : ℝ)

set_option maxHeartbeats 600000 in
/-- Place a physical vector at the normalized constant profile on the occupied cell. -/
def embed [IsFiniteMeasure μ] (hpos : 0 < μ {q | q.1.1 = a.dyad}) (hb : a.band.Nonempty) :
    x.H.E →ₗᵢ[ℂ] V where
  toLinearMap := (indicator x μ a).comp (scale μ a • LinearMap.id)
  norm_map' v := by
    let m := Real.sqrt ((ν).real (cellEvent a))
    have hm : 0 < m := Real.sqrt_pos.2
      (ENNReal.toReal_pos (cellEvent_pos μ a hpos hb).ne' (cellEvent_ne_top μ a))
    change ‖indicatorConstLp 2 (cellEvent_measurable a) (cellEvent_ne_top μ a)
      (((m⁻¹ : ℝ) : ℂ) • v)‖ = ‖v‖
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    have hs : (ν).real (cellEvent a) ^ (1 / (2 : ℝ≥0∞).toReal) = m := by
      simp [m, Real.sqrt_eq_rpow]
    rw [hs, mul_right_comm, inv_mul_cancel₀ hm.ne', one_mul]

theorem embed_ae [IsFiniteMeasure μ] (hpos : 0 < μ {q | q.1.1 = a.dyad}) (hb : a.band.Nonempty)
    (v : x.H.E) : ∀ᵐ e ∂ν, embed x μ a hpos hb v e =
      (cellEvent a).indicator (fun _ => (((Real.sqrt ((ν).real (cellEvent a)))⁻¹ : ℝ) : ℂ) • v) e :=
  indicatorConstLp_coeFn (hs := cellEvent_measurable a) (hμs := cellEvent_ne_top μ a)

theorem embed_mem_supported [IsFiniteMeasure μ] (hpos : 0 < μ {q | q.1.1 = a.dyad})
    (hb : a.band.Nonempty) (v : x.H.E) : embed x μ a hpos hb v ∈ supported x μ a := by
  apply (mem_supported x μ a _).mpr
  filter_upwards [embed_ae x μ a hpos hb v] with e he hn
  by_contra hz
  exact hn (he.trans (indicator_of_notMem hz _))

theorem embed_rotation [IsFiniteMeasure μ] (hpos : 0 < μ {q | q.1.1 = a.dyad})
    (hb : a.band.Nonempty) (g : VacancySO3) (v : x.H.E) :
    rotation x μ g (embed x μ a hpos hb v) =
      embed x μ a hpos hb (PressureFillingNeutralSpectral.rotation x g v) := by
  apply Lp.ext
  filter_upwards [rotation_ae x μ g (embed x μ a hpos hb v), embed_ae x μ a hpos hb v,
    embed_ae x μ a hpos hb (PressureFillingNeutralSpectral.rotation x g v)] with e h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases he : e ∈ cellEvent a <;> simp [he]

theorem embed_sign [IsFiniteMeasure μ] (hpos : 0 < μ {q | q.1.1 = a.dyad})
    (hb : a.band.Nonempty) (hrev : MeasurePreserving Front.reverse μ μ) (v : x.H.E) :
    sign x μ hrev (embed x μ a hpos hb v) = embed x μ a hpos hb (x.θ.boundary.symmetry.sign v) := by
  apply Lp.ext
  have h := (reverseAxis_preserving μ hrev).quasiMeasurePreserving.ae (embed_ae x μ a hpos hb v)
  filter_upwards [sign_ae x μ hrev (embed x μ a hpos hb v), h,
    embed_ae x μ a hpos hb (x.θ.boundary.symmetry.sign v)] with e h₁ h₂ h₃
  change embed x μ a hpos hb v (Front.reverse e.1, e.2) =
    (cellEvent a).indicator (fun _ => scale μ a • v) (Front.reverse e.1, e.2) at h₂
  have hmem : (Front.reverse e.1, e.2) ∈ cellEvent a ↔ e ∈ cellEvent a := Iff.rfl
  rw [h₁, h₂, h₃]
  by_cases he : e ∈ cellEvent a
  · simp only [indicator_of_mem (hmem.mpr he), indicator_of_mem he, map_smul, scale]
  · simp only [indicator_of_notMem (he ∘ hmem.mp), indicator_of_notMem he, map_zero]

end QG.Scalar.Binding.OccupiedCellSpace

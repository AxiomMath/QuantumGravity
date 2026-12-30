import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureEndpointKernel
import QG.Canonical.BlackHoles.Exterior

/-! Existence and uniqueness for the clamped canonical optical endpoint. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier)
open QG.Canonical.Aperture (Family Travel lightSource opticalShift)
open QG.Canonical.BH (Pair Analysis Zstar Mstar origin lengthRead endpoints)
open scoped Topology

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {f : Factors x}
variable {F : Barrier} {E : Family F} {a : Pair J} {d : QG.Canonical.BH.HighClock x f J}

theorem aperture_lengthRead_continuousOn (Y : Analysis w a d) (b : Travel E d.s)
    (i : Bool) (R v : ℝ) (he : 0 < Y.center i R) (hm : 0 < Mstar Y i R)
    (hi : Integrable (lightSource b (Y.center i R) (Zstar Y i R)))
    (hn : ∀ q, 0 ≤ lightSource b (Y.center i R) (Zstar Y i R) q)
    (hs : (∫ q, lightSource b (Y.center i R) (Zstar Y i R) q) ≤
      Y.center i R / Mstar Y i R - 1/2) :
    ContinuousOn (fun p => p + lengthRead Y b i R v p) (Ioi 0) := by
  have h := aperture_opticalShift_continuousOn
    (v := (v-origin Y i R)/Mstar Y i R) he hm hi hn hs
  have harg : Continuous (fun p : ℝ => p / Mstar Y i R) := continuous_id.div_const _
  exact continuousOn_id.add
    (continuousOn_const.mul (h.comp harg.continuousOn (fun p hp => div_pos (mem_Ioi.mp hp) hm)))

theorem aperture_lengthRead_increasing (Y : Analysis w a d) (b : Travel E d.s)
    (i : Bool) (R v : ℝ) (he : 0 < Y.center i R) (hm : 0 < Mstar Y i R)
    (hi : Integrable (lightSource b (Y.center i R) (Zstar Y i R)))
    (hn : ∀ q, 0 ≤ lightSource b (Y.center i R) (Zstar Y i R) q)
    (hs : (∫ q, lightSource b (Y.center i R) (Zstar Y i R) q) ≤
      Y.center i R / Mstar Y i R - 1/2) :
    StrictMonoOn (fun p => p + lengthRead Y b i R v p) (Ioi 0) := by
  have h := aperture_opticalShift_increasing
    (v := (v-origin Y i R)/Mstar Y i R) he hm hi hn hs
  intro p hp q hq hpq
  have hShift := h (div_pos (mem_Ioi.mp hp) hm) (div_pos (mem_Ioi.mp hq) hm)
    (div_lt_div_of_pos_right hpq hm)
  exact add_lt_add hpq (mul_lt_mul_of_pos_left hShift hm)

theorem aperture_lengthRead_nonneg (Y : Analysis w a d) (b : Travel E d.s)
    (i : Bool) (R v p : ℝ) (he : 0 < Y.center i R) (hm : 0 < Mstar Y i R)
    (hi : Integrable (lightSource b (Y.center i R) (Zstar Y i R)))
    (hn : ∀ q, 0 ≤ lightSource b (Y.center i R) (Zstar Y i R) q)
    (hs : (∫ q, lightSource b (Y.center i R) (Zstar Y i R) q) ≤
      Y.center i R / Mstar Y i R - 1/2)
    (hp : (Y.center i R)^(5/2:ℝ) ≤ p) :
    0 ≤ lengthRead Y b i R v p := by
  let B := (Y.center i R)^(5/2:ℝ)/Mstar Y i R
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos he _) hm
  have hBp : B ≤ p/Mstar Y i R := div_le_div_of_nonneg_right hp hm.le
  have hmono := (aperture_opticalShift_increasing
    (v := (v-origin Y i R)/Mstar Y i R) he hm hi hn hs).monotoneOn
  have hzero := aperture_opticalShift_reference (b := b)
    (v := (v-origin Y i R)/Mstar Y i R) he hm
  have hshift := hmono hB (hB.trans_le hBp) hBp
  change opticalShift b (Y.center i R) (Zstar Y i R) ((v-origin Y i R)/Mstar Y i R) B = 0 at hzero
  rw [hzero] at hshift
  exact mul_nonneg hm.le hshift

theorem aperture_endpoints_unique (Y : Analysis w a d) (b : Travel E d.s)
    (i : Bool) (R t v : ℝ) (hR : 0 < R) (he : 0 < Y.center i R) (hm : 0 < Mstar Y i R)
    (hi : Integrable (lightSource b (Y.center i R) (Zstar Y i R)))
    (hn : ∀ q, 0 ≤ lightSource b (Y.center i R) (Zstar Y i R) q)
    (hs : (∫ q, lightSource b (Y.center i R) (Zstar Y i R) q) ≤
      Y.center i R / Mstar Y i R - 1/2)
    (hlo : R^(3/2:ℝ)/64 ≤ t)
    (hhi : t - max v (R^(5/4:ℝ)) ≤ t + lengthRead Y b i R (max v (R^(5/4:ℝ))) t) :
    ∃! y, endpoints Y b i R t v y := by
  let u := max v (R^(5/4:ℝ))
  let lo := R^(3/2:ℝ)/64
  let H := fun p => p + lengthRead Y b i R u p
  have hlo₀ : 0 < lo := div_pos (Real.rpow_pos_of_pos hR _) (by norm_num)
  have hI : Icc lo t ⊆ Ioi (0:ℝ) := fun _ hp => hlo₀.trans_le hp.1
  have hdef (y : ℝ) : endpoints Y b i R t v y ↔
      y ∈ Icc lo t ∧ (if t-u ≤ H lo then y = lo else H y = t-u) := Iff.rfl
  by_cases h : t-u ≤ H lo
  · refine ⟨lo, (hdef _).mpr ⟨⟨le_rfl, hlo⟩, by simp only [ite_eq_left h]⟩, ?_⟩
    intro y hy
    simpa only [ite_eq_left h] using ((hdef _).mp hy).2
  · have hcont := (aperture_lengthRead_continuousOn Y b i R u he hm hi hn hs).mono hI
    obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hlo hcont
      (show t-u ∈ Icc (H lo) (H t) from ⟨(lt_of_not_ge h).le, hhi⟩)
    refine ⟨y, (hdef _).mpr ⟨hy, by simpa only [ite_eq_right h] using heq⟩, ?_⟩
    intro z hz
    obtain ⟨hzI, hzEq⟩ := (hdef _).mp hz
    rw [ite_eq_right h] at hzEq
    have hmono := (aperture_lengthRead_increasing Y b i R u he hm hi hn hs).injOn
    exact hmono (hI hzI) (hI hy) (hzEq.trans heq.symm)

theorem aperture_endpoints_unique_of_reference_le (Y : Analysis w a d) (b : Travel E d.s)
    (i : Bool) (R t v : ℝ) (hR : 0 < R) (he : 0 < Y.center i R) (hm : 0 < Mstar Y i R)
    (hi : Integrable (lightSource b (Y.center i R) (Zstar Y i R)))
    (hn : ∀ q, 0 ≤ lightSource b (Y.center i R) (Zstar Y i R) q)
    (hs : (∫ q, lightSource b (Y.center i R) (Zstar Y i R) q) ≤
      Y.center i R / Mstar Y i R - 1/2)
    (hlo : R^(3/2:ℝ)/64 ≤ t) (ht : (Y.center i R)^(5/2:ℝ) ≤ t) :
    ∃! y, endpoints Y b i R t v y := by
  refine aperture_endpoints_unique Y b i R t v hR he hm hi hn hs hlo ?_
  have hu : 0 ≤ max v (R^(5/4:ℝ)) := (Real.rpow_pos_of_pos hR _).le.trans (le_max_right _ _)
  have hp := aperture_lengthRead_nonneg Y b i R (max v (R^(5/4:ℝ))) t he hm hi hn hs ht
  linarith

end QG.Scalar.Barriers

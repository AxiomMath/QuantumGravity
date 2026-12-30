import QG.Scalar.Fields.Operators.MarkedNumberSaving
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

/-! Exact spectral graph identifications on the installed lower energy band. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Canonical Fields QG.Spectral

open private trialEnergyClamp trialEnergyClamp_bounded
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private freeEnergyCap_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private rareReturn_bandSymbol rareReturn_bandSymbol_bb
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private rareReturn_lower_displacement rareReturn_lower_preserves_below
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialReduction

variable {c : Constants} {x : Realized c}

/-- The homogeneous energy weight supplies the marked graph at occupation order zero. -/
theorem lowerGain_marked_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {B q : ℝ} (hq : 0 < q) {v : x.H.E} (hv : boundedEnergy x B v) :
    Graph (((markedEnergyOccupation c.hbar).spectral S).mult
      (fun a => ((a.1^q/(1+a.2)^(0 : ℕ) : ℝ) : ℂ))) v
      (rareReturn_lowerWeight x B q v) := by
  have h := rareReturn_lowerWeight_graph hq.le hv
  rw [hF] at h
  have hm : Measurable (fun a : ℝ × ℝ => ((a.1^q/(1+a.2)^(0 : ℕ) : ℝ) : ℂ)) := by
    simp only [pow_zero, div_one]
    fun_prop
  apply ((markedEnergyOccupation c.hbar).spectral_graph S hm _ _).mpr
  simpa only [markedEnergyOccupation, pow_zero, div_one, radialFockEnergySymbol, zero_add]
    using (S.energy_graph (radialFockEnergySymbol_measurable 0 q) _ _).mp h

/-- Every integer power of the coarse trial multiplier agrees on the closed lower
band with the bounded representative of the homogeneous graph. -/
theorem lowerGain_coarse_eq {B : ℝ} (hB : 0 < B) (i : ℕ) {v : x.H.E}
    (hv : boundedEnergy x B v) :
    rareReturn_lowerWeight x B (i : ℝ) v = (coarseFreeEnergy x (B/32) ^ i) v := by
  let E := x.F.energy
  let f (e : ℝ) : ℂ := trialEnergyClamp (B/32) e
  have hf : IsBoundedBorel f := trialEnergyClamp_bounded (div_pos hB (by norm_num))
  have hfPow (j : ℕ) : IsBoundedBorel (f^j) := by
    induction j with
    | zero => simpa only [pow_zero] using bbOne
    | succ j ih => simpa only [pow_succ] using bbMul ih hf
  have hPow (j : ℕ) (u : x.H.E) :
      (coarseFreeEnergy x (B/32) ^ j) u = E.bounded (f^j) u := by
    induction j generalizing u with
    | zero => rw [pow_zero, pow_zero, boundedOne]; rfl
    | succ j ih =>
        rw [pow_succ, pow_succ]
        change (coarseFreeEnergy x (B/32) ^ j) (E.bounded f u) = E.bounded (f^j * f) u
        rw [← boundedMul E (hfPow j) hf]
        exact ih _
  have hp : E.P (Ioi B) v = 0 := by
    have h := rareReturn_spectral_compl E B v
    rwa [show E.P (Iic B) v = v from hv, add_eq_left] at h
  have hl : ∀ᵐ e ∂E.law v, e ∈ Iic B :=
    ae_iff.mpr (by
      change E.law v (Iic B)ᶜ = 0
      rw [compl_Iic]
      exact (lawZero E measurableSet_Ioi v).mpr hp)
  rw [hPow]
  apply boundedCongr E (rareReturn_bandSymbol_bb B (Nat.cast_nonneg i)) (hfPow i)
  filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v, hl] with e he₀ heB
  have he : e ∈ Icc 0 B := ⟨he₀, heB⟩
  simp only [rareReturn_bandSymbol, indicator_of_mem he, radialFockEnergySymbol, zero_add,
    Real.rpow_natCast, Pi.pow_apply, f, trialEnergyClamp, show 32*(B/32) = B by ring,
    min_eq_left he.2, max_eq_right he₀, Complex.ofReal_pow]

/-- The installed radial product carries the lower energy defect to the
commutator with the first homogeneous weight, with its exact integer output graph. -/
theorem lowerGain_output_graph {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (hB : 0 < c.mass * R.M.B) (i : ℕ) {v : x.H.E}
    (hv : x.F.energy.P (Iio (c.mass * R.M.B)) v = v) :
    let B := c.mass * R.M.B
    let Y := R.low.apply
    let T := coarseFreeEnergy x (B/32)
    let k := Y.symm (T (Y v)) - T v
    let E := rareReturn_lowerWeight x B 1
    x.F.energy.P (Iio B) (f.radial k) = f.radial k ∧
    Graph (x.F.energy.mult (fun e => ((e^i : ℝ) : ℂ))) (f.radial k)
      (rareReturn_lowerWeight x B (i : ℝ) (E (Y v) - Y (E v))) := by
  intro B Y T k E
  let P := x.F.energy.P (Iio B)
  have hY {u : x.H.E} (hu : P u = u) : P (Y u) = Y u :=
    rareReturn_lower_preserves_below Y (rareReturn_lower_displacement R) hu
  have hYInv {u : x.H.E} (hu : P u = u) : P (Y.symm u) = Y.symm u :=
    rareReturn_lower_preserves_below Y.symm
      (lowerClock_displacement_symm Y (rareReturn_lower_displacement R)) hu
  have hT {u : x.H.E} (hu : P u = u) : P (T u) = T u := by
    have hc := DFunLike.congr_fun
      (freeEnergyCap_commutes x (div_pos hB (by norm_num : (0 : ℝ) < 32))
        (measurableSet_Iio (a := B))).eq u
    change P (T u) = T (P u) at hc
    rwa [hu] at hc
  have hcap {u : x.H.E} (hu : P u = u) : boundedEnergy x B u := by
    have hproj : x.F.energy.P (Iic B) * P = P := by
      change x.F.energy.P (Iic B) * x.F.energy.P (Iio B) = P
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
        inter_eq_right.mpr (fun _ he => mem_Iic.mpr (mem_Iio.mp he).le)]
    have h := DFunLike.congr_fun hproj u
    change x.F.energy.P (Iic B) (P u) = P u at h
    rwa [hu] at h
  have hTv {u : x.H.E} (hu : P u = u) : E u = T u := by
    simpa only [Nat.cast_one, pow_one] using lowerGain_coarse_eq hB 1 (hcap hu)
  have hk : P k = k := by
    change P (Y.symm (T (Y v)) - T v) = _
    rw [map_sub, hYInv (hT (hY hv)), hT hv]
  have hradial : f.radial k = Y k := rareReturn_radial_eq_lower R hk
  have he : f.radial k = E (Y v) - Y (E v) := by
    rw [hradial, hTv (hY hv), hTv hv]
    change Y (Y.symm (T (Y v)) - T v) = _
    rw [map_sub, Y.apply_symm_apply]
  have hbelow : P (f.radial k) = f.radial k := hradial.symm ▸ hY hk
  refine ⟨hbelow, ?_⟩
  have hband := hcap hbelow
  have hsymbol : radialFockEnergySymbol 0 (i : ℝ) = (fun e : ℝ => ((e^i : ℝ) : ℂ)) := by
    funext e
    simp only [radialFockEnergySymbol, zero_add, Real.rpow_natCast]
  rw [← hsymbol, ← he]
  exact rareReturn_lowerWeight_graph (Nat.cast_nonneg i) hband

end QG.Scalar.Scattering

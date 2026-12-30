import QG.Scalar.Fields.Newton.Cubic.NewtonArcMotion
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicColumn
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy
import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileTurns

/-! Two physical masked motions, in either order and with the meeting recomputed at their
common endpoint. `sp:II:dy:small-rotation`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open QG.Scalar.Laboratory (NewtonProfileStep NewtonProfileTurns NewtonWindowPrice newton_energy_label newton_arc_triangle
  newton_lower_label)
open private exists_activation_upper_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem arc_meeting (c : Constants) {d : ℝ} (hd : c.mass ≤ d) :
    ∃ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨j,hlo,hhi⟩ := exists_activation_upper_dyad ((one_le_div hm).mpr hd)
  rw [← mul_div_assoc,div_le_iff₀ hm] at hlo
  rw [← mul_div_assoc,le_div_iff₀ hm] at hhi
  exact ⟨j,by linarith only [hlo,hd,hm],by linarith only [hhi]⟩

/-- Fix the order and its label bound before specifying a velocity
tolerance. One neighbourhood works on a compact family and one
constant pays both colours at all the permitted starting labels. -/
theorem newton_arc_turns_high {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ {P : Set Amp}, (∀ p ∈ P, X 2 p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {R : ℝ}, 0 < R → ∀ {m : ℕ}, 160 ≤ m →
      ∀ {n : ℕ}, m+m+1 ≤ n →
      ∃ ρ > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {x : Amp}, Amplitude x → (∀ k, Amplitude (weightAmp (labelWeight k) x)) →
        normAmp (weightAmp (labelWeight n) x) ≤ R →
        (∃ q ∈ P, xNorm 2 (toEnergy c x - q) ≤ ρ) →
        ∀ (reverse : Bool) (rate : ℕ → ℝ), ∃ y : Amp,
          NewtonProfileTurns c (Y.A true) W rate M ε L ((m+m:ℕ):ℝ) reverse x y ∧
          normAmp (weightAmp (labelWeight n) y) ≤ R+2 := by
  filter_upwards [newton_cubic_column c cube] with j₀ input
  intro W visible η Ec δ a Z Y hδ ha P hP hCompact R hR m hm n hOrder
  have target (q : Amp) (hq : q ∈ P) : Amplitude q ∧ 0 < normAmp q :=
    ⟨(amplitude_norm_of_X (hP q hq).1).1,(hP q hq).2⟩
  let B := fun x : Amp => normAmp (weightAmp (labelWeight n) x)
  have hn : 3 ≤ n := by omega
  have hD : 0 < R+2 := by positivity
  obtain ⟨b,hb,A,hA,r₀,hr₀,bounds⟩ := newton_energy_range target hCompact
  obtain ⟨r₁,hr₁,M,hM,columns⟩ := input Y hδ ha target hCompact hb hA hD hm
  let ρ := min r₀ r₁ / 4
  have hρ : 0 < ρ := div_pos (lt_min hr₀ hr₁) (by norm_num)
  have h₀ : 3*ρ ≤ r₀ := by unfold ρ; linarith only [hr₀,min_le_left r₀ r₁]
  have h₁ : 3*ρ ≤ r₁ := by unfold ρ; linarith only [hr₁,min_le_right r₀ r₁]
  refine ⟨ρ,hρ,M,hM,?_⟩
  intro ε hε
  have hτ := lt_min hρ (div_pos hb (by norm_num : (0:ℝ) < 1000))
  filter_upwards [columns,newton_arc_motion cube Z.scheduled hδ hD hb hε hτ hn,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (c.mass / b)] with L column path hL hLarge
  have hL₀ := zero_lt_one.trans_le hL
  intro x hx hxW hN close reverse rate
  obtain ⟨q,hq,hNear⟩ := close
  have hq' := (hP q hq).1
  let t : ℝ := if reverse then -1 else 1
  have ht : t ∈ Icc (-1:ℝ) 1 := by cases reverse <;> norm_num [t]
  have subset : uIcc 0 t ⊆ Icc (-1:ℝ) 1 :=
    uIcc_subset_Icc (by constructor <;> norm_num) ht
  have step (z : Bool) {v : Amp} (hv : Amplitude v)
      (hW : ∀ k, Amplitude (weightAmp (labelWeight k) v))
      (hB : B v ≤ R+1) (hV : xNorm 2 (toEnergy c v - q) ≤ 2*ρ) :
      ∃ f : ℝ → Amp, f 0 = v ∧ NewtonProfileStep c (Y.A true z) L t ε ((m+m:ℕ):ℝ) M f ∧
        B (f t) ≤ B v + 1 ∧
        xNorm 2 (toEnergy c (f t) - q) ≤ ρ + xNorm 2 (toEnergy c v - q) := by
    let d := L * normAmp (toEnergy c v)^2
    have hvX := (newton_energy_label c 2 hv (hW 3)).1
    have entry := bounds q hq (amplitude_norm_of_X hvX).1
      ((amplitude_norm_of_X (x_sub hvX hq')).2.trans
        (hV.trans (by linarith only [hρ,h₀])))
    have hd : b*L ≤ d := (mul_le_mul_of_nonneg_right entry.1 hL₀.le).trans_eq (mul_comm _ _)
    have hD' : d ≤ A*L := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right entry.2 hL₀.le)
    obtain ⟨j,hj⟩ := arc_meeting c (((div_le_iff₀' hb).mp hLarge).trans hd)
    obtain ⟨s,hs,act⟩ := column hL z
    have hBudget : B v + 1 ≤ R+2 := by linarith only [hB]
    obtain ⟨f,hf,start,hfW,solve⟩ :=
      path hL z s (fun i hi => (hs i).mp hi) j hv hW hBudget
    have within (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
        xNorm 2 (toEnergy c (f u) - q) ≤ ρ + xNorm 2 (toEnergy c v - q) :=
      (newton_arc_triangle (newton_energy_label c 2 (hf u) (hfW u 3)).1 hvX hq').trans
        (add_le_add ((solve u hu).2.1.trans (min_le_left _ _)) le_rfl)
    refine ⟨f,start,?_,(solve t ht).1,within t ht⟩
    unfold NewtonProfileStep
    rw [start]
    refine ⟨hf,fun u => hfW u 1,fun u hu => (solve u (subset hu)).2.2.2.1.continuousWithinAt,?_⟩
    intro u hu
    obtain ⟨size,_,drift,_,hg,velocity,deriv⟩ := solve u (subset hu)
    have hE := (newton_energy_label c 2 (hf u) (hfW u 3)).1
    have hAmp := (amplitude_norm_of_X hE).1
    have dist : normAmp (toEnergy c (f u) - q) ≤ 3*ρ :=
      (amplitude_norm_of_X (x_sub hE hq')).2.trans
        ((within u (subset hu)).trans (by linarith only [hV]))
    have range := bounds q hq hAmp (dist.trans h₀)
    have plateau : |L * normAmp (toEnergy c (f u))^2 - d| ≤ d/1000 := by
      unfold d
      rw [← mul_sub,abs_mul,abs_of_pos hL₀,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (drift.trans ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right entry.1 (by norm_num)))) hL₀.le
    have label := (newton_lower_label hOrder (hf u) (hfW u n)).2.trans (size.trans hBudget)
    exact ⟨hfW u,_,hg,velocity range.1,deriv,act q hq (hf u) (hfW u)
      label hAmp (dist.trans h₁) range hd hD' plateau j hj⟩
  have hPrice : NewtonWindowPrice W rate (1/2) 32 M L M := by
    refine ⟨L,⟨?_,?_⟩,le_mul_of_one_le_right hM (le_add_of_nonneg_right (abs_nonneg _))⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  obtain ⟨f,hf,first,size,near⟩ := step reverse hx hxW
    (hN.trans (le_add_of_nonneg_right zero_le_one)) (by linarith only [hNear,hρ])
  obtain ⟨g,hg,last,final,_⟩ := step (!reverse) (first.1 t)
    (first.2.2.2 t right_mem_uIcc).1 (size.trans (add_le_add hN le_rfl))
    (near.trans (by linarith only [hNear]))
  refine ⟨g t,⟨f,g,M,M,hf,hg.symm,rfl,hM,hM,hPrice,hPrice,first,last⟩,?_⟩
  change B x ≤ R at hN
  change B (g t) ≤ R+2
  linarith only [final,size,hN]

/-- At the minimal label order the two unit turns spend at most
one unit each, with one more label power than the joint graph. -/
theorem newton_arc_turns {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {η Ec δ a : ℝ}
      {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ {P : Set Amp}, (∀ p ∈ P, X 2 p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {R : ℝ}, 0 < R → ∀ {m : ℕ}, 160 ≤ m →
      ∃ ρ > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {x : Amp}, Amplitude x → (∀ k, Amplitude (weightAmp (labelWeight k) x)) →
        normAmp (weightAmp (labelWeight (m+m+1)) x) ≤ R →
        (∃ q ∈ P, xNorm 2 (toEnergy c x - q) ≤ ρ) →
        ∀ (reverse : Bool) (rate : ℕ → ℝ), ∃ y : Amp,
          NewtonProfileTurns c (Y.A true) W rate M ε L ((m+m:ℕ):ℝ) reverse x y ∧
          normAmp (weightAmp (labelWeight (m+m+1)) y) ≤ R+2 := by
  filter_upwards [newton_arc_turns_high c cube] with j₀ turns
  intro W visible η Ec δ a Z Y hδ ha P hP hCompact R hR m hm
  exact turns Y hδ ha hP hCompact hR hm le_rfl

end QG.Scalar.Fields

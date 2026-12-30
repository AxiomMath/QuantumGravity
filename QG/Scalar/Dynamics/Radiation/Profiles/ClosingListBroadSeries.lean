import QG.Scalar.Fields.Newton.Profiles.NewtonColourRow
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadNear

/-! A bounded-energy column of the Newton colour row agrees with its exact energy clipping. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering QG.Scalar.Fields
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The number cutoff is already present in the row, and an energy window
containing the input and the largest dated-shell transfer gives the same column. -/
theorem broad_series_clip {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {H : ℕ → Op completedHilbert}
    (masks : ∀ i, NewtonColourMask c (B i)) (row : NewtonColourAt w U B keep H)
    (n : ℕ) {D : ℝ} {v : completedHilbert.E} (hv : boundedEnergy (base c) D v)
    {A : ℝ} (ha : D + 2*w.C₁ ≤ A) :
    let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let Q : Op completedHilbert := (base c).F.energy.P (Iic A)
    (Q * H n * Q) (P v) = H n v := by
  intro P Q
  let E : Spectrum completedHilbert := (base c).F.energy
  let clip (l : ℕ) : Op completedHilbert := E.P (Iic (l : ℝ)) * H n * E.P (Iic (l : ℝ))
  let term (l : ℕ) (u : completedHilbert.E) (i : ℕ) :=
    if keep i then B i (w.datedShell completedSectors (U l) i (B i u)) else 0
  have hSum (l : ℕ) (u : completedHilbert.E) : HasSum (term l (P u)) (clip l u) := by
    have h := row.window l (Nat.cast_nonneg _) n
    unfold NewtonColourWindowSum at h
    have applied := (ContinuousLinearMap.apply ℂ completedHilbert.E u).hasSum h
    refine applied.congr_fun fun i => ?_
    change term l (P u) i =
      (if keep i then B i * w.datedShell completedSectors (U l) i * B i * P else 0) u
    by_cases hi : keep i
    · simp only [term, ite_eq_left hi, mul_apply_eq_comp]
    · simp only [term, ite_eq_right hi, zero_apply]
  have hCount (u : completedHilbert.E) : H n (P u) = H n u := by
    have hPP : P (P u) = P u := by
      change ((base c).F.number.P (Iic (n : ℝ)) * (base c).F.number.P (Iic (n : ℝ))) u = P u
      rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
      rfl
    apply tendsto_nhds_unique (row.strong n (P u))
    refine (row.strong n u).congr fun l => ?_
    have h := hSum l (P u)
    rw [hPP] at h
    exact (hSum l u).unique h
  have hInput : boundedEnergy (base c) D (P v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) n D).eq.symm v).trans
      (congrArg P hv)
  have hMask (i : ℕ) {d : ℝ} {u : completedHilbert.E} (hu : boundedEnergy (base c) d u) :
      boundedEnergy (base c) d (B i u) :=
    (DFunLike.congr_fun ((masks i).energy (measurableSet_Iic (a := d))).eq.symm u).trans
      (congrArg (B i) hu)
  have hC₁ : 0 ≤ w.C₁ := (mul_nonneg (by norm_num) c.quantum.le).trans w.energy
  have hTerm (l i : ℕ) : Q (term l (P v) i) = term l (P v) i := by
    have hWidth : w.C₁ / (2 : ℝ)^(w.d+i) ≤ w.C₁ :=
      div_le_self hC₁ (one_le_pow₀ (by norm_num))
    have hCeiling : D + 2*(w.C₁ / (2 : ℝ)^(w.d+i)) ≤ A := by linarith
    by_cases hi : keep i
    · simp only [term, ite_eq_left hi]
      exact hMask i (boundedEnergy_mono hCeiling (broad_dated_energy w (U l) i (hMask i hInput)))
    · simp only [term, ite_eq_right hi, map_zero]
  have hLim : Tendsto (fun l => clip l v) atTop (𝓝 (H n v)) := row.strong n v
  have hOut : Q (H n v) = H n v := by
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp hLim)
    refine hLim.congr fun l => ?_
    exact (hSum l v).unique ((Q.hasSum (hSum l v)).congr_fun fun i => (hTerm l i).symm)
  have hIn : Q (P v) = P v := boundedEnergy_mono (by linarith : D ≤ A) hInput
  simpa only [mul_apply_eq_comp, hIn, hCount] using hOut

end QG.Scalar.Dynamics.Radiation

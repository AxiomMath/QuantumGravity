import QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.Fields.Returns.Sharp.SharpReturnDomain
import QG.Scalar.Fields.Returns.Laws.ChargeGraph

/-! Consuming weighted row tests for the exact two-kick history. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

def sharpScale (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem sharpScale_top : Tendsto sharpScale atTop atTop :=
  tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop

private theorem sharpScale_pos (n : ℕ) : 0 < sharpScale n := by
  unfold sharpScale
  positivity

def sharpStrength (large : Bool) (n : ℕ) : ℝ :=
  (sharpScale n) ^ (if large then -(1 / 4 : ℝ) else -1)

private theorem sharpStrength_small (large : Bool) : SmallSignal sharpScale (sharpStrength large) := by
  refine ⟨sharpScale_top, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · cases large
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp sharpScale_top
    · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp sharpScale_top
  · exact Eventually.of_forall fun n => (Real.rpow_pos_of_pos (sharpScale_pos n) _).ne'

private theorem sharpCount_formula (large : Bool) (n : ℕ) :
    countScale sharpScale (sharpStrength large) n =
      sharpScale n ^ (if large then (1 / 2 : ℝ) else -1) := by
  have hp := sharpScale_pos n
  unfold countScale sharpStrength
  let p := if large then -(1 / 4 : ℝ) else -1
  change sharpScale n * (sharpScale n ^ p) ^ 2 = _
  calc
    _ = sharpScale n ^ (1 : ℝ) * sharpScale n ^ (p * 2) := by
      rw [Real.rpow_one, Real.rpow_mul hp.le, Real.rpow_ofNat]
    _ = sharpScale n ^ (1 + p * 2) := (Real.rpow_add hp _ _).symm
    _ = _ := by cases large <;> norm_num [p]

private theorem sharpCount_top : Tendsto (countScale sharpScale (sharpStrength true)) atTop atTop := by
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp sharpScale_top).congr
    fun n => (sharpCount_formula true n).symm

private theorem sharpCount_bounded : BoundedCounts sharpScale (sharpStrength false) := by
  refine ⟨1, fun n => ?_⟩
  simp only [sharpCount_formula, Bool.false_eq_true, ite_false, Real.rpow_neg_one]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

variable {c : Constants} {x : Realized c}

/-- The exact exit is the second displacement after the physical wait and
the first displacement, with no trailing wait. -/
theorem closingPulse_exit_apply (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (T L b : ℝ) (v : x.H.E) :
    exitRun w (closingPulse c T z hz) L b v =
      w.W ((L * b) • dilate L (-freeFlight T (amplitude c.hbar z)))
        (x.wait (L * T) (w.W ((L * b) • dilate L (amplitude c.hbar z)) v)) := by
  have hzero (v : x.H.E) : x.wait 0 v = v := by
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  have hdilate (f : Amp) : dilate L (b • f) = b • dilate L f := by
    funext k a
    simp only [dilate, Pi.smul_apply, Complex.real_smul]
    ring
  have hrefl : (LinearIsometryEquiv.refl ℂ x.H.E) v = v := rfl
  simp only [exitRun, closingPulse, scaled, run, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, LinearIsometryEquiv.trans_apply,
    hrefl, mul_zero, hzero, amplitude_smul_label,
    cancelPulse_amplitude, hdilate, mul_smul]

/-- The two physical exit coordinates used for the charge and outgoing tests. -/
def sharpPhysicalExit (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (large : Bool) (n : ℕ) (T : ℝ) : Op x.H :=
  let L := sharpScale n
  let b := sharpStrength large n
  let U := exitRun w (closingPulse c T z hz) L b
  let V := (x.F.scaling L).trans U
  if large then unitaryOp V else unitaryOp (V.trans (x.F.scaling L).symm)

/-- Charge uses the true energy and the outgoing comparison uses the free energy. -/
def sharpOutputEnergy (x : Realized c) (large : Bool) : Spectrum x.H :=
  if large then x.D.energy else x.F.energy

private theorem neg_largeCharge_of_exitDomain (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (T : ℝ) (r : Amp) (v : x.H.E)
    (hv : ∀ n, sharpPhysicalExit w z hz true n T v ∉ (x.D.energy.power 1).domain) :
    ¬ LargeCharge w (closingPulse c T z hz) r sharpScale (sharpStrength true) v := by
  intro h
  obtain ⟨n, hn⟩ := (h 1 zero_lt_one).exists
  obtain ⟨u, hu, _⟩ := hn.1
  apply hv n
  rw [powerOneDomain]
  exact hu.choose

private theorem neg_outgoing_of_exitDomain (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (T : ℝ) (r : Amp) (m : ℝ)
    (v : x.H.E) (γ : ℕ → ℝ)
    (hv : ∀ n, sharpPhysicalExit w z hz false n T v ∉ (x.F.energy.power m).domain)
    (hfree : ∀ n, x.F.D (countScale sharpScale (sharpStrength false) n • r)
      (x.F.free T v) ∈ (x.F.energy.power m).domain) :
    ¬ Outgoing w (closingPulse c T z hz) r sharpScale (sharpStrength false) γ m v := by
  intro h
  obtain ⟨n, hn⟩ := (h 1 zero_lt_one).exists
  rw [closingPulse_duration] at hn
  obtain ⟨u, hu, _⟩ := hn
  have hsum := (x.F.energy.power m).domain.add_mem hu.choose (hfree n)
  change cis (-γ n) • sharpPhysicalExit w z hz false n T v -
      x.F.D (countScale sharpScale (sharpStrength false) n • r) (x.F.free T v) +
      x.F.D (countScale sharpScale (sharpStrength false) n • r) (x.F.free T v) ∈
      (x.F.energy.power m).domain at hsum
  rw [sub_add_cancel] at hsum
  have hne : cis (-γ n) ≠ 0 := Complex.exp_ne_zero _
  exact hv n (by simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
    (x.F.energy.power m).domain.smul_mem (cis (-γ n))⁻¹ hsum)

/-- Assemble the physical sharpness clauses from dense weighted row tests for
the two strengths of the same annular two-kick family. The ordinary comparison
uses an incoming order at least `m`, which still lies below `5*m/3`. -/
theorem sharpReturns_of_closingPulse_graphTests (w : Field x) (B : Canonical.Background x)
    (z : Label) (hz : Annular (amplitude c.hbar z)) {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0)
    (hcont : ∀ large n (v : x.H.E), Continuous fun t : s => sharpPhysicalExit w z hz large n t v)
    (hlarge : ∀ (large : Bool) (j p : ℝ), 0 < j → 0 ≤ p → p < 5*j/3 →
      ∀ n N : ℕ, Dense {t : s | ∃ v u, Graph (x.F.energy.power p) v u ∧
        ¬ (sharpOutputEnergy x large).graphBound j
          (sharpPhysicalExit w z hz large n t v) ((N : ℝ) * ‖u‖)})
    (hordinary : ∀ t ∈ s, ∀ r, Canonical.ReturnWave B (closingPulse c t z hz) r →
      ∀ m > (0 : ℝ), ∀ ν : ℝ, ∀ v ∈ (x.F.energy.power m).domain,
        x.F.D (ν • r) (x.F.free t v) ∈ (x.F.energy.power m).domain) :
    Canonical.SharpReturns w B := by
  have hF := (freeOrbit x.F c.quantum).positive
  have hselect (large : Bool) {p j : ℝ} (hj : 0 < j) (hp : 0 ≤ p) (hpj : p < 5*j/3) :
      ∃ (t : s) (v : x.H.E), v ∈ (x.F.energy.power p).domain ∧
        ∀ n, sharpPhysicalExit w z hz large n t v ∉ ((sharpOutputEnergy x large).power j).domain := by
    obtain ⟨t, v, _, hv, hbad⟩ := returnSharp_fixedDuration x.F.energy hF hp
      (fun _ : ℕ => sharpOutputEnergy x large) (fun _ => j) hs hne hpos
      (fun n t => sharpPhysicalExit w z hz large n t) (hcont large) (hlarge large j p hj hp hpj)
    exact ⟨t,v,hv,hbad⟩
  constructor
  · intro q hq
    obtain ⟨t, v, hv, hbad⟩ := hselect true (p := q) (j := 1) zero_lt_one hq.1 (by
      simpa only [mul_one] using hq.2)
    let d := closingPulse c t z hz
    have hd : closing c d := closingPulse_closing c t z hz
    obtain ⟨r, hr⟩ := returnWave_of_closing B d hd
    exact ⟨d, r, sharpScale, sharpStrength true, hd, hr, sharpStrength_small true,
      sharpCount_top, v, hv, neg_largeCharge_of_exitDomain w z hz t r v hbad⟩
  · intro m hm q hq
    let p := max q m
    have hp : 0 ≤ p := hm.le.trans (le_max_right _ _)
    have hpj : p < 5*m/3 := max_lt hq.2 (by linarith)
    obtain ⟨t, v, hv, hbad⟩ := hselect false hm hp hpj
    let d := closingPulse c t z hz
    have hd : closing c d := closingPulse_closing c t z hz
    obtain ⟨r, hr⟩ := returnWave_of_closing B d hd
    refine ⟨d, r, sharpScale, sharpStrength false, hd, hr, sharpStrength_small false,
      sharpCount_bounded, fun γ => ⟨v, powerDomainAnti hF (le_max_left q m) hv, ?_⟩⟩
    exact neg_outgoing_of_exitDomain w z hz t r m v γ hbad fun n =>
      hordinary t t.property r hr m hm _ v (powerDomainAnti hF (le_max_right q m) hv)

end QG.Scalar.Fields

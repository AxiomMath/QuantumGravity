import QG.Canonical.MarkRead
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Laboratory.Controls.LabTerminalLocality
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! The two lines on each addressed oscillator generate its bounded disk matrix units. -/

noncomputable section
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.MarkRead QG.Boson QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}

private theorem mark_pair_smul_im_zero {u f : Amp} (h : (pairAmp u f).im = 0) (r : ℝ) :
    (pairAmp u (r • f)).im = 0 := by
  change (pairAmp u ((r : ℂ) • f)).im = 0
  rw [pair_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h]
  ring

set_option maxHeartbeats 1000000 in
/-- The disk matrix units act on displaced number columns and leave every
other occupation and the entire oscillator multiplicity in place. -/
theorem station_mark_units_exists (T : OscFrame w k.Ports) (d : Fin 5)
    (M : Algebra x.H) (hM : ∃ G : Algebra x.H, M = generated G)
    (hLines : ∀ (i : DiskPorts k d) (r : ℝ),
      unitaryOp (w.W (r • T.q i.val)) ∈ M ∧ unitaryOp (w.W (r • T.p i.val)) ∈ M)
    {u : Amp} (hu : Amplitude u)
    (hPair : ∀ i : DiskPorts k d, (pairAmp u (T.q i.val)).im = 0 ∧
      (pairAmp u (T.p i.val)).im = 0)
    (a b : DiskPorts k d → ℕ) :
    ∃ X ∈ M, ∀ n v, X (w.W u (T.V n v)) =
      if ∀ i : DiskPorts k d, n i.val = b i then
        w.W u (T.V (fun j => if hj : j.2.2 = d then a ⟨j, hj⟩ else n j) v)
      else 0 := by
  let : DecidableEq k.Ports := Classical.decEq _
  let I : Finset k.Ports := Finset.univ.filter (fun j => j.2.2 = d)
  have hI (i : k.Ports) : i ∈ I ↔ i.2.2 = d := by simp [I]
  let e := Equiv.piEquivPiSubtypeProd (fun j : k.Ports => j.2.2 = d) (fun _ => ℕ)
  let selected (n : k.Ports → ℕ) : DiskPorts k d → ℕ := fun i => n i.val
  have hSelected (n : k.Ports → ℕ) : (e n).1 = selected n := rfl
  obtain ⟨G⟩ := stationColumnFactor_exists T.toColumns e
  let basis := stationCountBasis (DiskPorts k d → ℕ)
  let X : Op x.H := G.split.left.pull (outer (basis a) (basis b))
  let put (n : k.Ports → ℕ) (j : k.Ports) := if hj : j.2.2 = d then a ⟨j, hj⟩ else n j
  have hputA (n : k.Ports → ℕ) : (e (put n)).1 = a := by
    funext i
    change (if hi : i.val.2.2 = d then a ⟨i.val, hi⟩ else n i.val) = a i
    rw [dite_eq_left i.property]
  have hputR (n : k.Ports → ℕ) : (e (put n)).2 = (e n).2 := by
    funext i
    change (if hi : i.val.2.2 = d then a ⟨i.val, hi⟩ else n i.val) = n i.val
    rw [dite_eq_right i.property]
  have hAction (n : k.Ports → ℕ) (v : T.rem.E) :
      X (T.V n v) = if b = selected n then T.V (put n) v else 0 := by
    change G.split.left.pull (outer (basis a) (basis b)) (T.V n v) = _
    rw [← G.column n v, G.split.first, outer, InnerProductSpace.rankOne_apply]
    change G.split.pair (⟪basis b, basis ((e n).1)⟫_ℂ • basis a) _ = _
    rw [stationBasis_inner, hSelected n]
    by_cases h : b = selected n
    · rw [ite_eq_left h, one_smul, ite_eq_left h, ← G.column (put n) v, hputA, hputR]
    · rw [ite_eq_right h, zero_smul, ite_eq_right h]
      exact map_zero (QG.Witness.pairWith G.split _)
  let coeff (n m : k.Ports → ℕ) : ℂ :=
    if selected n = a ∧ b = selected m then 1 else 0
  have hMatrix (n m : k.Ports → ℕ) (v z : T.rem.E) :
      ⟪T.V n v, X (T.V m z)⟫_ℂ =
        if ∀ i ∉ I, n i = m i then
          coeff (fun i => if i ∈ I then n i else 0) (fun i => if i ∈ I then m i else 0) *
            ⟪v, z⟫_ℂ
        else 0 := by
    have hkeep (j : k.Ports → ℕ) : selected (fun i => if i ∈ I then j i else 0) = selected j := by
      funext i
      exact ite_eq_left ((hI i.val).mpr i.property)
    have hrest : ((e n).2 = (e m).2) ↔ ∀ i ∉ I, n i = m i := by
      refine ⟨fun h i hi => congrFun h ⟨i, fun hd => hi ((hI i).mpr hd)⟩, ?_⟩
      exact fun h => funext fun i => h i.val (fun hi => i.property ((hI i.val).mp hi))
    rw [hAction]
    by_cases hB : b = selected m
    · rw [ite_eq_left hB, ← G.column n v, ← G.column (put m) z, G.split.inner,
        G.restSplit.inner, hputA, hputR, hSelected n, stationBasis_inner, stationBasis_inner]
      simp only [coeff, hkeep, hB, and_true, ← hrest]
      by_cases hA : selected n = a <;> by_cases hR : (e n).2 = (e m).2 <;> simp [hA, hR]
    · simp [coeff, hkeep, hB]
  have hComm (B : Op x.H)
      (hB : ∀ i : DiskPorts k d, (∀ r : ℝ, Commute B (unitaryOp (w.W (r • T.q i.val)))) ∧
        (∀ r : ℝ, Commute B (unitaryOp (w.W (r • T.p i.val))))) :
      Commute X B := by
    refine labAddressedMatrix_commutes T X B I (fun i hi => hB ⟨i, (hI i).mp hi⟩) coeff ?_
    intro n m v z
    rw [hMatrix]
    split_ifs <;> rfl
  refine ⟨X, ?_, fun n v => ?_⟩
  · obtain ⟨M₀, rfl⟩ := hM
    intro B hB
    exact hComm B fun i => ⟨fun r => ((hLines i r).1 B hB).symm,
      fun r => ((hLines i r).2 B hB).symm⟩
  · have hC := hComm (unitaryOp (w.W u)) fun i =>
      ⟨fun r => fixed_mark_commute w hu (QG.Scalar.Fields.line_valid (T.skew.1 i.val).1 r)
          (mark_pair_smul_im_zero (hPair i).1 r),
        fun r => fixed_mark_commute w hu (QG.Scalar.Fields.line_valid (T.skew.1 i.val).2 r)
          (mark_pair_smul_im_zero (hPair i).2 r)⟩
    have hEq : X (w.W u (T.V n v)) = w.W u (X (T.V n v)) :=
      DFunLike.congr_fun hC.eq (T.V n v)
    have hMatch : (b = selected n) ↔ ∀ i : DiskPorts k d, n i.val = b i :=
      ⟨fun h i => (congrFun h i).symm, fun h => funext fun i => (h i).symm⟩
    rw [hEq, hAction]
    by_cases h : b = selected n
    · rw [ite_eq_left h, ite_eq_left (hMatch.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hMatch.mpr h)]
      exact map_zero (w.W u)

end QG.Scalar.Measurements.Stations

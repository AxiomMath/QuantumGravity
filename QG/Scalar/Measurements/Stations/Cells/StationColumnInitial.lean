import QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTimeJoint
import QG.Scalar.Measurements.Stations.Cells.StationColumnTaylor
import QG.Scalar.Measurements.Stations.Cells.StationColumnCone

/-! A finite Taylor lift of polar Cauchy data on the equator. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private wavePartial wavePartial_smooth wavePartial_eventuallyZero
  from QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet
open private stationColumn_spaceJet from QG.Scalar.Measurements.Stations.Cells.StationColumnJet
open private stationWaveTime_zero stationWaveTime_succ' stationWaveTime_slice stationWaveTime_mul
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private columnFDeriv_apply from QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
open private timeJet_contDiff from QG.Scalar.Measurements.Stations.Cells.StationCellZeroTime
open private columnOperator_sub from QG.Scalar.Measurements.Stations.Cells.StationColumnCone

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem columnInitial_time {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    angularSliceDeriv u = wavePartial (1,0) u :=
  funext fun z => angularSliceDeriv_eq (hu.differentiable (by simp) z)

private theorem columnInitial_space {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    radialSliceDeriv u = wavePartial (0,1) u :=
  funext fun z => radialSliceDeriv_eq (hu.differentiable (by simp) z)

private theorem columnInitial_operator (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {W : ℝ × ℝ → Fin 2 → ℝ} (hW : ContDiff ℝ ∞ W) (i : Fin 2) :
    (fun p => stationPolarOperator A V W p i) = fun p =>
      wavePartial (1,0) (wavePartial (1,0) (fun q => W q i)) p -
        wavePartial (0,1) (wavePartial (0,1) (fun q => W q i)) p +
      ∑ j, (2 * (A p i j *
        (wavePartial (0,1) (fun q => W q j) p - wavePartial (1,0) (fun q => W q j) p)) +
        V p i j * W p j) := by
  have hi := contDiff_pi.mp hW i
  have ht : angularSliceDeriv (angularSliceDeriv (fun q => W q i)) =
      wavePartial (1,0) (wavePartial (1,0) (fun q => W q i)) := by
    rw [columnInitial_time hi, columnInitial_time (wavePartial_smooth hi _)]
  have hx : radialSliceDeriv (radialSliceDeriv (fun q => W q i)) =
      wavePartial (0,1) (wavePartial (0,1) (fun q => W q i)) := by
    rw [columnInitial_space hi, columnInitial_space (wavePartial_smooth hi _)]
  funext p
  rw [stationColumnEntry A V (hW.contDiffAt.of_le (by simp)) i]
  simp only [stationWaveResidual, ht, hx, wavePartial, Pi.zero_apply, zero_mul, add_zero]

private theorem columnInitial_residualSmooth
    {A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j))
    (hV : ∀ i j, ContDiff ℝ ∞ (fun p => V p i j))
    {W : ℝ × ℝ → Fin 2 → ℝ} (hW : ContDiff ℝ ∞ W) (i : Fin 2) :
    ContDiff ℝ ∞ (fun p => stationPolarOperator A V W p i) := by
  rw [columnInitial_operator A V hW i]
  let hw := contDiff_pi.mp hW
  refine ((wavePartial_smooth (wavePartial_smooth (hw i) _) _).sub
    (wavePartial_smooth (wavePartial_smooth (hw i) _) _)).add (ContDiff.sum fun j _ => ?_)
  exact (contDiff_const.mul ((hA i j).mul
    ((wavePartial_smooth (hw j) _).sub (wavePartial_smooth (hw j) _)))).add ((hV i j).mul (hw j))

private theorem columnInitial_residualZero
    (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {W : ℝ × ℝ → Fin 2 → ℝ} (hW : ContDiff ℝ ∞ W)
    {e : ℝ} (hOff : ∀ p : ℝ × ℝ, p.2 < e → W p = 0)
    (i : Fin 2) (p : ℝ × ℝ) (hp : p.2 < e) :
    stationPolarOperator A V W p i = 0 := by
  have hGerm (j : Fin 2) : (fun q => W q j) =ᶠ[𝓝 p] 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    rw [hOff q hq]
    rfl
  have hFirst (j : Fin 2) (d : ℝ × ℝ) : wavePartial d (fun q => W q j) p = 0 :=
    (wavePartial_eventuallyZero (hGerm j) d).eq_of_nhds
  have hSecond (d : ℝ × ℝ) : wavePartial d (wavePartial d (fun q => W q i)) p = 0 :=
    (wavePartial_eventuallyZero (wavePartial_eventuallyZero (hGerm i) d) d).eq_of_nhds
  change (fun q => stationPolarOperator A V W q i) p = 0
  rw [columnInitial_operator A V hW i]
  simp only [hSecond, hFirst, hOff p hp, Pi.zero_apply, sub_self, mul_zero,
    add_zero, Finset.sum_const_zero]

private theorem columnInitial_jet
    {A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j))
    (hV : ∀ i j, ContDiff ℝ ∞ (fun p => V p i j))
    {W : ℝ × ℝ → Fin 2 → ℝ} (hW : ContDiff ℝ ∞ W) (k : ℕ)
    (hJets : ∀ i, ∀ j ≤ k+1, ∀ x, stationWaveTime (fun p => W p i) j (0,x) = 0)
    (i : Fin 2) (x : ℝ) :
    stationWaveTime (fun p => stationPolarOperator A V W p i) k (0,x) =
      stationWaveTime (fun p => W p i) (k+2) (0,x) := by
  let w (i : Fin 2) (p : ℝ × ℝ) := W p i
  let Dt := wavePartial (1,0)
  let Dx := wavePartial (0,1)
  let term (j : Fin 2) (p : ℝ × ℝ) :=
    2 * (A p i j * (Dx (w j) p - Dt (w j) p)) + V p i j * w j p
  have hw (i : Fin 2) : ContDiff ℝ ∞ (w i) := contDiff_pi.mp hW i
  have hDt (i : Fin 2) : ContDiff ℝ ∞ (Dt (w i)) := wavePartial_smooth (hw i) _
  have hDx (i : Fin 2) : ContDiff ℝ ∞ (Dx (w i)) := wavePartial_smooth (hw i) _
  have hSlice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
      ContDiffAt ℝ k (fun t => u (t,x)) 0 :=
    stationWaveTime_slice (p := (0,x)) (j := k) (hu.contDiffAt.of_le (by simp))
  have hTerm (j : Fin 2) : ContDiff ℝ ∞ (term j) :=
    (contDiff_const.mul ((hA i j).mul ((hDx j).sub (hDt j)))).add ((hV i j).mul (hw j))
  have hSpaceJet {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (l : ℕ)
      (hz : ∀ y, stationWaveTime u l (0,y) = 0) (y : ℝ) :
      stationWaveTime (Dx u) l (0,y) = 0 := by
    change iteratedDeriv l (fun t => wavePartial (0,1) u (t,y)) 0 = 0
    rw [stationColumn_spaceJet hu l 0 y]
    exact (show deriv (fun r => stationWaveTime u l (0,r)) y = 0 by
      rw [show (fun r => stationWaveTime u l (0,r)) = fun _ => 0 from funext hz, deriv_const])
  have hTimeJet (j : Fin 2) (l : ℕ) (hl : l ≤ k) :
      stationWaveTime (Dt (w j)) l (0,x) = 0 := by
    change stationWaveTime (wavePartial (1,0) (w j)) l (0,x) = 0
    rw [← columnInitial_time (hw j), ← stationWaveTime_succ']
    exact hJets j (l+1) (Nat.succ_le_succ hl) x
  have hProduct {a u : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
      (hz : ∀ l ≤ k, stationWaveTime u l (0,x) = 0) :
      stationWaveTime (fun p => a p * u p) k (0,x) = 0 := by
    rw [stationWaveTime_mul (p := (0,x)) (j := k) (ha.contDiffAt.of_le (by simp))
        (hu.contDiffAt.of_le (by simp)),
      hz k le_rfl, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun l hl => by
      rw [hz l (Nat.le_of_lt (Finset.mem_range.mp hl)), mul_zero, mul_zero]
  have hT (j : Fin 2) : stationWaveTime (term j) k (0,x) = 0 := by
    change iteratedDeriv k (fun t => 2 * (A (t,x) i j * (Dx (w j) (t,x) - Dt (w j) (t,x))) +
      V (t,x) i j * w j (t,x)) 0 = 0
    rw [iteratedDeriv_fun_add
      (hSlice (contDiff_const.mul ((hA i j).mul ((hDx j).sub (hDt j)))))
      (hSlice ((hV i j).mul (hw j))), iteratedDeriv_const_mul_field]
    have hDiff (l : ℕ) (hl : l ≤ k) :
        stationWaveTime (fun p => Dx (w j) p - Dt (w j) p) l (0,x) = 0 := by
      change iteratedDeriv l (fun t => Dx (w j) (t,x) - Dt (w j) (t,x)) 0 = 0
      rw [iteratedDeriv_fun_sub
        (stationWaveTime_slice (p := (0,x)) (j := l) ((hDx j).contDiffAt.of_le (by simp)))
        (stationWaveTime_slice (p := (0,x)) (j := l) ((hDt j).contDiffAt.of_le (by simp)))]
      exact sub_eq_zero.mpr ((hSpaceJet (hw j) l (hJets j l (hl.trans (Nat.le_succ _))) x).trans
        (hTimeJet j l hl).symm)
    have h₁ := hProduct (hA i j) ((hDx j).sub (hDt j)) hDiff
    have h₂ := hProduct (hV i j) (hw j) (fun l hl => hJets j l (hl.trans (Nat.le_succ _)) x)
    simpa only [stationWaveTime] using (congrArg₂ (fun a b : ℝ => 2*a+b) h₁ h₂).trans
      (by simp : 2*(0:ℝ)+0 = 0)
  have hRadial : stationWaveTime (Dx (Dx (w i))) k (0,x) = 0 :=
    hSpaceJet (hDx i) k (hSpaceJet (hw i) k (hJets i k (Nat.le_succ _))) x
  have hTime : stationWaveTime (Dt (Dt (w i))) k (0,x) = stationWaveTime (w i) (k+2) (0,x) := by
    have hFirst : Dt (w i) = angularSliceDeriv (w i) := (columnInitial_time (hw i)).symm
    have hSecond : Dt (Dt (w i)) = angularSliceDeriv (Dt (w i)) :=
      (columnInitial_time (hDt i)).symm
    rw [hSecond, ← stationWaveTime_succ', hFirst, ← stationWaveTime_succ']
  rw [columnInitial_operator A V hW i]
  change iteratedDeriv k (fun t => Dt (Dt (w i)) (t,x) - Dx (Dx (w i)) (t,x) +
    ∑ j, term j (t,x)) 0 = _
  rw [iteratedDeriv_fun_add
    ((hSlice (wavePartial_smooth (hDt i) _)).sub (hSlice (wavePartial_smooth (hDx i) _)))
    (ContDiffAt.sum fun j _ => hSlice (hTerm j)),
    iteratedDeriv_fun_sub (hSlice (wavePartial_smooth (hDt i) _))
      (hSlice (wavePartial_smooth (hDx i) _)),
    iteratedDeriv_fun_sum (fun j _ => hSlice (hTerm j))]
  change stationWaveTime (Dt (Dt (w i))) k (0,x) -
    stationWaveTime (Dx (Dx (w i))) k (0,x) + (∑ j, stationWaveTime (term j) k (0,x)) = _
  simp only [hTime, hRadial, hT, sub_zero, Finset.sum_const_zero, add_zero, w]

private theorem columnInitial_polynomial {e : ℝ} (d : ℕ) (F : Fin 2 → ℕ → ℝ → ℝ)
    (hF : ∀ i, ∀ j ≤ d, ContDiff ℝ ∞ (F i j))
    (hZero : ∀ i, ∀ j ≤ d, ∀ x < e, F i j x = 0) :
    ∃ W : ℝ × ℝ → Fin 2 → ℝ, ContDiff ℝ ∞ W ∧
      (∀ p : ℝ × ℝ, p.2 < e → W p = 0) ∧
      ∀ i, ∀ j ≤ d, ∀ x, stationWaveTime (fun p => W p i) j (0,x) = F i j x := by
  have hPolynomial (i : Fin 2) := stationCellTaylorPolynomial 0 d (F i) (hF i)
  choose w hw hOff hTrace using hPolynomial
  refine ⟨fun p i => w i p, contDiff_pi.mpr hw, ?_, hTrace⟩
  intro p hp
  funext i
  exact hOff i p (fun j hj => hZero i j hj p.2 hp)

/-- An equatorial lift with its residual extended by zero to nonnegative time. -/
theorem stationColumnInitial {e : ℝ} (he : 0 < e)
    {A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (fun z => A z i j) p)
    (hV : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (fun z => V z i j) p)
    {f v : ℝ → Fin 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hs : ∀ x < e, f x = 0 ∧ v x = 0) :
    ∃ (W : ℝ × ℝ → Fin 2 → ℝ) (g : Fin 2 → ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ W ∧ (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ t, W (t,0) = 0) ∧
      (∀ x, W (0,x) = f x ∧ fderiv ℝ W (0,x) (1,0) = v x) ∧
      (∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 ∨ p.2 < 0 → g i p = 0) ∧
      ∀ i, ∀ p : ℝ × ℝ, p.1 ≤ 0 → stationPolarOperator A V W p i = g i p := by
  -- The cutoff changes the coefficients only where every polynomial is locally zero.
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := Ioi (e/2)) (t := Ici e) isOpen_Ioi isClosed_Ici
    (fun _ hx => (half_lt_self he).trans_le hx)
  let A' (p : ℝ × ℝ) := χ p.2 • A p
  let V' (p : ℝ × ℝ) := χ p.2 • V p
  have hCut {c : ℝ × ℝ → ℝ} (hc : ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ c p) :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => χ p.2 * c p) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : 0 < p.2
    · exact (hχ.comp contDiff_snd).contDiffAt.mul (hc p hp)
    · have hLocal : (fun q : ℝ × ℝ => χ q.2 * c q) =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [continuous_snd.continuousAt.eventually
          (gt_mem_nhds ((le_of_not_gt hp).trans_lt (half_pos he)))] with q hq
        have hOff : χ q.2 = 0 :=
          Function.notMem_support.mp (fun h => hq.not_ge (hSupp ▸ h).le)
        rw [hOff, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hLocal
  have hA' (i j : Fin 2) : ContDiff ℝ ∞ (fun p => A' p i j) := hCut (hA i j)
  have hV' (i j : Fin 2) : ContDiff ℝ ∞ (fun p => V' p i j) := hCut (hV i j)
  let R (W : ℝ × ℝ → Fin 2 → ℝ) (i : Fin 2) (p : ℝ × ℝ) := stationPolarOperator A' V' W p i
  have hLift (n : ℕ) :
      ∃ W : ℝ × ℝ → Fin 2 → ℝ, ContDiff ℝ ∞ W ∧
        (∀ p : ℝ × ℝ, p.2 < e → W p = 0) ∧
        (∀ i x, stationWaveTime (fun p => W p i) 0 (0,x) = f x i ∧
          stationWaveTime (fun p => W p i) 1 (0,x) = v x i) ∧
        ∀ i, ∀ j < n, ∀ x, stationWaveTime (R W i) j (0,x) = 0 := by
    induction n with
    | zero =>
      let F (i : Fin 2) (j : ℕ) (x : ℝ) := if j = 0 then f x i else v x i
      have hF (i : Fin 2) (j : ℕ) (_ : j ≤ 1) : ContDiff ℝ ∞ (F i j) := by
        by_cases hj : j = 0
        · simpa only [F, ite_eq_left hj] using contDiff_pi.mp hf i
        · simpa only [F, ite_eq_right hj] using contDiff_pi.mp hv i
      obtain ⟨W, hW, hOff, hJet⟩ := columnInitial_polynomial 1 F hF (by
        intro i j _ x hx
        simp [F, (hs x hx).1, (hs x hx).2])
      refine ⟨W, hW, hOff, fun i x => ⟨?_, ?_⟩, fun _ j hj => (Nat.not_lt_zero j hj).elim⟩
      · simpa only [F, ite_eq_left rfl] using hJet i 0 (by decide) x
      · simpa [F] using hJet i 1 le_rfl x
    | succ n ih =>
      obtain ⟨W, hW, hOff, hData, hJets⟩ := ih
      let F (i : Fin 2) (j : ℕ) (x : ℝ) :=
        if j = n+2 then stationWaveTime (R W i) n (0,x) else 0
      have hF (i : Fin 2) (j : ℕ) (_ : j ≤ n+2) : ContDiff ℝ ∞ (F i j) := by
        by_cases hj : j = n+2
        · have hR := timeJet_contDiff (columnInitial_residualSmooth hA' hV' hW i) n
          have hLine : ContDiff ℝ ∞ (fun x : ℝ => ((0:ℝ),x)) :=
            contDiff_const.prodMk contDiff_id
          simp only [F, ite_eq_left hj]
          exact hR.comp hLine
        · simp only [F, ite_eq_right hj]
          exact contDiff_const
      have hFZero (i : Fin 2) (j : ℕ) (_ : j ≤ n+2) (x : ℝ) (hx : x < e) : F i j x = 0 := by
        have hR : (fun t : ℝ => R W i (t,x)) = 0 := funext fun t =>
          columnInitial_residualZero A' V' hW hOff i (t,x) hx
        have hJet : stationWaveTime (R W i) n (0,x) = 0 := by
          change iteratedDeriv n (fun t => R W i (t,x)) 0 = 0
          rw [hR, iteratedDeriv_const_zero]
        simp [F, hJet]
      obtain ⟨P, hP, hPOff, hPJet⟩ := columnInitial_polynomial (n+2) F hF hFZero
      let U (p : ℝ × ℝ) := W p - P p
      have hU : ContDiff ℝ ∞ U := hW.sub hP
      have hJetSub {w p : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
          (j : ℕ) (x : ℝ) :
          stationWaveTime (fun z => w z - p z) j (0,x) =
            stationWaveTime w j (0,x) - stationWaveTime p j (0,x) :=
        iteratedDeriv_fun_sub
          (stationWaveTime_slice (p := (0,x)) (j := j) (hw.contDiffAt.of_le (by simp)))
          (stationWaveTime_slice (p := (0,x)) (j := j) (hp.contDiffAt.of_le (by simp)))
      refine ⟨U, hU, fun p hp => by simp [U, hOff p hp, hPOff p hp], ?_, ?_⟩
      · intro i x
        have hSub (j : ℕ) :
            stationWaveTime (fun p => U p i) j (0,x) =
              stationWaveTime (fun p => W p i) j (0,x) - stationWaveTime (fun p => P p i) j (0,x) :=
          hJetSub (contDiff_pi.mp hW i) (contDiff_pi.mp hP i) j x
        constructor
        · rw [hSub, (hData i x).1, hPJet i 0 (by omega)]
          simp [F]
        · rw [hSub, (hData i x).2, hPJet i 1 (by omega)]
          simp [F]
      · intro i j hj x
        have hSub : R U i = fun p => R W i p - R P i p := by
          funext p
          exact congrFun (columnOperator_sub A' V' (hW.contDiffAt.of_le (by simp))
            (hP.contDiffAt.of_le (by simp))) i
        rw [hSub, hJetSub (columnInitial_residualSmooth hA' hV' hW i)
          (columnInitial_residualSmooth hA' hV' hP i)]
        have hPZero (i' : Fin 2) (l : ℕ) (hl : l ≤ j+1) (y : ℝ) :
            stationWaveTime (fun p => P p i') l (0,y) = 0 := by
          rw [hPJet i' l (by omega)]
          simp [F, show l ≠ n+2 by omega]
        rw [columnInitial_jet hA' hV' hP j hPZero i x, hPJet i (j+2) (by omega)]
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with hEq | hLt
        · subst j
          simp [F, R]
        · rw [hJets i j hLt x]
          simp [F, hLt.ne]
  obtain ⟨W, hW, hOff, hData, hJets⟩ := hLift 3
  have hActual (i : Fin 2) (p : ℝ × ℝ) : stationPolarOperator A V W p i = R W i p := by
    by_cases hp : p.2 < e
    · exact (columnInitial_residualZero A V hW hOff i p hp).trans
        (columnInitial_residualZero A' V' hW hOff i p hp).symm
    · have hχp : χ p.2 = 1 := (hOne p.2).mp (le_of_not_gt hp)
      simp only [R, stationPolarOperator, A', V', hχp, one_smul]
  let g (i : Fin 2) := stationCellZeroTime 0 (R W i)
  refine ⟨W, g, hW, ?_, fun t => hOff (t,0) he, ?_, ?_, ?_⟩
  · intro i
    exact (stationCellZeroTime_joint (d := 2) (columnInitial_residualSmooth hA' hV' hW i)
      (fun j hj x => hJets i j (Nat.lt_succ_of_le hj) x)).1
  · intro x
    constructor
    · funext i
      simpa only [stationWaveTime_zero] using (hData i x).1
    · funext i
      rw [← columnFDeriv_apply (hW.differentiable (by simp) (0,x)),
        ← angularSliceDeriv_eq ((contDiff_pi.mp hW i).differentiable (by simp) (0,x))]
      simpa only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv] using (hData i x).2
  · intro i p hp
    rcases hp with ht | hr
    · exact ite_eq_right ht.not_gt
    · change (if p.1 < 0 then R W i p else 0) = 0
      have hz : R W i p = 0 := columnInitial_residualZero A' V' hW hOff i p (hr.trans he)
      rw [hz, ite_self]
  · intro i p hp
    rw [hActual]
    rcases hp.eq_or_lt with hEq | hLt
    · have hP : p = (0,p.2) := Prod.ext hEq rfl
      rw [hP]
      simpa only [g, stationCellZeroTime, lt_irrefl, ite_false, stationWaveTime_zero] using
        hJets i 0 (by decide) p.2
    · exact (ite_eq_left hLt).symm

end QG.Scalar.Measurements.Stations

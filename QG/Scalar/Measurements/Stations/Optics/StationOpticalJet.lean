import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

/-! Null derivatives of the coordinates of two meeting reflected rays. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Both null directions increase the date, and their radius slopes are the signed ray speeds. -/
theorem stationOpticalJet {p : ℝ × ℝ} {F : ℝ × ℝ → ℝ × ℝ} {R v : ℝ × ℝ → ℝ}
    (hF : DifferentiableAt ℝ F p)
    (hG : ∀ᶠ q in 𝓝 p, R (q.1+q.2,(F q).1) = (F q).2 ∧ R (q.1-q.2,(F q).1) = -(F q).2)
    (hR : ∀ r ∈ ({p.1+p.2,p.1-p.2} : Set ℝ), DifferentiableAt ℝ R (r,(F p).1) ∧
      0 < deriv (fun s => R (s,(F p).1)) r ∧ 0 < v ((F p).1,R (r,(F p).1)) ∧
      HasDerivAt (fun t => R (r,t)) (-v ((F p).1,R (r,(F p).1))) (F p).1) :
    let A := fderiv ℝ F p (1,1)
    let B := fderiv ℝ F p (1,-1)
    0 < A.1 ∧ 0 < B.1 ∧ A.2 = v ((F p).1,-(F p).2)*A.1 ∧ B.2 = -v (F p)*B.1 := by
  let date := (F p).1
  let rPlus := p.1+p.2
  let rMinus := p.1-p.2
  let radiusSlope (r : ℝ) := deriv (fun s => R (s,date)) r
  let speed (r : ℝ) := v (date,R (r,date))
  have hPlus : rPlus ∈ ({p.1+p.2,p.1-p.2} : Set ℝ) := by simp [rPlus]
  have hMinus : rMinus ∈ ({p.1+p.2,p.1-p.2} : Set ℝ) := by simp [rMinus]
  have hEval (r : ℝ) (hr : r ∈ ({p.1+p.2,p.1-p.2} : Set ℝ)) (w : ℝ × ℝ) :
      fderiv ℝ R (r,date) w = w.1 * radiusSlope r - w.2 * speed r := by
    have hDiff := (hR r hr).1.hasFDerivAt
    have hRadius : HasDerivAt (fun s => (s,date)) (1,0) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r date)
    have hDate : HasDerivAt (fun s => (r,s)) (0,1) date :=
      (hasDerivAt_const date r).prodMk (hasDerivAt_id' date)
    have hRadiusDeriv : fderiv ℝ R (r,date) (1,0) = radiusSlope r :=
      (hDiff.comp_hasDerivAt r hRadius).deriv.symm
    have hDateDeriv : fderiv ℝ R (r,date) (0,1) = -speed r :=
      (hDiff.comp_hasDerivAt date hDate).deriv.symm.trans (hR r hr).2.2.2.deriv
    have hBasis : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    calc
      fderiv ℝ R (r,date) w = w.1 * radiusSlope r + w.2 * (-speed r) := by
        conv_lhs => rw [hBasis, map_add, map_smul, map_smul, hRadiusDeriv, hDateDeriv]
        simp only [smul_eq_mul]
      _ = _ := by ring
  have hChain (w : ℝ × ℝ) :
      (w.1+w.2) * radiusSlope rPlus - (fderiv ℝ F p w).1 * speed rPlus =
        (fderiv ℝ F p w).2 ∧
      (w.1-w.2) * radiusSlope rMinus - (fderiv ℝ F p w).1 * speed rMinus =
        -(fderiv ℝ F p w).2 := by
    let line (s : ℝ) := p + s • w
    have hLine : HasDerivAt line w 0 := by
      simpa only [line, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p)
    have hLine₀ : line 0 = p := by simp [line]
    have hImage := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hLine₀.symm
    have hDate := hImage.hasFDerivAt.fst.hasDerivAt
    have hRadius := hImage.hasFDerivAt.snd.hasDerivAt
    have hLine₁ := hLine.hasFDerivAt.fst.hasDerivAt
    have hLine₂ := hLine.hasFDerivAt.snd.hasDerivAt
    have hPos := ((hR rPlus hPlus).1.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hLine₁.add hLine₂).prodMk hDate) (by simp [hLine₀, rPlus]))
    have hNeg := ((hR rMinus hMinus).1.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hLine₁.sub hLine₂).prodMk hDate) (by simp [hLine₀, rMinus]))
    have hNear := hLine.continuousAt.tendsto
    rw [hLine₀] at hNear
    have hEq := hNear.eventually hG
    have hPosEq := hPos.unique (hRadius.congr_of_eventuallyEq (hEq.mono fun _ h => h.1))
    have hNegEq := hNeg.unique (hRadius.neg.congr_of_eventuallyEq (hEq.mono fun _ h => h.2))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using
      And.intro ((hEval rPlus hPlus _).symm.trans hPosEq) ((hEval rMinus hMinus _).symm.trans hNegEq)
  let A := fderiv ℝ F p (1,1)
  let B := fderiv ℝ F p (1,-1)
  change 0 < A.1 ∧ 0 < B.1 ∧ A.2 = v (date,-(F p).2)*A.1 ∧ B.2 = -v (F p)*B.1
  have hA := hChain (1,1)
  have hB := hChain (1,-1)
  change ((1 : ℝ)+1) * radiusSlope rPlus - A.1 * speed rPlus = A.2 ∧
      ((1 : ℝ)-1) * radiusSlope rMinus - A.1 * speed rMinus = -A.2 at hA
  change ((1 : ℝ)+(-1)) * radiusSlope rPlus - B.1 * speed rPlus = B.2 ∧
      ((1 : ℝ)-(-1)) * radiusSlope rMinus - B.1 * speed rMinus = -B.2 at hB
  have hSpeed : 0 < speed rPlus + speed rMinus := add_pos (hR rPlus hPlus).2.2.1 (hR rMinus hMinus).2.2.1
  have hAProd : (speed rPlus + speed rMinus) * A.1 = 2 * radiusSlope rPlus := by
    linear_combination -hA.1 - hA.2
  have hBProd : (speed rPlus + speed rMinus) * B.1 = 2 * radiusSlope rMinus := by
    linear_combination -hB.1 - hB.2
  have hSpeedPlus : speed rPlus = v (F p) := congrArg (fun r => v (date,r)) hG.self_of_nhds.1
  have hSpeedMinus : speed rMinus = v (date,-(F p).2) := congrArg (fun r => v (date,r)) hG.self_of_nhds.2
  refine ⟨pos_of_mul_pos_right (hAProd ▸ mul_pos (by norm_num) (hR rPlus hPlus).2.1) hSpeed.le,
    pos_of_mul_pos_right (hBProd ▸ mul_pos (by norm_num) (hR rMinus hMinus).2.1) hSpeed.le,?_,?_⟩
  · rw [← hSpeedMinus]
    linear_combination hA.2
  · rw [← hSpeedPlus]
    linear_combination -hB.1

end QG.Scalar.Measurements.Stations

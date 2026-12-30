import QG.Scalar.Measurements.Stations.Cells.StationRadialNull

/-! The physical source and the radial equation in null coordinates. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The map from null coordinates to physical time and radius. -/
def stationRadialSourceHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := ((p.1+p.2)/2,(p.2-p.1)/2)
  invFun p := (p.1-p.2,p.1+p.2)
  left_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      ring
  right_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      ring
  continuous_toFun :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)
  continuous_invFun :=
    (continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)

def stationRadialSource (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  g ((p.1+p.2)/2,(p.2-p.1)/2)/4

theorem stationRadialSource_regular {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Continuous (stationRadialSource g) ∧ HasCompactSupport (stationRadialSource g) := by
  refine ⟨(hg.comp stationRadialSourceHomeomorph.continuous).div_const 4, ?_⟩
  have hSupport := hc.comp_homeomorph stationRadialSourceHomeomorph
  have hScaled : HasCompactSupport ((g ∘ stationRadialSourceHomeomorph) * fun _ => (4:ℝ)⁻¹) :=
    hSupport.mul_right
  exact hScaled

theorem stationRadialSource_deriv {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P) (h0 : P 0 = 1)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun w => stationRadialNull P (stationRadialSource g) w (t+x))
      (stationRadialNullU P (stationRadialSource g) (t-x) (t+x)) (t-x) ∧
    HasDerivAt (fun w => stationRadialNullU P (stationRadialSource g) (t-x) w)
      ((g (t,x) - a/x^2 * stationRadialNull P (stationRadialSource g) (t-x) (t+x))/4) (t+x) := by
  obtain ⟨hCont, hSupport⟩ := stationRadialSource_regular hg hc
  obtain ⟨hU, hV⟩ := stationRadialNull_deriv hP h0 hODE hCont hSupport
    (u := t-x) (v := t+x) (by linarith only [hx])
  have hSource : stationRadialSource g (t-x,t+x) = g (t,x)/4 :=
    congrArg (fun p => g p/4) (stationRadialSourceHomeomorph.apply_symm_apply (t,x))
  have hGap : t+x-(t-x) = 2*x := by ring
  refine ⟨hU, ?_⟩
  convert hV using 1
  rw [hSource, hGap]
  field_simp [hx.ne']
  ring

end QG.Scalar.Measurements.Stations

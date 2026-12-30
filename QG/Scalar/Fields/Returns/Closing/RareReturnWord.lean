import QG.Scalar.Fields.Returns.Sharp.SharpClosingReturns
import QG.Scalar.Fields.Operators.Continuity
import QG.Boson.Motion
import QG.Spectral.Continuous

/-! The exact two-kick exit and its first derivative in comoving charge coordinates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem movingUnitaryLimit {H : Hilbert} {l : Filter ℝ} {U : ℝ → Unitary H H}
    {V : Unitary H H} {g : ℝ → H.E} {v : H.E} (hg : Tendsto g l (𝓝 v))
    (hU : Tendsto (fun b => U b v) l (𝓝 (V v))) :
    Tendsto (fun b => U b (g b)) l (𝓝 (V v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun b => dist (g b) v + dist (U b v) (V v))
    (fun _ => dist_nonneg) (fun b => ?_) ?_
  · simpa only [(U b).isometry.dist_eq] using dist_triangle (U b (g b)) (U b v) (V v)
  · simpa only [dist_self, zero_add] using
      (hg.dist (tendsto_const_nhds (x := v))).add
        (hU.dist (tendsto_const_nhds (x := V v)))

private theorem twoUnitaryDeriv {H : Hilbert} (U V : ℝ → Unitary H H)
    {v u' v' : H.E} (hU₀ : ∀ y, U 0 y = y) (hV₀ : V 0 v = v)
    (hUc : ∀ y, ContinuousAt (fun b => U b y) 0)
    (hU : HasDerivAt (fun b => U b v) u' 0) (hV : HasDerivAt (fun b => V b v) v' 0) :
    HasDerivAt (fun b => U b (V b v)) (u' + v') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hU hV ⊢
  simp only [zero_add, hU₀, hV₀] at hU hV ⊢
  have hRun : Tendsto (fun b => U b (b⁻¹ • (V b v - v))) (𝓝[≠] (0 : ℝ)) (𝓝 v') := by
    simpa only [hU₀] using movingUnitaryLimit (V := U 0) hV
      ((hUc v').tendsto.mono_left nhdsWithin_le_nhds)
  exact (hU.add hRun).congr fun b => by
    have he : U b (V b v) - v = (U b v - v) + U b (V b v - v) := by
      rw [map_sub]
      abel
    rw [he, smul_add]
    change (b⁻¹ • (U b v - v)) + U b ((b⁻¹ : ℝ) • (V b v - v)) =
      (b⁻¹ • (U b v - v)) + b⁻¹ • U b (V b v - v)
    congr 1
    change U b ((↑(b⁻¹) : ℂ) • (V b v - v)) =
      (↑(b⁻¹) : ℂ) • U b (V b v - v)
    exact map_smul (U b) (↑(b⁻¹) : ℂ) (V b v - v)

variable {c : Constants} {x : Realized c}

private theorem fieldLine_zero (w : Field x) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    w.W ((0 : ℝ) • f) v = v := by
  rw [(w.physical f hf).1]
  change (w.Φ f).bounded (Recognition.wave 0) v = v
  rw [waveZero, boundedOne]

private theorem fieldLine_continuous (w : Field x) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    Continuous fun b : ℝ => w.W (b • f) v := by
  simp_rw [(w.physical f hf).1]
  change Continuous fun b : ℝ => (w.Φ f).bounded (Recognition.wave b) v
  exact continuousBoundedOrbit (w.Φ f) v
    (by unfold Function.uncurry Recognition.wave; fun_prop)
    zero_le_one fun b y => by rw [waveNorm]

private theorem energyMap_wait (t : ℝ) (v : x.H.E) :
    x.energyMap (x.wait t v) = x.F.free t (x.energyMap v) := by
  rw [Realized.wait, ← x.C.time, x.C.translates]
  exact (Spectral.transportBounded x.Q.charges (charBB c.hbar (-t, 0)) v).trans
    (translations_time x.F t (x.energyMap v))

private theorem undilate_free (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (t : ℝ) (v : x.H.E) :
    (x.F.scaling L).symm (x.F.free (L * t) v) = x.F.free t ((x.F.scaling L).symm v) := by
  let T := freeOrbit (S.fock c.hbar) c.quantum
  rw [hF]
  apply (S.scaling L).injective
  change S.scaling L ((S.scaling L).symm ((S.fock c.hbar).free (L * t) v)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := S.scaling_translates c.quantum hL (-t, 0) ((S.scaling L).symm v)
  change S.scaling L (T.V (-t, 0) ((S.scaling L).symm v)) =
    T.V (L • ((-t, 0) : Four)) (S.scaling L ((S.scaling L).symm v)) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have hArg : L • ((-t, 0) : Four) = (-(L * t), 0) := by
    simp [smul_eq_mul, mul_neg]
  rw [hArg, T.time, T.time] at h
  exact h.symm

/-- The derivative of the exact two-kick exit is the freely transported
first Stone column plus the second Stone column. The only graph input is
vacuum membership for the two physical generators at the fixed scale. -/
theorem rareReturn_twoKick_derivative (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {v₁ v₂ : x.H.E}
    (h₁ : Graph (w.Φ (L • dilate L (amplitude c.hbar z))).operator x.o v₁)
    (h₂ : Graph (w.Φ (L • dilate L (-freeFlight T (amplitude c.hbar z)))).operator x.o v₂) :
    let V := (x.energyMap.trans (x.F.scaling L).symm)
    HasDerivAt (fun b : ℝ => V (exitRun w (closingPulse c T z hz) L b x.o))
      (x.F.free T (V (Complex.I • v₁)) + V (Complex.I • v₂)) 0 := by
  let f₁ := L • dilate L (amplitude c.hbar z)
  let f₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
  let W := x.wait (L * T)
  let V := x.energyMap.trans (x.F.scaling L).symm
  have hf₁ : Amplitude f₁ := line_valid (dilate_valid hL hz.1) _
  have hf₂ : Amplitude f₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) _
  have hW₀ : W x.o = x.o := x.D.S.stationary _
  have hStone₁ := ((w.physical f₁ hf₁).2 _ _).mpr h₁
  have hStone₂ := ((w.physical f₂ hf₂).2 _ _).mpr h₂
  have hW := ((unitaryOp W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hStone₁
  have hDeriv := twoUnitaryDeriv (fun b => w.W (b • f₂))
    (fun b => (w.W (b • f₁)).trans W) (fieldLine_zero w hf₂)
    (by simp only [LinearIsometryEquiv.trans_apply, fieldLine_zero w hf₁, hW₀])
    (fun y => (fieldLine_continuous w hf₂ y).continuousAt) hStone₂ hW
  have hV := ((unitaryOp V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hDeriv
  change HasDerivAt (fun b => V (w.W (b • f₂) (W (w.W (b • f₁) x.o))))
    (V (Complex.I • v₂ + W (Complex.I • v₁))) 0 at hV
  change HasDerivAt (fun b => V (exitRun w (closingPulse c T z hz) L b x.o)) _ 0
  have hCurve (b : ℝ) : exitRun w (closingPulse c T z hz) L b x.o =
      w.W (b • f₂) (W (w.W (b • f₁) x.o)) := by
    rw [closingPulse_exit_apply]
    simp only [f₁, f₂, W, smul_smul, mul_comm L b]
  have hMap (v : x.H.E) : V (W v) = x.F.free T (V v) := by
    change (x.F.scaling L).symm (x.energyMap (x.wait (L * T) v)) = _
    rw [energyMap_wait, undilate_free S hF hL]
    rfl
  simpa only [hCurve, map_add, hMap, add_comm (V (Complex.I • v₂))] using hV

end QG.Scalar.Fields

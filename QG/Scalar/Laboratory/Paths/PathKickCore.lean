import QG.Scalar.Laboratory.NewtonOpeningMean
import QG.Scalar.Laboratory.Resets.PathResetPerturbedWait
import QG.Scalar.Laboratory.Paths.PathResidual
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Geometry.Constraints.Symplectic

/-! The moving opening energy graph gives the signed wait on the original
annular coherent test vectors of the path reset. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition
open QG.Scalar.Geometry (energyData_smul lower_X xNorm_add_le xNorm_smul)
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian
open private phase_graph_bound phase_wait from QG.Scalar.Laboratory.Paths.PathResidual

variable {c : Constants} {x : Realized c}

private theorem jointLoad_commuting (l : Layout) (r : ℝ) (i : Path) :
    commutingShift (jointLoad l r i) = 0 := by
  funext k a
  have hcoe : (⇑(0 : Test)) = (0 : Space3 → ℝ) := by
    funext y
    simp
  have hzero : transform (0 : Space3 → ℝ) k = 0 := by
    rw [← hcoe, ← Labels.transformSchwartz_apply, map_zero, zero_apply]
  rcases a with ij | u
  · simp [jointLoad, momentumPulse, commutingShift, sc, fourierSlice, hzero]
  · cases u
    simp [jointLoad, momentumPulse, commutingShift, sc, fourierSlice, hzero]

private theorem path_coherent_chart {f : Factors x} (hf : Assigned x f)
    (w : Field x) (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (l : Layout) (r : ℝ) (i : Path) {L : ℝ} (hL : 0 < L) (a : Label)
    (ha : BoundedLabel c.hbar a) :
    ∃ η : ℂ,
      pathResetLoadChart S w l r L i (S.expVec (amplitude c.hbar a)) =
        η • launch w (jointLoad l r i + L⁻¹ • a) L ∧
      ‖η‖ = ‖S.expVec (amplitude c.hbar a)‖ := by
  let z := jointLoad l r i
  let p := L • dilate L (amplitude c.hbar z)
  let q := dilate L (amplitude c.hbar a)
  let g := L • dilate L (amplitude c.hbar (z + L⁻¹ • a))
  have hp : Amplitude p :=
    amplitude_smul (L : ℂ) (dilate_valid hL (amplitude_valid c.quantum z))
  have hq : Amplitude q := dilate_valid hL (amplitude_valid c.quantum a)
  have hpg : g = p + q := by
    funext k j
    simp only [g, p, q, amplitude_add_label, amplitude_smul_label, dilate, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hn]
  have hcomm : commutingShift (z + L⁻¹ • a) = 0 := by
    rw [commutingShift_add_label, jointLoad_commuting, (ha.smul L⁻¹).1, add_zero]
  have hvac : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hsum : w.W g x.o =
      Complex.exp (-pairAmp (p + q) (p + q) / 2) • x.J (S.expVec (p + q)) := by
    have hJ : x.J S.vac = x.o := hvac ▸ fieldMap_preserves_vacuum hf
    have h := QG.Scalar.Fields.sharpReturn_firstKick_eq_ordinary A S B hx w
      (z + L⁻¹ • a) hcomm hL 1 S.vac
    rw [mul_one] at h
    change w.W g (x.J S.vac) = x.J (S.displacement g S.vac) at h
    rw [← hJ, h, hpg, Sectors.vac, S.displacement_vac (amplitude_add hp hq), map_smul]
  have hP : pathResetLoadChart S w l r L i (S.expVec (amplitude c.hbar a)) =
      shiftCoeff p q • x.J (S.expVec (p + q)) := by
    have hload : load w l r L 0 i = w.W p := by
      unfold load p z
      have hz : momentumPulse (0 : Test) = 0 := rfl
      simp only [Pi.zero_apply, hz, add_zero, amplitude_smul_label]
      congr 1
      funext k j
      simp only [dilate, Pi.smul_apply, Complex.real_smul]
      ring
    simp only [pathResetLoadChart, LinearIsometryEquiv.trans_apply, hload,
      S.scalingLaw L hL _ (amplitude_valid c.quantum a)]
    have h := QG.Scalar.Fields.sharpReturn_firstKick_eq_ordinary A S B hx w z
      (jointLoad_commuting l r i) hL 1 (S.expVec q)
    rw [mul_one] at h
    change w.W p (x.J (S.expVec q)) = _
    rw [h, S.ordinary hp hq, map_smul]
  let γ := Complex.exp (-pairAmp (p + q) (p + q) / 2)
  let η := shiftCoeff p q / γ
  have hη : pathResetLoadChart S w l r L i (S.expVec (amplitude c.hbar a)) =
      η • launch w (z + L⁻¹ • a) L := by
    rw [hP, launch]
    change _ = η • w.W g x.o
    rw [hsum, smul_smul]
    have hfactor : η * γ = shiftCoeff p q :=
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)
    rw [hfactor]
  refine ⟨η, hη, ?_⟩
  have he := congrArg norm hη
  rw [LinearIsometryEquiv.norm_map, norm_smul, launch, LinearIsometryEquiv.norm_map] at he
  have ho : ‖x.o‖ = 1 := by
    rw [hvac]
    exact S.vac_norm
  rwa [ho, mul_one, eq_comm] at he

private theorem chartEnergy_continuousAt_line (e : Canonical.Background x) (z a : Label)
    (hz : smallData x.Q.cutoff.chart.radius z)
    (hxz : xNorm 6 (energyData c z) < e.small) :
    ContinuousAt (fun u : ℝ => x.Q.cutoff.chart.energy (z + u • a)) 0 := by
  let y := energyData c z
  let v := energyData c a
  have hy := Canonical.CarrierLabels.smoothLabels c z 2
  have hv := Canonical.CarrierLabels.smoothLabels c a 2
  have hsmall : e.small < e.radius := by
    have ha := mul_le_mul_of_nonneg_right e.positive.2.2.2.1 e.positive.2.1.le
    linarith only [ha, e.positive.2.2.2.2, one_mul e.small]
  have hyn : xNorm 2 y < e.radius :=
    (lower_X (by decide : 2 ≤ 6) (Canonical.CarrierLabels.smoothLabels c z 6)).2.trans_lt
      (hxz.trans hsmall)
  have hLine : Tendsto (fun s : ℝ => z + s • a) (𝓝 0) (𝓝 z) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  have hNear : ∀ᶠ s : ℝ in 𝓝 0,
      xNorm 2 y + |s| * xNorm 2 v < e.radius :=
    ((continuous_const.add (continuous_abs.mul continuous_const)).continuousAt
      (x := (0 : ℝ))).eventually_lt_const (by simpa using hyn)
  have heq : (fun s : ℝ => e.E (y + s • v)) =ᶠ[𝓝 0]
      (fun s => x.Q.cutoff.chart.energy (z + s • a)) := by
    filter_upwards [hNear, hLine.eventually ((QG.Geometry.smallData_open _).eventually_mem hz)]
      with s hs hsd
    have hd : energyData c (z + s • a) = y + s • v := by
      rw [energyData_add, energyData_smul]
    have hv' := QG.Scalar.Geometry.x_smul s hv
    have hb : inBall e.radius (energyData c (z + s • a)) := by
      rw [hd]
      refine ⟨QG.Scalar.Geometry.x_add hy hv', (xNorm_add_le hy hv').trans_lt ?_⟩
      rwa [xNorm_smul s hv]
    exact hd ▸ e.agrees (z + s • a) hsd hb
  exact ((e.slope y ⟨hy, hyn⟩ v hv).1.continuousAt).congr heq

/-- At a fixed small load, insert the core direction at strength `1/L`.
The graph error controls the actual signed wait uniformly on bounded windows. -/
theorem pathReset_comovingWait_core_of_opening {f : Factors x} (hf : Assigned x f)
    (w : Field x) (e : Canonical.Background x) (kicks : NewtonKicks w e)
    (S : Sectors x.H) (A : Shear c) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (l : Layout) (r : ℝ)
    (hSmall : ∀ i : Path, smallData x.Q.cutoff.chart.radius (jointLoad l r i) ∧
      xNorm 6 (energyData c (jointLoad l r i)) < e.small)
    (T : ℝ) (sizes : ℕ → ℝ) (hgrow : Tendsto sizes atTop atTop) :
    ∀ a : Label, BoundedLabel c.hbar a → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (i : Path) (σ : ℝ), |σ| ≤ T →
        ‖pathResetComovingWait S w l r (sizes n) i σ (S.expVec (amplitude c.hbar a)) -
          forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε := by
  intro a ha ε hε
  let N := ‖S.expVec (amplitude c.hbar a)‖
  let M := max 0 T / c.hbar
  let η := ε / (2 * (1 + N * M))
  have hM : 0 ≤ M := div_nonneg (le_max_left _ _) c.quantum.le
  have hN : 0 ≤ N := norm_nonneg _
  have hη : 0 < η := div_pos hε (by positivity)
  have hInv : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hi (i : Path) : ∀ᶠ d : ℝ in atTop, ∀ σ : ℝ, |σ| ≤ T →
      ‖pathResetComovingWait S w l r d i σ (S.expVec (amplitude c.hbar a)) -
        forward c.hbar σ (energy x l r i) • S.expVec (amplitude c.hbar a)‖ < ε := by
    let z := jointLoad l r i
    let C := x.Q.cutoff.chart
    obtain ⟨δ, hδ, hGraph⟩ := kicks z (hSmall i).1 (hSmall i).2 a
    have hWeights : ∀ᶠ d : ℝ in atTop, d⁻¹ ∈ Set.Icc (-δ) δ :=
      hInv.eventually (Icc_mem_nhds (by linarith) hδ)
    have hCont := (chartEnergy_continuousAt_line e z a (hSmall i).1 (hSmall i).2).tendsto.comp hInv
    have hNear : ∀ᶠ d : ℝ in atTop, |C.energy (z + d⁻¹ • a) - C.energy z| < η := by
      have h := Metric.tendsto_nhds.mp hCont η hη
      simpa only [Function.comp_apply, zero_smul, add_zero, Real.dist_eq, C] using h
    filter_upwards [hGraph η hη, hWeights, hNear, eventually_gt_atTop (0 : ℝ)] with d hG hd hE hPos
    intro σ hσ
    let u := launch w (z + d⁻¹ • a) d
    let P := pathResetLoadChart S w l r d i
    let v := S.expVec (amplitude c.hbar a)
    let E := C.energy z
    let E' := C.energy (z + d⁻¹ • a)
    obtain ⟨g, hg, herror⟩ := hG d⁻¹ hd
    obtain ⟨k, hk, hkn⟩ := path_coherent_chart hf w S A B hx l r i hPos a ha
    have hu : ‖u‖ = 1 := by
      change ‖w.W _ x.o‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      have hvac : x.o = S.vac := by
        change x.C.D.S.vacuum = S.vac
        rw [x.Q.vacuum, hx]
        rfl
      rw [hvac]
      exact S.vac_norm
    have hGraphNorm : ‖g - (d * E) • u‖ ≤ d * (η + |E' - E|) := by
      calc
        _ = ‖(g - (d * E') • u) + (d * (E' - E)) • u‖ := by
          congr 1
          rw [mul_sub, sub_smul]
          abel
        _ ≤ ‖g - (d * E') • u‖ + ‖(d * (E' - E)) • u‖ := norm_add_le _ _
        _ ≤ d * η + d * |E' - E| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hPos, hu, mul_one]
          exact add_le_add_left herror.le _
        _ = _ := by ring
    have hphase := phase_graph_bound x.D.energy hg (-(σ / d) / c.hbar) (d * E)
    have harg : (-(σ / d) / c.hbar) * (d * E) = (-σ / c.hbar) * E := by
      field_simp [hPos.ne']
    rw [harg, ← phase_wait] at hphase
    have hdiff : ‖x.wait (σ / d) u - forward c.hbar σ E • u‖ ≤
        (|σ| / c.hbar) * (η + |E' - E|) := by
      rw [Realized.wait, x.D.wait, forwardWave]
      refine hphase.trans ((mul_le_mul_of_nonneg_left hGraphNorm (abs_nonneg _)).trans_eq ?_)
      rw [abs_div, abs_neg, abs_div, abs_of_pos hPos, abs_of_pos c.quantum]
      field_simp [hPos.ne']
    have hWindow : |σ| / c.hbar ≤ M :=
      div_le_div_of_nonneg_right (hσ.trans (le_max_right _ _)) c.quantum.le
    have hP : P v = k • u := hk
    have hconj :
        ‖pathResetComovingWait S w l r d i σ v - forward c.hbar σ E • v‖ =
          N * ‖x.wait (σ / d) u - forward c.hbar σ E • u‖ := by
      change ‖P.symm (x.wait (σ / d) (P v)) - forward c.hbar σ E • v‖ = _
      rw [← P.norm_map, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, hP,
        map_smul, smul_comm (forward c.hbar σ E) k u, ← smul_sub, norm_smul, hkn]
    change ‖pathResetComovingWait S w l r d i σ v - forward c.hbar σ E • v‖ < ε
    rw [hconj]
    calc
      _ ≤ N * ((|σ| / c.hbar) * (η + |E' - E|)) :=
        mul_le_mul_of_nonneg_left hdiff hN
      _ ≤ N * (M * (η + η)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hWindow (add_le_add_right hE.le η) (by positivity) hM) hN
      _ < ε := by
        have hID : 2 * (1 + N * M) * η = ε := by
          dsimp only [η]
          field_simp
        nlinarith only [hID, hη]
  have hall := Filter.eventually_all.mpr hi
  exact hgrow.eventually hall

/-- The four layout rays meet both strict opening hypotheses on one
eventually small positive radius interval. -/
theorem eventually_pathReset_opening_small (e : Canonical.Background x) (l : Layout) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Path,
      smallData x.Q.cutoff.chart.radius (jointLoad l r i) ∧
        xNorm 6 (energyData c (jointLoad l r i)) < e.small := by
  apply Filter.eventually_all.mpr
  intro i
  let z := momentumPulse (l.f (false, i.1) + l.f (true, i.2))
  have hChart := QG.Geometry.smallData_plane (QG.Geometry.rayLabel z) x.Q.cutoff.chart.radii.1
  have hnorm : ∀ᶠ r : ℝ in 𝓝 0, |r| * xNorm 6 (energyData c z) < e.small :=
    ((continuous_abs.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually_lt_const
      (by simpa using e.positive.2.1)
  filter_upwards [hChart.filter_mono nhdsWithin_le_nhds, hnorm.filter_mono nhdsWithin_le_nhds]
    with r hr hn
  exact ⟨hr, by
    change xNorm 6 (energyData c (r • z)) < e.small
    rwa [energyData_smul, xNorm_smul r (Canonical.CarrierLabels.smoothLabels c z 6)]⟩

open Approximation Oscillator

/-- Apply the opening graph on the same physical blank to the perturbed
signed wait on every admissible error sequence. -/
theorem pathReset_eventually_comparison_of_opening
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ}
    (w : Field x) (e : Canonical.Background x) (kicks : NewtonKicks w e)
    (R : Reset l r c) (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (A : Shear c) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hSmall : ∀ i : Path, smallData x.Q.cutoff.chart.radius (jointLoad l r i) ∧
      xNorm 6 (energyData c (jointLoad l r i)) < e.small)
    {sizes : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ} (hErr : ErrorClass sizes h b)
    {K Y : Hilbert} (F : ∀ d > (8 : ℝ), Split pathMemory K x.H)
    (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (he : ∀ d p a b, (F d p).left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R d a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (H := oscillatorSpace (4 + 4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4 + 4))
    (T : ℝ) :
    let family (d : ℝ) (p : 8 < d) := pathStored_of_field_split w R (F d p) J (he d p)
    ∀ (stock : ∀ n, 8 < sizes n → State x.H),
    (∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      Reduced (family (sizes n) p).J.left.pull (family (sizes n) p).blank (stock n p)) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (p : 8 < sizes n) (τ : ℝ), |τ| ≤ T →
      let s := family (sizes n) p
      ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
        PathTrials.FlightLaw ports actual.pull (h n) (τ / sizes n + b n) ∧
        PathTrials.TargetLaw ports ideal.pull τ ∧ ErrorLE actual.pull ideal.pull ε := by
  apply pathReset_eventually_comparison_of_core hf w R S hS A B hx hErr F J D he hD hDv T
  exact pathReset_comovingWait_core_of_opening hf w e kicks S A B hx l r hSmall (T + 1) sizes hErr.1

end QG.Scalar.Laboratory

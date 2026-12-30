import QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction
import QG.Scalar.Scattering.Shifts.HardShiftMeasurable
import QG.Scalar.Scattering.Shifts.HardShiftChartInverse
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

/-! The hard-shift spin coefficients of the two projected coordinate columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Canonical.HardShift
open QG.Scalar.Geometry

open private measurable_shiftIncoming measurable_shiftSpinEntry from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private spinProduct_fix from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private screenCoordinate_positiveScale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

/-- Spin transport applied to the product of the incident screen coordinates. -/
def softMarkSpin (c : Constants) (k : Shell 3) (i : Fin 2) (l h : Spins 2) (z : Sample) : ℂ :=
  ∑ s : Spins 2, ((∏ m : Fin 2, spinEntry c k i m z.1 z.2 (s m) (l m) : ℝ) : ℂ) *
    (∏ m : Fin 2, screenCoordinate (h m) (incoming c k i z.1 z.2 m) (s m))

theorem measurable_softMarkSpin (c : Constants) (i : Fin 2) (l h : Spins 2) :
    Measurable (fun z : Shell 3 × Sample => softMarkSpin c z.1 i l h z.2) := by
  unfold softMarkSpin
  refine Finset.measurable_sum _ fun s _ => ?_
  refine (Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod _ fun m _ => measurable_shiftSpinEntry c i m (s m) (l m))).mul ?_
  refine Finset.measurable_prod _ fun m _ => (measurable_screenCoordinate (h m) (s m)).comp ?_
  exact (measurable_pi_apply m).comp (measurable_shiftIncoming c i)

/-- Resolving the input in projected coordinates recovers its original spin contraction. -/
theorem softMarkSpin_apply_screened (c : Constants) (k : Shell 3) (i : Fin 2) (l : Spins 2)
    (z : Sample) {v : Spins 2 → ℂ}
    (hv : SpinScreened (incoming c k i z.1 z.2) v)
    (hp : ∀ m, incoming c k i z.1 z.2 m ≠ 0) :
    (∑ h : Spins 2, softMarkSpin c k i l h z * v h) =
      ∑ s : Spins 2, ((∏ m : Fin 2, spinEntry c k i m z.1 z.2 (s m) (l m) : ℝ) : ℂ) * v s := by
  let S (m : Fin 2) : SpinMatrix := fun a b => screenCoordinate a (incoming c k i z.1 z.2 m) b
  let T (m : Fin 2) : SpinMatrix := fun a b => (spinEntry c k i m z.1 z.2 a b : ℂ)
  have hfix : spinProduct S v = v := by
    apply spinProduct_fix S hv
    intro m f hf
    funext b
    have hb := congrFun (radialMeshFibreProjection_eq_of_screen (hp m) hf) b
    simpa only [spinAction, S, radialMeshFibreProjection, mul_comm] using hb
  calc
    _ = spinProduct T (spinProduct S v) l := by
      simp only [softMarkSpin, spinProduct, S, T, Complex.ofReal_prod,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by rw [hfix]; simp only [spinProduct, T, Complex.ofReal_prod]

private def screenColumn (p : Shell 2) (h : Spins 2) (s : Spins 2) : ℂ :=
  ∏ m : Fin 2, screenCoordinate (h m) (p m) (s m)

private theorem screenColumn_screened (p : Shell 2) (h : Spins 2) :
    SpinScreened p (screenColumn p h) := by
  intro m s
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases m
  · change Screen (p 0) (fun a => screenColumn p h (Function.update s 0 a))
    have hs := screen_smul (screenCoordinate (h 1) (p 1) (s 1)) (screenCoordinate_screen (h 0) (p 0))
    change Screen (p 0) (fun a => screenCoordinate (h 1) (p 1) (s 1) *
      screenCoordinate (h 0) (p 0) a) at hs
    simpa only [screenColumn, Fin.prod_univ_two, Function.update_self, Function.update_of_ne h10,
      mul_comm] using hs
  · change Screen (p 1) (fun a => screenColumn p h (Function.update s 1 a))
    simp only [screenColumn, Fin.prod_univ_two, Function.update_self, Function.update_of_ne h01]
    exact screen_smul (screenCoordinate (h 0) (p 0) (s 0)) (screenCoordinate_screen (h 1) (p 1))

private theorem screenColumn_sum_norm_sq_le (p : Shell 2) (h : Spins 2) :
    (∑ s : Spins 2, ‖screenColumn p h s‖ ^ 2) ≤ 1 := by
  have hleg (m : Fin 2) : (∑ a : Component, ‖screenCoordinate (h m) (p m) a‖ ^ 2) ≤ 1 := by
    let d (a : Component) : ℂ := if a = h m then 1 else 0
    have hd : radialMeshFibreProjection (p m) d = screenCoordinate (h m) (p m) := by
      funext a
      simp [radialMeshFibreProjection, d, ite_mul]
    simpa [hd, d, apply_ite] using radialMeshFibreProjection_sum_norm_sq_le (p m) d
  calc
    _ = ∏ m : Fin 2, ∑ a : Component, ‖screenCoordinate (h m) (p m) a‖ ^ 2 := by
      simp only [screenColumn, Complex.norm_prod, ← Finset.prod_pow]
      exact (Fintype.prod_sum (fun (m : Fin 2) (a : Component) =>
        ‖screenCoordinate (h m) (p m) a‖ ^ 2)).symm
    _ ≤ ∏ _m : Fin 2, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun m _ => hleg m
    _ = 1 := Finset.prod_const_one

/-- An active projected coordinate has norm at most one on the hard-shift mask. -/
theorem softMarkSpin_norm_le (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i : Fin 2) (l h : Spins 2) (z : Sample) (hz : activeSample k z) :
    ‖softMarkSpin c k i l h z‖ ≤ 1 := by
  have hP : total k ∈ futureCone := future_total_of_massShell hk
  have hq := hardShiftMask_complement_cone c hB hb hk hm
  obtain ⟨n, hn⟩ := exists_hardShiftTriple_eq hP hq
  obtain ⟨_, hτ, hf⟩ := hardShiftMask_geometry c hB hb k hk hm
  have hcap : 1 - ⟪n.val,z.2.val⟫_ℝ < Canonical.HardShift.ratio (hardShiftTriple (total k) (k 2) n) ^ 2 := by
    rw [← hardShiftTriple_direction hP hq n, hn]
    exact hz.2
  let p := incoming c k i z.1 z.2
  let v := screenColumn p h
  have hv : SpinScreened p v := screenColumn_screened p h
  have hv' : SpinScreened (incoming c (hardShiftTriple (total k) (k 2) n) i z.1 z.2) v := by
    rw [hn]
    exact hv
  have hw := (hardShiftChart_spin_action c hP hq n i z.1 z.2
    (hn.symm ▸ hf i z.1 hz.1) (hn.symm ▸ hτ) hcap hv').2
  rw [hn] at hw
  have hsq : ‖softMarkSpin c k i l h z‖ ^ 2 ≤ 1 := calc
    _ ≤ ∑ b : Spins 2, ‖softMarkSpin c k i b h z‖ ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg ‖softMarkSpin c k i b h z‖)
        (Finset.mem_univ l)
    _ = ∑ b : Spins 2, ‖v b‖ ^ 2 := hw
    _ ≤ 1 := screenColumn_sum_norm_sq_le p h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)

set_option maxHeartbeats 1000000 in
/-- On shrinking active caps, the projected coefficient tends to the incident screen column. -/
theorem softMarkSpin_tendsto (c : Constants) {ι : Type*} {d : Filter ι}
    {a : ι → ℝ} {k : ι → Shell 3} {z : ι → Sample} {p : Shell 2}
    (ha : ∀ᶠ r in d, 0 < a r)
    (hk : Tendsto (fun r => (a r)⁻¹ • k r) d (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone) (i : Fin 2) (l h : Spins 2)
    (hz : ∀ᶠ r in d, markedShell (k r) ∧ activeSample (k r) (z r) ∧
      future (shifted c (k r) i (z r).1)) :
    Tendsto (fun r => softMarkSpin c (k r) i l h (z r)) d
      (𝓝 (∏ m : Fin 2, screenCoordinate (h m) (p m) (l m))) := by
  obtain ⟨n, hp', ht, hQ, hS, hn, hz'⟩ := hardShift_soft_frames c ha hk hp
    (z := z) (hz.mono fun _ hr => ⟨hr.1,hr.2.1⟩) i
  let q r := (a r)⁻¹ • incoming c (k r) i (z r).1 (z r).2
  have hq : Tendsto q d (𝓝 p) := by
    have hq' := (continuousAt_boostedRestPair (z := (total p,n)) hp).tendsto.comp
      (hS.prodMk_nhds hz')
    change Tendsto (fun r => boostedRestPair ((a r)⁻¹ • shifted c (k r) i (z r).1)
      (z r).2) d (𝓝 (boostedRestPair (total p) n)) at hq'
    rw [← hp'] at hq'
    refine hq'.congr' ?_
    filter_upwards [ha, hz] with r har hzr
    rw [boostedRestPair_smul (inv_pos.mpr har) _ (hardShift_cone_of_future hzr.2.2)]
    unfold q
    rw [incoming_eq_boostedRestPair _ _ _ _ _ hzr.2.2]
  have hp₀ (m : Fin 2) : p m ≠ 0 := by
    have h := (massShell_boostedRestPair (total p) hp n).1 m
    rwa [← congrFun hp' m] at h
  have hcoord (s : Spins 2) (m : Fin 2) :
      Tendsto (fun r => screenCoordinate (h m) (incoming c (k r) i (z r).1 (z r).2 m) (s m))
        d (𝓝 (screenCoordinate (h m) (p m) (s m))) := by
    have hqm : Tendsto (fun r => q r m) d (𝓝 (p m)) :=
      (continuous_apply m).continuousAt.tendsto.comp hq
    refine ((contDiffAt_screenCoordinate (h m) (s m) (hp₀ m)).continuousAt.tendsto.comp hqm).congr' ?_
    filter_upwards [ha] with r har
    exact screenCoordinate_positiveScale (h m) (s m) (inv_pos.mpr har) _
  exact hardShift_soft_spin c i hp n ha (hz.mono fun _ hr => ⟨hr.1,hr.2.2⟩)
    ht hQ hS hn hz' (fun s => tendsto_finsetProd Finset.univ (fun m _ => hcoord s m)) l

end QG.Scalar.Scattering

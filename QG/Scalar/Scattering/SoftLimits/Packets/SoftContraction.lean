import QG.Scalar.Scattering.SoftLimits.Packets.SoftSpin
import QG.Scalar.Scattering.SoftLimits.Packets.SoftIncoming
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import Mathlib.Analysis.Calculus.MeanValue

/-! The physical angular sample on a moving smooth packet. -/

noncomputable section
open Filter Set
open scoped Topology Classical NNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction

variable {c : Constants} {ι : Type*} {d : Filter ι} {U : Set (Shell 2)} {F : Set (Sector 2)}
  {u : ι → Sector 2} {p : ι → Shell 2} {p₀ : Shell 2}

/-- A common zeroth jet controls the hard values at arbitrary moving momenta. -/
theorem softPacket_value_bounded (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F)
    (p : ι → Shell 2) (j : Spins 2) :
    IsBoundedUnder (· ≤ ·) d (norm ∘ (fun n => u n (p n) j)) := by
  obtain ⟨B,hB⟩ := hF.2 0
  refine ⟨B,hu.mono fun n hn => ?_⟩
  change ‖u n (p n) j‖ ≤ B
  simpa only [norm_iteratedFDeriv_zero] using hB (u n) hn j (p n)

private theorem softPacket_value_close (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F)
    {q : ι → Shell 2} (hp : Tendsto p d (𝓝 p₀)) (hq : Tendsto q d (𝓝 p₀)) (j : Spins 2) :
    Tendsto (fun n => u n (q n) j - u n (p n) j) d (𝓝 0) := by
  obtain ⟨D,hD⟩ := hF.2 1
  let K : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have hlim := (hq.dist hp).const_mul (K:ℝ)
  rw [dist_self,mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu] with n hn
  have hLip : LipschitzWith K (fun r => u n r j) := by
    refine lipschitzWith_of_nnnorm_fderiv_le
      (((hF.1 (u n) hn).2.2 j 1).differentiable (by norm_num)) fun r => ?_
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fun y : Shell 2 => u n y j) r‖ ≤ max D 0
    rw [← norm_iteratedFDeriv_one]
    exact (hD _ hn j r).trans (le_max_left _ _)
  rw [← dist_eq_norm]
  exact hLip.dist_le_mul _ _

set_option maxHeartbeats 1000000 in
/-- The first two legs have a common hard scale. Even for arbitrary
active samples the input and spin transport recover the moving packet
at the unshifted hard pair in hard units. -/
theorem hardShift_soft_contraction {a : ι → ℝ} {k : ι → Shell 3} {z : ι → Sample}
    (i : Fin 2) (j : Spins 2)
    (ha : ∀ᶠ n in d, 0 < a n)
    (hk : Tendsto (fun n => (a n)⁻¹ • k n) d (𝓝 (Fin.snoc p₀ 0)))
    (hp : Tendsto p d (𝓝 p₀)) (hP : total p₀ ∈ futureCone)
    (hz : ∀ᶠ n in d, markedShell (k n) ∧ activeSample (k n) (z n) ∧
      future (shifted c (k n) i (z n).1))
    (hF : SmoothPackets c F U) (hu : ∀ᶠ n in d, u n ∈ F) :
    Tendsto (fun n => (∑ s : Spins 2,
        ((∏ m : Fin 2, spinEntry c (k n) i m (z n).1 (z n).2 (s m) (j m) : ℝ) : ℂ) *
          u n ((a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2) s) - u n (p n) j) d (𝓝 0) := by
  obtain ⟨v,hv,ht,hQ,hS,hn,hv'⟩ := hardShift_soft_frames c ha hk hP
    (z := z) (hz.mono fun _ h => ⟨h.1,h.2.1⟩) i
  let q n := (a n)⁻¹ • incoming c (k n) i (z n).1 (z n).2
  have hq : Tendsto q d (𝓝 p₀) := by
    have h := (continuousAt_boostedRestPair (z := (total p₀,v)) hP).tendsto.comp
      (hS.prodMk_nhds hv')
    change Tendsto (fun n => boostedRestPair ((a n)⁻¹ • shifted c (k n) i (z n).1)
      (z n).2) d (𝓝 (boostedRestPair (total p₀) v)) at h
    rw [← hv] at h
    refine h.congr' ?_
    filter_upwards [ha,hz] with n han hzn
    rw [boostedRestPair_smul (inv_pos.mpr han) _ (hardShift_cone_of_future hzn.2.2)]
    unfold q
    rw [incoming_eq_boostedRestPair _ _ _ _ _ hzn.2.2]
  let A n (s : Spins 2) :=
    ((∏ m : Fin 2, spinEntry c (k n) i m (z n).1 (z n).2 (s m) (j m) : ℝ) : ℂ)
  have hA (s : Spins 2) : Tendsto (fun n => A n s) d (𝓝 (if j = s then 1 else 0)) := by
    let e (r : Spins 2) : ℂ := if r = s then 1 else 0
    have h := hardShift_soft_spin c i hP v ha (hz.mono fun _ h => ⟨h.1,h.2.2⟩)
      ht hQ hS hn hv' (u := fun _ => e) (u₀ := e) (fun _ => tendsto_const_nhds) j
    simpa only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, A] using h
  have herr (s : Spins 2) :
      Tendsto (fun n => (A n s - (if j = s then 1 else 0)) * u n (q n) s) d (𝓝 0) := by
    have h := (hA s).sub (tendsto_const_nhds (x := if j = s then (1:ℂ) else 0))
    rw [sub_self] at h
    exact h.zero_mul_isBoundedUnder_le (softPacket_value_bounded hF hu q s)
  have h := (tendsto_finsetSum Finset.univ (fun s _ => herr s)).add
    (softPacket_value_close hF hu hp hq j)
  simp only [Finset.sum_const_zero,zero_add] at h
  refine h.congr fun n => ?_
  simp only [sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,sub_add_sub_cancel]
  rfl

end QG.Scalar.Scattering

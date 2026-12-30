import QG.Scalar.Scattering.LateTime.Groups.LateGroupRadial
import QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice
import QG.Scalar.Scattering.LateTime.Groups.LatePass
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTrim

/-! A single log-mass integral on the physical Cartesian packet.
The input energy cap is uniform in the width and both signs of time. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem lateGroupScalar_adjoint (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) :
    (lateGroupScalar c ϑ w m n).adjoint = -lateGroupScalar c ϑ w m n := by
  simp only [lateGroupScalar,adjoint_comp,adjoint_adjoint,fieldRestWidth_adjoint,
    neg_comp,comp_neg,comp_assoc]

set_option maxHeartbeats 600000 in
theorem late_group_scalar_pass (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    LatePass (lateGroupModes c m n) (lateGroupModes c m n)
      (fun w : {w : ℝ // WidthValid (some w)} => lateGroupScalar c ϑ w m n) := by
  have hM := radialMultiplierBound_nonneg ϑ
  refine ⟨⟨_,hM,fun _ => norm_lateGroupScalar_le c ϑ _ m n⟩,?_⟩
  obtain ⟨z,hz⟩ := late_group_trim c m n
  obtain ⟨C,hC,K,hK,b,d,r,hrad⟩ := late_group_radial c ϑ m n
  intro F hF
  let E := min F (min 1 c.hbar) / Real.exp 1
  have hE : Real.exp 1 * E = min F (min 1 c.hbar) := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  have he := hE.le.trans (min_le_right _ _)
  refine ⟨E,div_pos (lt_min hF (lt_min one_pos c.quantum)) (Real.exp_pos _),?_⟩
  intro p k
  obtain ⟨q,hq⟩ := late_group_radial_price hC hK hM b d r z p k
  refine ⟨q,?_⟩
  intro i
  obtain ⟨l,hl⟩ := hq i
  refine ⟨l,?_⟩
  intro H hH
  have hτ := late_group_power (b:=p+k+1) (by omega)
  have hε := (late_group_power (b:=8) (by decide)).comp hτ
  filter_upwards [hl H hH,hτ.eventually hz,hε.eventually hrad,Ioc_mem_nhdsGT one_pos]
    with s hprice htrim hstep hs t ht w u hu
  obtain ⟨δ,α,η,hδ,hα,hη,hbig,hslow,herr,hsize,hlip⟩ := hprice t ht
  have hD : 0 ≤ (s^p)⁻¹ := by positivity [hs.1]
  have hL : 0 ≤ |t| * s^l := by positivity [hs.1]
  obtain ⟨π,hπ,f,hf,hu⟩ := hu
  obtain ⟨v,g,huv,hg,hgood,hv⟩ := htrim hD hL hπ hf hu
  obtain ⟨y,hy,hmode⟩ := hstep hD (add_nonneg hL (by positivity [hs.1]))
    (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _)) hπ hg hgood hv
    w.property hδ hα hη hbig hslow
  refine ⟨y,?_,late_group_modes_mono c m n hmode (hE.le.trans (min_le_left _ _)) hsize hlip⟩
  let T := lateGroupScalar c ϑ w m n
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T v) _).trans
    ((add_le_add ?_ hy).trans herr)
  rw [← T.map_sub]
  exact (T.le_opNorm _).trans (mul_le_mul (norm_lateGroupScalar_le _ _ _ _ _) huv
    (norm_nonneg _) hM)

end QG.Scalar.Scattering

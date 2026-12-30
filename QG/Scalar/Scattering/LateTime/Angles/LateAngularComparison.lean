import QG.Scalar.Scattering.LateTime.Angles.LateAngularModel
import QG.Scalar.Scattering.LateTime.Angles.LateAngularBudget

/-! The angular alternatives give a uniform comparison with the full
size exponent chosen before the aperture. One polynomial margin works
for the retained chart, the incoming trim and the outgoing row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 140000

set_option maxHeartbeats 1550000 in
theorem LateAngularModel.prices {c : Constants} {m l n : ℕ} {S : Set (KernelRS (2+m) (2+l))}
    (h : LateAngularModel c n S) : LateAngularPrices c n S := by
  obtain ⟨κ,hκ,e,he,a,b,hmodel⟩ := h
  obtain ⟨d,C,hC,hkeep⟩ := late_angular_keep c m l n
  obtain ⟨u,R,hR,M,hM,hdrop⟩ := late_angular_discard c m l n
  obtain ⟨g,r,hprice⟩ := late_angular_budget hC hR hM a b d u
  refine ⟨min e c.hbar,lt_min he.1 c.quantum,g,r,?_⟩
  filter_upwards [hmodel,hprice,Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT c.quantum,
    Ioc_mem_nhdsGT (half_pos hκ.1)] with ε hmod hcost hε hh hsmall α hα η hη
    t E D L π f hE hD hL hπ hf hr hcase ht K hK i j
  have hEe := (lt_min_iff.mp hE).1
  have hEh := (lt_min_iff.mp hE).2.le
  let δ := ε^25
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hε.1 _,pow_le_one₀ hε.1.le hε.2⟩
  have hd : δ ≤ ε^3 := pow_le_pow_of_le_one hε.1.le hε.2 (by decide)
  have hd' : 2*δ ≤ κ*(ε^3)^8 := by
    calc
      2*δ = 2*ε*(ε^3)^8 := by unfold δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsmall.2]) (by positivity [hε.1])
  obtain ⟨P,Q,hP,hQ,hCP,hA,hRQ,hB,hs,hv,hcut⟩ := hcost α hα η hη
  obtain ⟨hm,H,herr,hfloor,hH,⟨J,hJ,hchart⟩,halt⟩ := hmod α hα K hK
  let U := lateGroupTerm c π t f
  have hU := hf.measurable hL π t
  have hsize (z) : ‖U z‖ ≤ D := by
    rw [show U z = signedPhaseFactor c π t (lateGroupLabel z) * f z from rfl,
      norm_mul,signedPhaseFactor_norm,one_mul]
    exact hf.size _
  have hreg {e' : ℝ} (hee : E ≤ e') (z) (hz : U z ≠ 0) :
      ‖z.1‖ ≤ 1 ∧ LateLabRegion δ e' (c.hbar • z.2) := by
    have hn : f z ≠ 0 := right_ne_zero_of_mul hz
    have hm' := late_group_margin (hr _ hn) hε hh.2 (hf.support z hn).2
    exact ⟨(norm_fst_le z).trans (hf.support z hn).1,hm'.energy.trans hee,
      hd.trans hm'.mass,fun a => hd.trans (hm'.leg a)⟩
  let V := D+L+|t| *α*D
  let T := (ε^g)⁻¹
  have hT : 0 ≤ T := inv_nonneg.mpr (pow_nonneg hε.1.le _)
  have hV : 0 ≤ V := by unfold V; positivity [hα.1]
  have hP₀ := zero_le_one.trans hP
  have hsize' : 2*(4*D*P^5) ≤ T*D := by
    exact (show 2*(4*D*P^5) = 8*P^5*D by ring).trans_le (mul_le_mul_of_nonneg_right hs hD)
  have hlip' : 2*(16*V*P^9) ≤ T*V := by
    exact (show 2*(16*V*P^9) = 32*P^9*V by ring).trans_le (mul_le_mul_of_nonneg_right hv hV)
  have keep {G : KernelRS (2+m) (2+l)}
      (hg : LateAngularKeep c G π κ ε α δ e (ε^a)⁻¹) :
      LateAngularApprox c t E 0 (4*D*P^5) (16*V*P^9) (lateAngularRow c G i j U) :=
    hkeep hδ hε hh.2 hd hκ hd' hEe he.2 hEh hD hL hCP hA hπ hf hr hg i j
  have herr₀ := mul_nonneg hD hε.1.le
  have hmain : LateAngularApprox c t E (D*ε) (T*D) (T*V) (lateAngularRow c H i j U) := by
    rcases hcase with ⟨σ,hσ,heq⟩ | hsplit
    · have hk := keep (G:=H) ⟨hfloor,hH,σ,hσ,0,⟨le_rfl,hα.1.le⟩,J,hJ,
        hchart.transport hπ hσ heq⟩
      exact hk.mono herr₀ ((le_mul_of_one_le_left (by positivity) one_le_two).trans hsize')
        ((le_mul_of_one_le_left (by positivity) one_le_two).trans hlip')
    rcases halt with hsec | hpoles
    · obtain ⟨w,hw,hbound⟩ := hdrop hδ hε hh.2 hd hκ ((by linarith only [hδ.1] : δ ≤ 2*δ).trans hd')
        hEe.le he.2 hEh hD hL hRQ hπ hf hr hsplit ht hfloor (hsec.mono hB) i j (hH i j)
      refine ⟨w,hw,0,?_,(LateGroupSum.linear c l n).mono (LateGroupSum.linear c l n).zero
        le_rfl (by positivity) (by positivity)⟩
      rw [sub_zero]
      exact hbound.trans ((show M*Q^3*D*η = D*(M*Q^3*η) by ring).trans_le
        (mul_le_mul_of_nonneg_left hcut hD))
    obtain ⟨P₁,P₂,h₁,h₂,hadd⟩ := hpoles π hπ
    rw [hadd hU hsize (hreg hEe.le) i j]
    exact ((keep h₁).add_exact (keep h₂)).mono herr₀ hsize' hlip'
  rw [show 2*D*ε = D*ε+D*ε by ring]
  exact hmain.shift herr₀ (measurable_lateAngularRow c hU (hH i j))
    (measurable_lateAngularRow c hU (hm i j)) (herr hD hU hsize (hreg (hEe.le.trans he.2)) i j)

end QG.Scalar.Scattering

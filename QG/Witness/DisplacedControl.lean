import QG.Witness.OrbitBound

/-! Uniform control near any Schwartz displacement on the true
displaced vacua from local bounds on the three-letter words. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

def twoKicks (z g u : Label) : Sample 2 :=
  (fun j => (if j = 0 then z else g,u,⟨0,le_rfl⟩),0)

theorem continuousTwoKicks (z g : Label) : Continuous (twoKicks z g) := by
  apply Continuous.prodMk _ continuous_const
  exact continuous_pi fun i => continuous_const.prodMk (continuous_id.prodMk continuous_const)

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {V : Values H}

theorem twoKickGraph (h : Runs D V) (z g u : Label) :
    Graph (D.field u).operator (D.S.act (.disp z) (D.displaced g))
      (V 2 [.dir 0,.disp 0,.disp 1] (twoKicks z g u)) := by
  have he := h.step 2 (.dir 0) [.disp 0,.disp 1] (twoKicks z g u)
  rw [h.disp,h.disp,h.start] at he
  simpa [action,twoKicks,labelAt,Dynamics.displaced] using he

variable {ι : Type} {K : ι → Hilbert} {l : Filter ι} [l.IsCountablyGenerated]
  {A : ∀ i, Dynamics (K i) hbar} {X : ∀ i, Values (K i)}

namespace WordBounds
variable (h : WordBounds l X) (hx : ∀ i, Runs (A i) (X i))
include h hx

theorem smallKick (z g : Label) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ 𝓝 (0 : Label),
      let D := A p.1
      let x := D.S.act (.disp z) (D.displaced g)
      dist (D.S.act (.disp p.2) x) x < ε := by
  obtain ⟨M,hM,hb⟩ := h.localBound [.dir 0,.disp 0,.disp 1] (twoKicks z g 0)
  let t := (ε/2) / M
  have ht : 0 < t := by unfold t; positivity
  have hs : Tendsto (fun u : Label => twoKicks z g (t⁻¹ • u)) (𝓝 0) (𝓝 (twoKicks z g 0)) := by
    have hc : Continuous (fun u : Label => twoKicks z g (t⁻¹ • u)) :=
      (continuousTwoKicks z g).comp (continuous_const_smul t⁻¹)
    simpa only [smul_zero] using hc.tendsto (0 : Label)
  filter_upwards [(tendsto_fst.prodMk (hs.comp tendsto_snd)).eventually hb] with p hp
  have he := kickStep (twoKickGraph (hx p.1) z g (t⁻¹ • p.2)) t
  rw [smul_inv_smul₀ ht.ne',abs_of_pos ht] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hp ht.le)).trans_lt
    ((div_mul_cancel₀ _ hM.ne').trans_lt (half_lt_self hε))

/-- The symmetric half step avoids any uniformity assumption on
the projected symplectic phases. -/
theorem displacedNear (hw : ∀ i, HalfStep (A i)) (g z : Label) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ 𝓝 z, dist ((A p.1).S.act (.disp p.2) ((A p.1).displaced g))
      ((A p.1).S.act (.disp z) ((A p.1).displaced g)) < ε := by
  let d (u : Label) := (2:ℝ)⁻¹ • (u-z)
  have hd : Tendsto d (𝓝 z) (𝓝 0) := by
    have hc : Continuous d := by unfold d; fun_prop
    simpa only [d,sub_self,smul_zero] using hc.tendsto z
  have hl : Tendsto (fun p : ι × Label => (p.1,d p.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 0) :=
    tendsto_fst.prodMk (hd.comp tendsto_snd)
  filter_upwards [hl.eventually (h.smallKick hx 0 g (half_pos hε)),
    hl.eventually (h.smallKick hx z g (half_pos hε))] with p h₀ h₁
  let D := A p.1
  let W (a : Label) := D.S.act (.disp a)
  let x := D.displaced g
  have hf : dist (W (d p.2) x) x < ε/2 := by
    simpa only [displacementZero] using h₀
  have ha : z + (d p.2 + d p.2) = p.2 := by
    unfold d
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
    abel
  have he : W (d p.2) (W z (W (d p.2) x)) = W p.2 x := by
    unfold W D
    rw [hw,ha]
  change dist (W p.2 x) (W z x) < ε
  rw [← he]
  refine lt_of_le_of_lt (dist_triangle _ (W (d p.2) (W z x)) _)
    (lt_of_lt_of_eq (add_lt_add ?_ h₁) (add_halves ε))
  rwa [LinearIsometryEquiv.dist_map,LinearIsometryEquiv.dist_map]

end WordBounds
end QG.Witness

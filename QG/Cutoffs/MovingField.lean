import QG.Cutoffs.Identification
import QG.Oscillator.FieldScale
import QG.Oscillator.StrongWeyl
import QG.Spectral.Powers

/-! Closedness with varying Schwartz labels. A uniform first number
bound on the inputs controls the error from freezing the label. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral Recognition

variable {c : Constants} {H : Hilbert} {hbar : ℝ} {g s : ℕ}
    {ι : Type} {f : Filter ι} [f.NeBot]

theorem siteDisp (r : Regulator c) (a : Site) (l : Level) (z : Label) :
    (r.law a l).dyn.S.act (.disp z) = disp c.quantum (r.basis a) (r.coordinates a) z := by
  ext v
  have h := (r.law a l).schrodinger z v
  rw [r.sameSpace, r.axes] at h
  apply (r.coordinates a).injective
  apply Lp.ext
  filter_upwards [h,disp_apply c.quantum (r.basis a) (r.coordinates a) z v] with x hx hy
  exact hx.trans hy.symm

theorem siteField (r : Regulator c) (a : Site) (l : Level) (z : Label) :
    ((r.law a l).dyn.field z).operator =
      (fields c.quantum (r.basis a) (r.coordinates a) z).operator := by
  apply graphExt
  intro v w
  rw [← ((r.law a l).dyn.stone z).2 v w, ← (fields_stone c.quantum
    (r.basis a) (r.coordinates a) z).2 v w]
  simp_rw [siteDisp r a l]

theorem movingField (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    {z : ι → Label} {a : Label} {x y : ι → H.E} {v w : H.E} {C : ℝ}
    (hz : Tendsto z f (𝓝 a)) (hx : Tendsto x f (𝓝 v)) (hy : Tendsto y f (𝓝 w))
    (hC : ∀ᶠ i in f, (number hh U).graphBound 1 (x i) C)
    (hg : ∀ᶠ i in f, Graph (fields hh B U (z i)).operator (x i) (y i)) :
    Graph (fields hh B U a).operator v w := by
  let size (l : Label) := ‖B.project l.1‖ + ‖B.project l.2‖
  have hs : Continuous size :=
    ((continuous_project B).comp continuous_fst).norm.add
      ((continuous_project B).comp continuous_snd).norm
  obtain ⟨D,hD,hd⟩ := field_number_bound hh B U 0
  have he : ∀ᶠ i in f, ∃ t, Graph (fields hh B U a).operator (x i) t ∧
      dist (y i) t ≤ D * size (z i - a) * C := by
    filter_upwards [hC,hg] with i hi hfield
    obtain ⟨u,hu,hb⟩ := hi
    have hn : Graph (numberOp hh U 1) (x i) u := by simpa only [numberOp,Nat.cast_one] using hu
    obtain ⟨t,_,ht,_,_⟩ := hd a _ _ hn
    obtain ⟨s,r,hs,hr,hr'⟩ := hd (z i - a) _ _ hn
    rw [graphUnique hs (field_sub hh B U _ _ hn.choose hfield ht)] at hr
    rw [(numberOp_zero hh U _ _).mp hr] at hr'
    refine ⟨t,ht,?_⟩
    rw [dist_eq_norm]
    exact hr'.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  obtain ⟨t,ht⟩ := he.choice
  have h₀ : Tendsto (fun i => D * size (z i - a) * C) f (𝓝 0) := by
    have hl := (hs.tendsto _).comp (hz.sub_const a)
    simpa only [Function.comp_def,sub_self,size,Prod.fst_zero,Prod.snd_zero,
      project_zero,norm_zero,add_zero,mul_zero,zero_mul] using (hl.const_mul D).mul_const C
  have hw : Tendsto t f (𝓝 w) := by
    apply hy.congr_dist
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (ht.mono fun _ h => h.2) h₀
  exact fixedGraphLimit (multClosed _ freqMeas) (ht.mono fun _ h => h.1) hx hw

end QG.Cutoffs

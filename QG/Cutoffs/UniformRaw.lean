import QG.Cutoffs.Moving
import QG.Cutoffs.PositiveBottom
import QG.Cutoffs.NumberFloor
import QG.Cutoffs.UniformPrices
import QG.Cutoffs.Before

/-! Uniform raw comparison on a compact parameter family. All finite
comparisons use the actual wall and the real ground energy. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {a : Site} {b : Series}

theorem bottomNonnegLimit {ι : Type} {l : Filter ι} [l.NeBot]
    {A : ι → ScalarModel.Oscillator H hbar g s} {B : ScalarModel.Oscillator H hbar g s}
    (hr : ∀ v, Tendsto (fun i => resolvent (A i) v) l (𝓝 (resolvent B v)))
    (h : ∀ᶠ i in l, 0 ≤ (A i).bottom) : 0 ≤ B.bottom := by
  obtain ⟨x,y,hxy,hx,hy⟩ := rawRecovery hr B.attained
  have hv := (Complex.continuous_re.tendsto _).comp (hx.inner (𝕜 := ℂ) hy)
  rw [← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    B.dyn.S.normalized,Complex.one_re,mul_one] at hv
  apply ge_of_tendsto hv
  filter_upwards [h] with i hi
  obtain ⟨hm,he⟩ := hxy i
  rw [Function.comp_apply,← he]
  exact (mul_nonneg hi (sq_nonneg _)).trans ((A i).lower ⟨x i,hm⟩)

variable {Ω : Type} [TopologicalSpace Ω] {q : Approximation.Degrees}
    {P : Ω → Expansion (g+s)}
    {A : ℕ × Wall → Ω → ScalarModel.Oscillator H hbar g s}
    {B : Ω → ScalarModel.Oscillator H hbar g s}

structure RawFamily (a : Site) (b : Series) (q : Approximation.Degrees)
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (P : Ω → Expansion (g+s))
    (A : ℕ × Wall → Ω → ScalarModel.Oscillator H hbar g s)
    (B : Ω → ScalarModel.Oscillator H hbar g s) : Prop where
  prices : UniformPrices q P
  actions : ∀ d p, Continuous fun θ => core hh U (polyQuant hbar ((P θ).jet d) p)
  floor : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ m in degreeTail a b, ∀ θ,
    NumberFloor hh U 1 σ ((P θ).jet m.1)
  finite : ∀ᶠ m in degreeTail a b, ∀ θ, WallLaw hh U b m.1 m.2 ((P θ).jet m.1) (A m θ).raw
  graph : ∀ θ, HermiteClosure hh U ((P θ).action hh U) (B θ).raw
  compact : ∀ θ, IsCompactOperator (resolvent (B θ))

namespace RawFamily

variable (h : RawFamily a b q hh U P A B)
include h

theorem joint (θ : Ω) :
    OnPolynomials (degreeTail a b ×ˢ 𝓝 θ) (fun z => A z.1 z.2)
      hh U ((P θ).action hh U) := by
  intro p
  have hd : Tendsto Prod.fst (degreeTail a b) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hj := h.prices.coreActions hh U p
  have hc := hj.continuous (Eventually.of_forall fun d => h.actions d p).frequently
  have hm := (movingOfUniform hj hc θ).comp (hd.prodMap tendsto_id)
  have hw := hm.add ((wallImageZero hh U b p a).comp tendsto_fst)
  rw [add_zero] at hw
  refine ⟨_,?_,hw⟩
  filter_upwards [tendsto_fst.eventually h.finite] with z hz
  have hg := (hz z.2).graph p
  rw [wall_quant_core] at hg
  exact hg

theorem moving :
    MovingLimit (degreeTail a b) (fun m θ => resolvent (A m θ)) (fun θ => resolvent (B θ)) ∧
    MovingLimit (degreeTail a b) (fun m θ => (A m θ).bottom) (fun θ => (B θ).bottom) := by
  let _ := degreeNonempty a b
  obtain ⟨σ,hσ,hf⟩ := h.floor
  have hboth (θ : Ω) :
      Tendsto (fun z => resolvent (A z.1 z.2)) (degreeTail a b ×ˢ 𝓝 θ) (𝓝 (resolvent (B θ))) ∧
      Tendsto (fun z => (A z.1 z.2).bottom) (degreeTail a b ×ˢ 𝓝 θ) (𝓝 (B θ).bottom) := by
    have hd : ∀ᶠ z in degreeTail a b ×ˢ 𝓝 θ,
        ControlsNumber (numberOp hh U 1) (A z.1 z.2).raw (Real.sqrt σ)⁻¹ ∧
        0 ≤ (A z.1 z.2).bottom := by
      filter_upwards [tendsto_fst.eventually (h.finite.and hf)] with z hz
      have hp := (hz.2 z.2).wall b z.1.1 z.1.2
      have hc := (hz.1 z.2).onCore
      exact ⟨hp.controls hσ hc,hp.bottom hσ hc⟩
    have hr := (h.joint θ).resolvents (h.graph θ)
    have hn := normResolventOfNumber hh U hr (h.compact θ) (by positivity) (hd.mono fun _ => And.left)
    have hb := hd.mono fun _ => And.right
    exact ⟨hn,bottomFromNorm hn hb (bottomNonnegLimit hr hb)⟩
  exact ⟨fun θ => (hboth θ).1,fun θ => (hboth θ).2⟩

theorem uniform [CompactSpace Ω] :
    TendstoUniformly (fun m θ => resolvent (A m θ)) (fun θ => resolvent (B θ)) (degreeTail a b) ∧
    TendstoUniformly (fun m θ => (A m θ).bottom) (fun θ => (B θ).bottom) (degreeTail a b) := by
  let _ := degreeNonempty a b
  exact ⟨h.moving.1.uniform,h.moving.2.uniform⟩

end RawFamily
end QG.Cutoffs

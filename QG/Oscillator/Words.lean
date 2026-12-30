import QG.Oscillator.Powers
import QG.Oscillator.Smooth

/-! Continuous parameter families in the successive domains of the four letters. Every
suffix may start at an arbitrary smooth number vector. -/
noncomputable section
open Filter
open scoped Topology
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {X : Type} [TopologicalSpace X]

theorem SmoothFamily.add_smul {U : H.E ≃ₗᵢ[ℂ] Osc n} {f g : X → H.E} (hf : SmoothFamily hh U f)
    (hg : SmoothFamily hh U g) (a : ℝ) : SmoothFamily hh U (fun x => f x + a • g x) := by
  intro k
  obtain ⟨u,hu,hu'⟩ := hf k
  obtain ⟨v,hv,hv'⟩ := hg k
  exact ⟨_,hu.add (hv.const_smul a),fun x => graph_add_smul (hu' x) (hv' x) a⟩

theorem WallLaw.smooth {U : H.E ≃ₗᵢ[ℂ] Osc n} {b : Series} {d : ℕ} {w : Wall}
    {q : SymbolPoly n} {T : PartialOp H} (h : WallLaw hh U b d w q T) {f : X → H.E}
    (hf : SmoothFamily hh U f) :
    ∃ y : X → H.E, SmoothFamily hh U y ∧ ∀ x, Graph T (f x) (y x) := by
  obtain ⟨v,_,hv⟩ := hf (d/2+1)
  have hex (x : X) : ∃ y, Graph T (f x) y := graphExists.mp (h.domain.symm ▸ (hv x).choose)
  choose y hy using hex
  refine ⟨y,?_,hy⟩
  intro k
  obtain ⟨t,ht,hg⟩ := hf (k+(d/2+1))
  obtain ⟨C,_,hc⟩ := h.upper k
  have aux {x u p : H.E} (hx : Graph (numberOp hh U (k+(d/2+1))) x p)
      (hu : Graph T x u) : ∃ z, Graph (numberOp hh U k) u z ∧ ‖z‖ ≤ C * ‖p‖ := by
    obtain ⟨u',z,hu',hz,hb⟩ := hc x p hx
    exact ⟨z, graphUnique hu' hu ▸ hz, hb⟩
  choose z hz _ using fun x => aux (hg x) (hy x)
  refine ⟨z,continuous_iff_continuousAt.mpr fun x => ?_,hz⟩
  have hle (u : X) : dist (z u) (z x) ≤ C * dist (t u) (t x) := by
    obtain ⟨a,ha,hb⟩ := aux (graph_sub (hg u) (hg x)) (graph_sub (hy u) (hy x))
    rwa [dist_eq_norm, dist_eq_norm, ← graphUnique ha (graph_sub (hz u) (hz x))]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) hle
    (by simpa using ((ht.tendsto x).dist (tendsto_const_nhds (x := t x))).const_mul C)

namespace FiniteModel

variable {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {b : Series} {d : ℕ}
    {w : Wall} {q : SymbolPoly (g+s)} {r : H.E} {A : ScalarModel.Oscillator H hbar g s}
    (h : FiniteModel hh B U b d w q r A)
include h

theorem smooth_energy {f : X → H.E} (hf : SmoothFamily hh U f) :
    ∃ y : X → H.E, SmoothFamily hh U y ∧ ∀ x, Graph A.dyn.energy.operator (f x) (y x) := by
  obtain ⟨y,hs,hy⟩ := h.wall.smooth hf
  refine ⟨_,hs.add_smul hf (-A.bottom),fun x => (A.shifted _ _).mpr ?_⟩
  simpa only [neg_smul, ← sub_eq_add_neg, sub_add_cancel] using hy x

theorem flight_bound (hn : 0 < g+s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : {z : ℂ // 0 ≤ z.re}) x y,
      Graph (numberOp hh U (k*(d/2+1))) x y →
      ∃ t, Graph (numberOp hh U (k*(d/2+1))) (flight A.dyn.energy ζ x) t ∧ ‖t‖ ≤ C * ‖y‖ := by
  obtain ⟨C,hC,h₁⟩ := h.energy_of_number k
  obtain ⟨D,hD,h₂⟩ := h.number_of_energy hn k
  refine ⟨D*C,by positivity,fun ζ x y hy => ?_⟩
  obtain ⟨u,hu,hb⟩ := h₁ x y hy
  obtain ⟨v,hv,hl⟩ := h₂ _ _ (flight_power A.dyn.energy ζ k hu)
  refine ⟨v,hv,hl.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((flight_norm_le _ _ _).trans hb) hD.le

theorem smooth_flight (hn : 0 < g+s) {f : X → H.E} (hf : SmoothFamily hh U f)
    {ζ : X → {z : ℂ // 0 ≤ z.re}} (hζ : Continuous ζ) :
    SmoothFamily hh U (fun x => flight A.dyn.energy (ζ x) (f x)) := by
  apply smooth_of_bound hh U ((continuous_flight A.dyn.energy).comp (hζ.prodMk hf.continuous))
  intro k
  obtain ⟨t,ht,hg⟩ := hf (k*(d/2+1))
  obtain ⟨C,hC,hb⟩ := h.flight_bound hn k
  have hex (x : X) : ∃ v, Graph (numberOp hh U k) (flight A.dyn.energy (ζ x) (f x)) v ∧
      ‖v‖ ≤ C * ‖t x‖ := by
    obtain ⟨u,hu,h₁⟩ := hb (ζ x) _ _ (hg x)
    obtain ⟨v,hv,h₂⟩ := number_mono hh U (show k ≤ k*(d/2+1) by rw [Nat.mul_succ]; omega) hu
    exact ⟨v,hv,h₂.trans h₁⟩
  choose v hv hle using hex
  refine ⟨v,hv,fun x => ⟨C * (‖t x‖ + 1),?_⟩⟩
  filter_upwards [(ht.tendsto x).norm.eventually_le_const (lt_add_one _)] with y hy
  exact (hle y).trans (mul_le_mul_of_nonneg_left hy hC.le)

theorem smooth_vacuum (hn : 0 < g+s) :
    SmoothFamily hh U (fun _ : X => A.dyn.S.vacuum) := by
  intro k
  obtain ⟨z,hz⟩ := h.eigenvector hn A.attained k
  exact ⟨fun _ => z,continuous_const,fun _ => hz⟩

theorem smooth_insert (hn : 0 < g+s) (l : Fin n × Insertion) {f : X → H.E}
    (hf : SmoothFamily hh U f) {p : X → Params n} {a : X → Fin n → ℝ}
    (hp : Continuous p) (ha : Continuous a) :
    ∃ y : X → H.E, SmoothFamily hh U y ∧
      ∀ x, Graph (insertOp A.dyn (p x) (a x) l) (f x) (y x) := by
  rcases l with ⟨i,l⟩
  let z (x : X) := (p x i).1 + a x i • (p x i).2.1
  have hz : Continuous z := by unfold z; fun_prop
  cases l with
  | energy => exact h.smooth_energy hf
  | heat =>
    let ζ : X → {t : ℂ // 0 ≤ t.re} := fun x =>
      ⟨(p x i).2.2.val + Complex.I * (a x i / hbar : ℝ), by
        simpa using (p x i).2.2.property⟩
    have hζ : Continuous ζ := by unfold ζ; fun_prop
    exact ⟨_,h.smooth_flight hn hf hζ,fun _ => ⟨Submodule.mem_top, rfl⟩⟩
  | displacement =>
    refine ⟨_,hf.disp B hz,fun x => ?_⟩
    rw [insertOp, h.displacement]
    exact ⟨Submodule.mem_top,rfl⟩
  | generator =>
    obtain ⟨y,hs,hy⟩ := hf.field B hz
    refine ⟨y,hs,fun x => ?_⟩
    rw [insertOp, h.field]
    exact hy x

/-- Rightmost letter first. Every intermediate output is again smooth. -/
theorem smooth_word (hn : 0 < g+s) (l : Pattern n) {f : X → H.E}
    (hf : SmoothFamily hh U f) {p : X → Params n} {a : X → Fin n → ℝ}
    (hp : Continuous p) (ha : Continuous a) :
    ∃ y : X → H.E, SmoothFamily hh U y ∧
      ∀ x, Targets.Evaluates (l.map (insertOp A.dyn (p x) (a x))) (f x) (y x) := by
  induction l with
  | nil => exact ⟨f,hf,fun _ => rfl⟩
  | cons l t ih =>
    obtain ⟨u,hs,hu⟩ := ih
    obtain ⟨y,hy,hg⟩ := h.smooth_insert hn l hs hp ha
    exact ⟨y,hy,fun x => ⟨⟨u x,(hg x).choose⟩,hu x,(hg x).choose_spec⟩⟩

theorem column (hn : 0 < g+s) (l : Pattern n) :
    ∃ y : Params n × (Fin n → ℝ) → H.E, SmoothFamily hh U y ∧
      ∀ x, ColumnAt A.dyn l x.1 [] x.2 (y x) :=
  h.smooth_word hn l (h.smooth_vacuum hn) continuous_fst continuous_snd

end FiniteModel
end QG.Oscillator

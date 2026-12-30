import QG.Oscillator.Relative
import QG.Oscillator.NumberScale
import QG.Oscillator.PerturbCore
import QG.Oscillator.DisplacedDomain
import QG.Spectral.CompactDiagonal

/-! The unsubtracted finite Hamiltonian on the maximal number domain. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel QG.Geometry Spectral

variable {H : Hilbert} {hbar : ℝ} {n g s : ℕ}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem core_graph {q : SymbolPoly n} {T : PartialOp H}
    (hcore : OnCore T U hbar (fun f w => Represents U w (quantize hbar q f))) (p : CorePoly n) :
    Graph T (core hh U p) (core hh U (polyQuant hbar q p)) :=
  ((onCore_iff hh U T q).mp hcore _ _).mpr (subset_closure ⟨p, rfl⟩)

/-- Transfer a closed inequality in the input and output from Hermites to every graph pair. -/
theorem core_closed {q : SymbolPoly n} {T : PartialOp H}
    (hcore : OnCore T U hbar (fun f w => Represents U w (quantize hbar q f)))
    {S : Set (H.E × H.E)} (hs : IsClosed S)
    (hp : ∀ p, (core hh U p, core hh U (polyQuant hbar q p)) ∈ S)
    {x y : H.E} (hx : Graph T x y) : (x,y) ∈ S :=
  closure_minimal (Set.range_subset_iff.mpr hp) hs (((onCore_iff hh U T q).mp hcore _ _).mp hx)

theorem wall_degree (b : Series) {d : ℕ} (hd : Even d) (w : Wall) (q : SymbolPoly n)
    (hq : ∀ a ∈ q, a.2.length ≤ d) : ∀ a ∈ addWall b d w q, a.2.length ≤ 2*(d/2+1) := by
  intro a ha
  rw [Nat.mul_add, Nat.two_mul_div_two_of_even hd]
  rcases addWall_degree hd ha with h | h
  · exact (hq a h).trans (Nat.le_add_right _ _)
  · omega

/-- All statements concern the same operator, with the raw energy origin. -/
structure WallLaw (b : Series) (d : ℕ) (w : Wall) (q : SymbolPoly n) (T : PartialOp H) : Prop where
  even : Even d
  degree : ∀ a ∈ q, a.2.length ≤ d
  selfAdjoint : IsSelfAdjoint T
  onCore : OnCore T U hbar (fun f v => Represents U v (quantize hbar (addWall b d w q) f))
  domain : T.domain = (numberOp hh U (d/2+1)).domain
  shift : ∃ R : ℝ, 0 < R ∧ (∀ v y, Graph T v y → -R * ‖v‖^2 ≤ (⟪v,y⟫_ℂ).re) ∧
    ∃ S : Op H, IsCompactOperator S ∧ InverseAt T (-(R : ℂ)) S
  coercive : ∃ C : ℝ, 0 < C ∧ ∀ p,
    ‖core hh U (weight hh U (powerWeight (d/2+1)) p)‖ ≤
      C * (‖core hh U (polyQuant hbar (addWall b d w q) p)‖ + ‖core hh U p‖)

/-- Every lower polynomial of degree at most d, with the prescribed confining term. -/
theorem wall_law (hn : 0 < n) (b : Series) {d : ℕ} (hd : Even d) (w : Wall)
    (q : SymbolPoly n) (hq : ∀ a ∈ q, a.2.length ≤ d) :
    ∃ T, WallLaw hh U b d w q T := by
  obtain ⟨R, C, hR, hC, h⟩ := wall_estimates hh U hn b hd (coeffNorm_nonneg q)
  have hb := h w q hq le_rfl
  obtain ⟨l, u, hl, hu, ha⟩ := wall_comparison hh hn b d
  let a := wallWeight (n := n) hbar b d w
  have ha₀ (m : Occupation n) : 0 ≤ a m :=
    (mul_nonneg hl.le (powerWeight_pos _ _).le).trans (ha w m).1
  have ht := weight_cofinite hl (d/2) (a := a) (fun m => (ha w m).1)
  let B := occupationBasis hh U
  obtain ⟨K, hK, hk, _, _⟩ :=
    compact_resolvent_diagonal_nonneg B (basisOperator B a) ht ha₀ hR
  obtain ⟨T, S, hdom, hsa, hS, hi, hc⟩ := perturb_core hh U (addWall b d w q)
    (weight hh U a) hk hK (weight_core hh U a) (fun p => (hb p).1)
  refine ⟨T, hd, hq, hsa, hc, hdom.trans ?_, ⟨R, hR, ?_, S, hS, hi⟩,
    C, hC, fun p => (hb p).2.2⟩
  · exact weight_domain hh U a _ hl hu (fun m => (ha w m).1) (fun m => (ha w m).2)
  · intro v y hg
    exact core_closed hh U hc (S := {p | -R * ‖p.1‖ ^ 2 ≤ (⟪p.1,p.2⟫_ℂ).re})
      (isClosed_le (by fun_prop) (by fun_prop)) (fun p => (hb p).2.1) hg

namespace WallLaw
variable {hh U} {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly n} {T : PartialOp H}
variable (h : WallLaw hh U b d w q T)
include h

theorem graph (p : CorePoly n) :
    Graph T (core hh U p) (core hh U (polyQuant hbar (addWall b d w q) p)) :=
  core_graph hh U h.onCore p

theorem schwartz (v y : H.E) :
    Graph T v y ↔ (v,y) ∈ closure {a : H.E × H.E | ∃ f : SchwartzMap (Coord n) ℂ,
      Represents U a.1 f ∧ Represents U a.2 (quantize hbar (addWall b d w q) f)} :=
  schwartz_closure hh _ h.selfAdjoint h.onCore v y

theorem unique {T' : PartialOp H}
    (hc : OnCore T' U hbar (fun f v => Represents U v (quantize hbar (addWall b d w q) f))) :
    T = T' := by
  apply Recognition.graphExt
  intro v y
  rw [(onCore_iff hh U _ _).mp h.onCore, (onCore_iff hh U _ _).mp hc]

theorem graph_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ v y, Graph T v y →
      ∃ z, Graph (numberOp hh U (d/2+1)) v z ∧ ‖z‖ ≤ C * (‖y‖ + ‖v‖) := by
  obtain ⟨C, hC, hb⟩ := h.coercive
  refine ⟨C, hC, fun v y hv => ?_⟩
  let i := core hh U
  let a := i.comp (polyQuant hbar (addWall b d w q))
  let t := i.comp (weight hh U (powerWeight (d/2+1)))
  have hv' : (v,y) ∈ closure (Set.range fun p => (i p, a p)) :=
    ((onCore_iff hh U T (addWall b d w q)).mp h.onCore v y).mp hv
  have ht (p) : Graph (numberOp hh U (d/2+1)) (i p) (t p) :=
    numberOp_poly hh U (d/2+1) p
  have hb' (p) : ‖t p‖ ≤ C * (‖a p‖ + ‖i p‖) := hb p
  exact graph_transfer_of_core_bound (H := H) (K := H) (numberOp_closed hh U (d/2+1))
    i a t (ContinuousLinearMap.id ℂ H.E) C ht hb' hv'

end WallLaw

theorem WallLaw.displacement {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)} {T : PartialOp H}
    (h : WallLaw hh U b d w q T) (B : Resolution g s) (z : Label) (v : H.E) (hv : v ∈ T.domain) :
    disp hh B U z v ∈ T.domain := by
  apply displaced_domain hh B U _ h.selfAdjoint h.onCore _
    (wall_degree b h.even w q h.degree) _ z v hv
  rw [halfWeight_even]
  exact h.coercive

end QG.Oscillator

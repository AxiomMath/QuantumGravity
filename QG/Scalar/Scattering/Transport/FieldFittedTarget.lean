import QG.Scalar.Scattering.Transport.FieldReserveOutput
import QG.Scalar.Scattering.Transport.FieldExpansion
import QG.Scalar.Scattering.Transport.FieldAction
import QG.Scalar.Scattering.Gram
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellReserve

/-! The two types of outputs of the fitted comparison before free inversion.
A radial term retains its spatial operator so that it can still be tested
against the finite-rank frame in the next factor. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialDelay UpperClock

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
  {V : CellReserve.Data x M ϑ} {j : ℕ} {T : Op x.H} {u : ℝ → x.H.E}

/-- The outgoing complementary column is in one fixed occupation lane. -/
structure FieldReserveMap (V : CellReserve.Data x M ϑ) (j : ℕ) (T : Op x.H) : Prop where
  bound : ‖T‖ ≤ 1
  spatial : ∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))
  vacuum : Commute T (x.F.number.P {(0 : ℝ)})
  active : V.blocks.active j
  lane : (∀ v, T v ∈ V.fourSpace j) ∨
    ∃ m : ℕ, (V.blocks.d j)^8 < (m : ℝ) ∧ ∀ v, T v ∈ V.largeSpace j m

theorem FieldReserveMap.fixed (h : FieldReserveMap V j T) (v : x.H.E) :
    V.R j (T v) = T v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  apply Submodule.le_topologicalClosure
  rcases h.lane with hL | ⟨m,_,hL⟩
  · exact (le_sup_left : V.fourSpace j ≤ V.fourSpace j ⊔ ⨆ k, V.largeSpace j k) (hL v)
  · exact ((le_iSup (V.largeSpace j) m).trans le_sup_right) (hL v)

theorem FieldReserveMap.output (h : FieldReserveMap V j T) (hu : u ∈ fieldFamilies x) :
    RadialOutput x ϑ (fun t => x.F.free (-t) (T (u t))) := by
  rcases h.lane with hL | ⟨m,hm,hL⟩
  · exact fieldReserveOutput_four V j h.active T h.bound h.spatial hL hu
  · exact fieldReserveOutput_large V j m h.active hm T h.bound h.spatial hL hu

/-- Finite split terms and actual spatial images in individual reserve lanes. -/
inductive FieldFitted (V : CellReserve.Data x M ϑ) : (ℝ → x.H.E) → Prop where
  | split {u : ℝ → x.H.E} : u ∈ fieldFamilies x → FieldFitted V u
  | radial {j : ℕ} {T : Op x.H} {u : ℝ → x.H.E} : FieldReserveMap V j T → u ∈ fieldFamilies x →
      FieldFitted V (fun t => T (u t))
  | add {u v : ℝ → x.H.E} : FieldFitted V u → FieldFitted V v → FieldFitted V (u + v)

theorem FieldFitted.smul (h : FieldFitted V u) (z : ℂ) : FieldFitted V (z • u) := by
  induction h with
  | split hu => exact .split ((fieldFamilies _).smul_mem _ hu)
  | @radial j T u hT hu =>
    have he : z • (fun t => T (u t)) = fun t => T ((z • u) t) := by
      funext t
      rw [Pi.smul_apply, Pi.smul_apply, map_smul]
    rw [he]
    exact .radial hT ((fieldFamilies _).smul_mem _ hu)
  | add _ _ ih ik => rw [smul_add]; exact .add ih ik

def fieldFittedTarget (V : CellReserve.Data x M ϑ) : Submodule ℂ (ℝ → x.H.E) where
  carrier := {u | FieldFitted V u}
  zero_mem' := .split (fieldFamilies _).zero_mem
  add_mem' := fun h k => .add h k
  smul_mem' := fun z _ h => FieldFitted.smul h z

theorem FieldFitted.output (h : FieldFitted V u) :
    FieldOutput x ϑ (fun t => x.F.free (-t) (u t)) := by
  induction h with
  | split hu => exact .split (fieldFamilies_split hu)
  | radial hT hu => exact .radial (hT.output hu)
  | @add u v _ _ ih ik =>
    have he : (fun t => x.F.free (-t) ((u+v) t)) =
        (fun t => x.F.free (-t) (u t)) + (fun t => x.F.free (-t) (v t)) := by
      funext t
      rw [Pi.add_apply, Pi.add_apply, map_add]
    rw [he]
    exact .add ih ik

theorem fieldFittedOutput {out : Bool} (hu : u ∈ fieldClose out (fieldFittedTarget V)) :
    FieldApproximation x (FieldOutput x ϑ) out (fun t => x.F.free (-t) (u t)) := by
  intro ε hε
  obtain ⟨w,hw,h⟩ := hu ε hε
  refine ⟨_,FieldFitted.output (V := V) (u := w) hw,?_⟩
  filter_upwards [h] with t ht
  rwa [← map_sub, free_norm]

theorem fieldFamilies_to_fitted {out : Bool} (V : CellReserve.Data x M ϑ)
    (hu : u ∈ fieldClose out (fieldFamilies x)) : u ∈ fieldClose out (fieldFittedTarget V) := by
  intro ε hε
  obtain ⟨w,hw,h⟩ := hu ε hε
  exact ⟨w, FieldFitted.split hw, h⟩

end QG.Scalar.Scattering

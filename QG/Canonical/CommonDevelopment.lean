import QG.ScalarModel.Causal

/-! Geometric comparison of open waits in Volume II, `sp:II:c1`. -/

noncomputable section
namespace QG.Canonical.CommonDevelopment
open QG.ScalarModel

open scoped BigOperators

structure CauchyData where
  metric : Space3 → Mat3
  curvature : Space3 → Mat3
  scalar : Function3
  normalScalar : Function3

/-- Convert the momentum densities to the second fundamental form and the future unit
normal derivative of the scalar, with the ADM signs of `developsFrom`. -/
def cauchyData (c : Constants) (a : Aux) (y : Amp) : CauchyData where
  metric := spatialMetric c y a
  curvature r :=
    let h := spatialMetric c y a r
    let P := spatialMomentum c y a r
    (c.gamma / Real.sqrt h.det) • (h * P * h - (dot3 h P / 2) • h)
  scalar := position y sc
  normalScalar r := velocity y sc r / Real.sqrt (spatialMetric c y a r).det

structure SliceIdentification (O O' : Set Space3) where
  toFun : Space3 → Space3
  invFun : Space3 → Space3
  maps : Set.MapsTo toFun O O'
  invMaps : Set.MapsTo invFun O' O
  leftInv : Set.LeftInvOn invFun toFun O
  rightInv : Set.LeftInvOn toFun invFun O'
  smooth : ∀ n : ℕ, ContDiffOn ℝ n toFun O ∧ ContDiffOn ℝ n invFun O'

def tensorPair (T : Mat3) (u v : Space3) : ℝ :=
  ∑ i, ∑ j, T i j * u i * v j

def SliceIdentification.matches {O O' : Set Space3} (σ : SliceIdentification O O')
    (a b : CauchyData) : Prop :=
  ∀ r ∈ O,
    let s := σ.toFun r
    let D := fderiv ℝ σ.toFun r
    a.scalar r = b.scalar s ∧ a.normalScalar r = b.normalScalar s ∧
      ∀ u v,
        tensorPair (a.metric r) u v = tensorPair (b.metric s) (D u) (D v) ∧
        tensorPair (a.curvature r) u v = tensorPair (b.curvature s) (D u) (D v)

structure Wait where
  metric : Metric4
  scalar : Function4
  times : Set ℝ
  time : ℝ
  time_mem : time ∈ times
  cauchy : CauchyData

def Wait.domain (A : Wait) (O : Set Space3) : Set Four :=
  _root_.interior (development A.metric A.times A.time O)

/-- An open subdevelopment contains the initial open slice and every causal
segment from its points toward that slice within the original wait. -/
structure IsSubdevelopment (A : Wait) (O : Set Space3) (U : Set Four) : Prop where
  isOpen : IsOpen U
  inside : U ⊆ A.domain O
  slice : ∀ r ∈ O, (A.time, r) ∈ U
  towardsSlice : ∀ p ∈ U, ∀ q : Four, q.1 ∈ A.times →
    ((A.time ≤ q.1 ∧ Reaches A.metric A.times q p) ∨
      (q.1 ≤ A.time ∧ Reaches A.metric A.times p q)) → q ∈ U

/-- A time-orientation-preserving isometry of open subdevelopments extending
the given spatial identification and carrying the scalar. -/
structure Identification (A B : Wait) {O O' : Set Space3} (σ : SliceIdentification O O') where
  source : Set Four
  target : Set Four
  source_domain : IsSubdevelopment A O source
  target_domain : IsSubdevelopment B O' target
  toFun : Four → Four
  invFun : Four → Four
  maps : Set.MapsTo toFun source target
  invMaps : Set.MapsTo invFun target source
  leftInv : Set.LeftInvOn invFun toFun source
  rightInv : Set.LeftInvOn toFun invFun target
  onSlice : ∀ r ∈ O, toFun (A.time, r) = (B.time, σ.toFun r)
  smooth : ∀ n : ℕ, ContDiffOn ℝ n toFun source ∧ ContDiffOn ℝ n invFun target
  carriesScalar : ∀ p ∈ source, A.scalar p = B.scalar (toFun p)
  isometry : ∀ p ∈ source, ∀ u v, metricPair (A.metric p) u v =
    metricPair (B.metric (toFun p)) (fderiv ℝ toFun p u) (fderiv ℝ toFun p v)
  future : ∀ p ∈ source, ∀ v, metricPair (A.metric p) v v < 0 →
    (0 < v.1 ↔ 0 < (fderiv ℝ toFun p v).1)

namespace Identification

variable {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}

/-- The common development covers every open comparison of the same data in
the given two waits. The resulting identification extends each comparison. -/
def IsFull (F : Identification A B σ) : Prop :=
  ∀ G : Identification A B σ, G.source ⊆ F.source ∧ G.target ⊆ F.target ∧
    Set.EqOn F.toFun G.toFun G.source

/-- Interior limits in both waits continue the same comparison. -/
def Continues (F : Identification A B σ) : Prop :=
  ∀ (p : ℕ → Four) (u v : Four), (∀ n, p n ∈ F.source) →
    Filter.Tendsto p Filter.atTop (nhds u) →
    Filter.Tendsto (F.toFun ∘ p) Filter.atTop (nhds v) →
    u ∈ A.domain O → v ∈ B.domain O' → u ∈ F.source ∧ F.toFun u = v

def transportMarks (F : Identification A B σ) {ι : Type*} (m : ι → F.source) : ι → F.target :=
  fun i => ⟨F.toFun (m i), F.maps (m i).property⟩

def returnMarks (F : Identification A B σ) {ι : Type*} (m : ι → F.target) : ι → F.source :=
  fun i => ⟨F.invFun (m i), F.invMaps (m i).property⟩

theorem return_transportMarks (F : Identification A B σ) {ι : Type*} (m : ι → F.source) :
    F.returnMarks (F.transportMarks m) = m := by
  funext i
  exact Subtype.ext (F.leftInv (m i).property)

theorem transport_returnMarks (F : Identification A B σ) {ι : Type*} (m : ι → F.target) :
    F.transportMarks (F.returnMarks m) = m := by
  funext i
  exact Subtype.ext (F.rightInv (m i).property)

theorem transportMarks_slice (F : Identification A B σ) {ι : Type*}
    (r : ι → Space3) (hr : ∀ i, r i ∈ O) (i : ι) :
    (F.transportMarks (fun j => ⟨(A.time, r j), F.source_domain.slice _ (hr j)⟩) i : Four) =
      (B.time, σ.toFun (r i)) :=
  F.onSlice (r i) (hr i)

end Identification

def Agrees (A B : Wait) : Prop :=
  ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
    σ.matches A.cauchy B.cauchy → ∃ F : Identification A B σ, F.IsFull ∧ F.Continues

end QG.Canonical.CommonDevelopment

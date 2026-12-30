import QG.Scalar.Fields.Operators.PlaneVacuum
import QG.Recognition.Total
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Orthogonal symplectic transformations of a finite ordinary Weyl plane,
implemented on the original carrier with its full multiplicity. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Approximation QG.Recognition
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding.AxialPlaneAction

open Fields

variable {H : Hilbert} {n : ℕ} (A : PlaneAction H n)

private def orbit (p : PhaseSpace n × A.spectator.E) : H.E :=
  A.W p.1 (A.includeGround p.2)

private theorem orbit_total : Total (orbit A) :=
  (totalSpan _).mpr A.orbit_total

private theorem orbit_gram (a b : PhaseSpace n) (u v : A.spectator.E) :
    ⟪orbit A (a,u), orbit A (b,v)⟫_ℂ =
      phase 1 ⟪quarter (-a),b⟫_ℝ * (weightG 1 (b-a) : ℂ) * ⟪u,v⟫_ℂ := by
  rw [orbit, orbit, A.undo, A.mul, inner_smul_right, A.vacuum, ← mul_assoc]
  congr 3
  abel_nf

variable (T : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n)
  (hT : ∀ a b, ⟪quarter (T a), T b⟫_ℝ = ⟪quarter a,b⟫_ℝ)
include hT

private theorem implement_exists :
    ∃ U : Unitary H H, ∀ a v, U (orbit A (a,v)) = orbit A (T a,v) := by
  let O (p : PhaseSpace n × A.spectator.E) := orbit A (T p.1,p.2)
  have hr : Set.range O = Set.range (orbit A) := by
    ext z
    constructor
    · rintro ⟨⟨a,v⟩, rfl⟩
      exact ⟨(T a,v), rfl⟩
    · rintro ⟨⟨a,v⟩, rfl⟩
      exact ⟨(T.symm a,v), by simp [O]⟩
  have ht : Total O := by
    rw [totalSpan, hr]
    exact A.orbit_total
  have hg : Matrix.gram ℂ (orbit A) = Matrix.gram ℂ O := by
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [Matrix.gram_apply, O, orbit_gram, ← map_neg, hT, ← map_sub, weightG, T.norm_map]
  obtain ⟨U, hU⟩ := totalEquiv (orbit_total A) ht hg
  exact ⟨U, fun a v => hU (a,v)⟩

/-- The unitary applies the isometric symplectic map to the finite Weyl
coordinates and fixes the whole Gaussian ground multiplicity. -/
def implement : Unitary H H := (implement_exists A T hT).choose

theorem implement_orbit (a : PhaseSpace n) (v : A.spectator.E) :
    implement A T hT (A.W a (A.includeGround v)) =
      A.W (T a) (A.includeGround v) :=
  (implement_exists A T hT).choose_spec a v

theorem implement_ground (v : A.spectator.E) :
    implement A T hT (A.includeGround v) = A.includeGround v := by
  simpa only [map_zero, A.zero] using implement_orbit A T hT 0 v

/-- The implementer intertwines all Weyl displacements on the plane. -/
theorem implement_weyl (a : PhaseSpace n) (x : H.E) :
    implement A T hT (A.W a x) = A.W (T a) (implement A T hT x) := by
  let U := implement A T hT
  have h : (A.W a).trans U = U.trans (A.W (T a)) := by
    apply unitaryOnTotal (orbit_total A)
    rintro ⟨b,v⟩
    change U (A.W a (A.W b (A.includeGround v))) =
      A.W (T a) (U (A.W b (A.includeGround v)))
    simp only [A.mul, map_smul, U, implement_orbit, map_add, hT]
  exact DFunLike.congr_fun h x

/-- Outside displacements that commute with every plane Weyl displacement
and preserve its Gaussian ground multiplicity commute with the exchange. -/
theorem implement_commute (V : Unitary H H)
    (hW : ∀ a x, V (A.W a x) = A.W a (V x))
    (hG : ∀ x ∈ A.ground, V x ∈ A.ground) (x : H.E) :
    implement A T hT (V x) = V (implement A T hT x) := by
  let U := implement A T hT
  have he : V.trans U = U.trans V := by
    apply unitaryOnTotal (orbit_total A)
    rintro ⟨a,v⟩
    let v' : A.spectator.E := ⟨V (A.includeGround v), hG _ v.property⟩
    change U (V (A.W a (A.includeGround v))) = V (U (A.W a (A.includeGround v)))
    dsimp only [U]
    rw [hW, show V (A.includeGround v) = A.includeGround v' from rfl,
      implement_orbit, implement_orbit, hW]
    rfl
  exact DFunLike.congr_fun he x

open private packet packet_int from QG.Scalar.Fields.Operators.PlaneVacuum

omit hT in
/-- A unitary with an orthogonal coordinate action preserves the original
Gaussian averaging integral, with the same Euclidean measure. -/
theorem average_covariant (V : Unitary H H)
    (G : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n)
    (hV : ∀ a x, V (A.W a x) = A.W (G a) (V x)) (x : H.E) :
    V (A.average x) = A.average (V x) := by
  let M := V.toLinearIsometry.toContinuousLinearMap
  change M (∫ a, packet A x a) = ∫ a, packet A (V x) a
  rw [← M.integral_comp_comm (packet_int A x)]
  calc
    _ = ∫ a, packet A (V x) (G a) := by
      apply integral_congr_ae
      filter_upwards with a
      change V ((weightG 1 a : ℂ) • A.W a x) = (weightG 1 (G a) : ℂ) • A.W (G a) (V x)
      rw [map_smul, hV]
      simp only [weightG, G.norm_map]
    _ = _ := G.measurePreserving.integral_comp G.toHomeomorph.measurableEmbedding _


omit hT in
/-- Coordinate covariance preserves the complete Gaussian ground
multiplicity. The closure is taken in the original Hilbert space. -/
theorem maps_ground (V : Unitary H H) (G : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n)
    (hV : ∀ a x, V (A.W a x) = A.W (G a) (V x)) :
    ∀ x ∈ A.ground, V x ∈ A.ground := by
  intro x hx
  apply closure_minimal (s := (LinearMap.range A.average : Set H.E))
    (t := V ⁻¹' (A.ground : Set H.E)) ?_ (A.ground_closed.preimage V.continuous) hx
  rintro _ ⟨y, rfl⟩
  change V (A.average y) ∈ A.ground
  rw [average_covariant A V G hV]
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)

/-- Commuting orthogonal actions on the plane commute with its normalized
implementer, including on the original multiplicity. -/
theorem implement_commute_covariant (V : Unitary H H)
    (G : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n)
    (hV : ∀ a x, V (A.W a x) = A.W (G a) (V x))
    (hTG : ∀ a, T (G a) = G (T a)) (x : H.E) :
    implement A T hT (V x) = V (implement A T hT x) := by
  let U := implement A T hT
  have he : V.trans U = U.trans V := by
    apply unitaryOnTotal (orbit_total A)
    rintro ⟨a,v⟩
    let v' : A.spectator.E := ⟨V (A.includeGround v), maps_ground A V G hV _ v.property⟩
    change U (V (A.W a (A.includeGround v))) = V (U (A.W a (A.includeGround v)))
    dsimp only [U]
    rw [hV, show V (A.includeGround v) = A.includeGround v' from rfl,
      implement_orbit, implement_orbit, hV, hTG]
    rfl
  exact DFunLike.congr_fun he x

/-- The negative coordinate action is the axial parity on an odd plane. -/
theorem implement_commute_parity (V : Unitary H H)
    (hV : ∀ a x, V (A.W a x) = A.W (-a) (V x)) (x : H.E) :
    implement A T hT (V x) = V (implement A T hT x) :=
  implement_commute_covariant A T hT V (LinearIsometryEquiv.neg ℝ)
    hV (fun a => T.map_neg a) x

end QG.Scalar.Binding.AxialPlaneAction

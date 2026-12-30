import QG.Scalar.Measurements.Stations.Writing.StationGrazingMotion
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLadder
import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! The ordinary unitary evolution of the installed two-window grazing command. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Approximation
open QG.Canonical.Stations QG.Canonical.StationSources QG.Canonical.StationFlags
open QG.Scalar.Fields
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false

open QG.Scalar.Laboratory.NativePilotAdmission (grazingCompression_eq grazingCompression_selfAdjoint)
open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCap_nonnegative from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
open private pullOp_adjoint from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

def stationGrazingCommand (A : Arm w L) (V : Bool → ℝ → Unitary x.H x.H)
    (u : ℝ → ℝ) (date : Bool → ℝ) (j : Fin A.P) (s : ℝ) : Op x.H :=
  (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) •
    pullOp (V (decide (s ∉ bumpDates u (date false))) s)
      (A.cut s * A.generator s * A.cut s)

theorem stationGrazingSolution (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis) (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hL : 0 < L)
    (T : PilotPlan w P N L C) (β : P.box) (i : Fin 6) (r : Record)
    {y p u date E} (hs : T.sites i r = .grazing y p u date E) (hp : pairedFlight S T i r) :
    let A := T.arms i r
    ∃ V : Bool → ℝ → Unitary x.H x.H,
      (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (V side s v) =
        V side s (x.F.D (t • pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i) j) v)) ∧
      ∀ j : Fin A.P,
        let G := stationGrazingCommand A V u date j
        (∀ s, (G s).adjoint = -G s) ∧ (∀ v, Continuous fun s => G s v) ∧
          (∃ M : ℝ, ∀ s, ‖G s‖ ≤ M) ∧
          ∃ U : ℝ → Unitary x.H x.H, StationSolution G A.start U := by
  intro A
  obtain ⟨V, hV, hMotion⟩ := stationGrazingMotion a F basis hx hΦ hL T β i r hs hp
  refine ⟨V, hV, ?_⟩
  intro j G
  let J₀ (side : Bool) := bumpDates u (date side)
  let K := J₀ false ∪ J₀ true
  let B (s : ℝ) := A.cut s * A.generator s * A.cut s
  let coeff (s : ℝ) := Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)
  have hWindow := grazingWindow_data T i r hs
  have hDisjoint : Disjoint (J₀ false) (J₀ true) := hWindow.2.2.1
  have hClosed (side : Bool) : IsClosed (J₀ side) := isClosed_tsupport _
  have hSupport : tsupport A.h ⊆ K := by
    change tsupport (T.arms i r).h ⊆ K
    rw [hWindow.2.1.2.2.2.2]
    exact tsupport_sub (fun s => u (s - date false)) (fun s => u (s - date true))
  have hZero (s : ℝ) (h : A.h s = 0) : G s = 0 := by
    simp [G, stationGrazingCommand, h]
  have hCommand (side : Bool) (s : ℝ) (ht : s ∈ J₀ side) :
      G s = coeff s • pullOp (V side s) (B s) := by
    have hSelect : decide (s ∉ J₀ false) = side := by
      cases side
      · exact decide_eq_false (fun h => h ht)
      · exact decide_eq_true (fun hf => Set.disjoint_left.mp hDisjoint hf ht)
    change coeff s • pullOp (V (decide (s ∉ J₀ false)) s) (B s) = _
    rw [hSelect]
  have hSkewOn (side : Bool) (s : ℝ) (ht : s ∈ J₀ side) :
      (G s).adjoint = -G s := by
    obtain ⟨hCut, hEndpoint⟩ := grazingEndpoint_laws T i r hs side
    obtain ⟨hCutAt, hLinear⟩ := hEndpoint s ht
    have hAdj : (B s).adjoint = B s := by
      have hComp := grazingCompression_eq _ _ _ _ _ hLinear
      have hSelf := grazingCompression_selfAdjoint _ _ _ (grazingCap_nonnegative hs) hCut
        ((E side).coefficients s)
      dsimp only [B, A]
      rw [hCutAt, hComp]
      exact hSelf.adjoint_eq
    have hConj : conj (coeff s) = -coeff s := by
      simp only [coeff, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hCommand side s ht, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, Complex.star_def, hConj, pullOp_adjoint, hAdj,
      neg_smul]
  have hSkew (s : ℝ) : (G s).adjoint = -G s := by
    by_cases ht : s ∈ K
    · rcases ht with ht | ht
      · exact hSkewOn false s ht
      · exact hSkewOn true s ht
    · rw [hZero s (image_eq_zero_of_notMem_tsupport (fun h => ht (hSupport h)))]
      simp
  have hPulse : Continuous A.h := (A.valid.1 0).continuous
  have hCoeff : Continuous coeff :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hPulse))
  have hCont (v : x.H.E) : Continuous (fun s => G s v) := by
    have hOn (side : Bool) : ContinuousOn (fun s => G s v) (J₀ side) := by
      apply (hCoeff.continuousOn.smul (hMotion side v)).congr
      intro s ht
      change G s v = coeff s • pullOp (V side s) (B s) v
      exact DFunLike.congr_fun (hCommand side s ht) v
    have hUnion : ContinuousOn (fun s => G s v) K :=
      (hOn false).union_of_isClosed (hOn true) (hClosed false) (hClosed true)
    have hOff : ContinuousOn (fun s => G s v) (closure Kᶜ) := by
      have hPulseZero : closure Kᶜ ⊆ {s | A.h s = 0} := by
        apply closure_minimal _ (isClosed_eq hPulse continuous_const)
        intro s ht
        exact image_eq_zero_of_notMem_tsupport (fun h => ht (hSupport h))
      apply (continuousOn_const (c := (0 : x.H.E))).congr
      intro s ht
      change G s v = 0
      rw [hZero s (hPulseZero ht), zero_apply]
    apply continuousOn_univ.mp
    apply (hUnion.union_of_isClosed hOff ((hClosed false).union (hClosed true))
      isClosed_closure).mono
    intro s _
    by_cases ht : s ∈ K
    · exact Or.inl ht
    · exact Or.inr (subset_closure (s := Kᶜ) ht)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun s : Icc A.start A.stop => G s.val) fun v => by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := A.start) (b := A.stop)).exists_bound_of_continuousOn
      (hCont v).continuousOn
    exact ⟨R, fun s => hR s.val s.property⟩
  have hM₀ : 0 ≤ max M 0 := le_max_right _ _
  have hBound (s : ℝ) : ‖G s‖ ≤ max M 0 := by
    by_cases ht : s ∈ Icc A.start A.stop
    · exact (hM ⟨s, ht⟩).trans (le_max_left _ _)
    · rw [hZero s (image_eq_zero_of_notMem_tsupport (fun h => ht (A.valid.2.1 h))), norm_zero]
      exact hM₀
  exact ⟨hSkew, hCont, ⟨max M 0, hBound⟩,
    Fields.exists_strongUnitaryEvolution G hSkew hCont
      (fun _ _ => ⟨⟨max M 0, hM₀⟩, fun s _ => hBound s⟩) A.start⟩

end QG.Scalar.Measurements.Stations

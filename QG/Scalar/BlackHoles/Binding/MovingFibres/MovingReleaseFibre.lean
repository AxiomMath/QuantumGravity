import QG.Canonical.BlackHoles.MovingProduct
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBall
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

/-! The release fibre completes the residual pairing on the installed split. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.MovingProduct
open QG.Witness QG.Recognition
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Binding.MovingReleaseFibre

open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

section Extension

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {H U K D L : Hilbert}

private def pairLp (S : Split D H L) (t : H.E) :
    Lp D.E 2 μ →L[ℂ] Lp L.E 2 μ :=
  (pairWith S t).compLpL 2 μ

private theorem pairLp_ae (S : Split D H L) (t : H.E) (d : Lp D.E 2 μ) :
    pairLp S t d =ᵐ[μ] fun e => S.pair (d e) t :=
  (pairWith S t).coeFn_compLpL d

private theorem pairLp_inner (S : Split D H L) (t t' : H.E) (d d' : Lp D.E 2 μ) :
    ⟪pairLp S t d, pairLp S t' d'⟫_ℂ = ⟪d,d'⟫_ℂ * ⟪t,t'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def d d', ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [pairLp_ae S t d, pairLp_ae S t' d'] with e h h'
  rw [h, h', S.inner]

private theorem extension_exists (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) :
    ∃ T : K.E →ₗᵢ[ℂ] Lp L.E 2 μ, ∀ t u, T (J.pair t u) = pairLp S t (read u) := by
  obtain ⟨T, hT⟩ := isometryOfGram_exists
    (fun z : H.E × U.E => pairLp S z.1 (read z.2)) (pairTotal J)
    (Matrix.ext fun z z' => by
      simp only [Matrix.gram_apply, J.inner, pairLp_inner, read.inner_map_map]
      exact mul_comm _ _)
  exact ⟨T, fun t u => hT (t, u)⟩

/-- Complete the residual pairing with its original order of factors. -/
def extension (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) : K.E →ₗᵢ[ℂ] Lp L.E 2 μ :=
  (extension_exists J S read).choose

private theorem extension_pair (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) (t : H.E) (u : U.E) :
    extension J S read (J.pair t u) = pairLp S t (read u) :=
  (extension_exists J S read).choose_spec t u

/-- The release representation agrees almost everywhere with the residual pairing. -/
theorem extension_onPair (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) (t : H.E) (u : U.E) :
    extension J S read (J.pair t u) =ᵐ[μ] fun e => S.pair (read u e) t := by
  rw [extension_pair]
  exact pairLp_ae S t (read u)

private def restrictL (Z : Set Y) : Lp L.E 2 μ →L[ℂ] Lp L.E 2 (μ.restrict Z) :=
  (BindingSourceBall.restrict (S := Z)).mkContinuous 1 fun f => by
    rw [one_mul]
    change ‖BindingSourceBall.restrict (S := Z) f‖ ≤ ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (BindingSourceBall.restrict_ae f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f Measure.restrict_le_self)

private theorem restrictL_eq_zero_iff (Z : Set Y) (f : Lp L.E 2 μ) :
    restrictL Z f = 0 ↔ ∀ᵐ e ∂μ.restrict Z, f e = 0 := by
  have h := BindingSourceBall.restrict_ae (S := Z) f
  constructor
  · intro hz
    change BindingSourceBall.restrict (S := Z) f = 0 at hz
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero L.E 2 (μ.restrict Z))
  · intro hz
    apply Lp.ext
    exact h.trans (EventuallyEq.trans hz (Lp.coeFn_zero L.E 2 (μ.restrict Z)).symm)

/-- Support on a measurable set survives completion from the complementary leg. -/
theorem extension_support (J : Split H U K) (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) {Z : Set Y} (hZ : MeasurableSet Z)
    (support : ∀ u, ∀ᵐ e ∂μ, read u e ≠ 0 → e ∈ Z) (v : K.E) :
    ∀ᵐ e ∂μ, extension J S read v e ≠ 0 → e ∈ Z := by
  have h : (restrictL Zᶜ).comp (extension J S read).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext_on J.full
    rintro _ ⟨t, u, rfl⟩
    change restrictL Zᶜ (extension J S read (J.pair t u)) = 0
    apply (restrictL_eq_zero_iff _ _).mpr
    apply (ae_restrict_iff' hZ.compl).mpr
    filter_upwards [extension_onPair J S read t u, support u] with e hpair hs he
    have hu : read u e = 0 := not_ne_iff.mp fun hn => he (hs hn)
    rw [hpair, hu]
    exact map_zero (pairWith S t)
  have hv : restrictL Zᶜ (extension J S read v) = 0 := DFunLike.congr_fun h v
  have ha := (ae_restrict_iff' hZ.compl).mp ((restrictL_eq_zero_iff _ _).mp hv)
  filter_upwards [ha] with e hz hn
  exact Classical.byContradiction fun he => hn (hz he)

private theorem inner_zero_of_pairs {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (J : Split H U K) (T : K.E →L[ℂ] G)
    (q : G) (h : ∀ t u, ⟪q, T (J.pair t u)⟫_ℂ = 0) (v : K.E) :
    ⟪q, T v⟫_ℂ = 0 := by
  have he : (innerSL ℂ q).comp T = 0 := by
    apply ContinuousLinearMap.ext_on J.full
    rintro _ ⟨t, u, rfl⟩
    exact h t u
  exact DFunLike.congr_fun he v

/-- Orthogonal complementary ranges give orthogonal completed release fibres. -/
theorem extension_orthogonal {U' K' : Hilbert}
    (J : Split H U K) (J' : Split H U' K') (S : Split D H L)
    (read : U.E →ₗᵢ[ℂ] Lp D.E 2 μ) (read' : U'.E →ₗᵢ[ℂ] Lp D.E 2 μ)
    (apart : ∀ u u', ⟪read u,read' u'⟫_ℂ = 0) (v : K.E) (v' : K'.E) :
    ⟪extension J S read v, extension J' S read' v'⟫_ℂ = 0 := by
  let T := extension J S read
  let T' := extension J' S read'
  have h (t : H.E) (u : U.E) : ⟪T (J.pair t u), T' v'⟫_ℂ = 0 := by
    apply inner_zero_of_pairs J' T'.toContinuousLinearMap
    intro t' u'
    change ⟪extension J S read (J.pair t u), extension J' S read' (J'.pair t' u')⟫_ℂ = 0
    rw [extension_pair, extension_pair, pairLp_inner, apart, zero_mul]
  have hz : ⟪T' v', T v⟫_ℂ = 0 := by
    apply inner_zero_of_pairs J T.toContinuousLinearMap
    intro t u
    change ⟪T' v', T (J.pair t u)⟫_ℂ = 0
    rw [← inner_conj_symm, h t u, map_zero]
  change ⟪T v, T' v'⟫_ℂ = 0
  rw [← inner_conj_symm, hz, map_zero]

end Extension

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {J R : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
  {E : ReleasedColumn.Placement B R}

private abbrev Label := Front.Fine × ℝ

private abbrev measure (E : ReleasedColumn.Placement B R) : Measure Label :=
  E.labelMeasure.prod (volume : Measure ℝ)

def eligible (M : Body.Assignment f p) (R : ℝ) (a : Cell) : Prop :=
  active R a.dyad ∧ M.first ≤ a.scaleIndex ∧ a.band.Nonempty

private def cellEvent (a : Cell) : Set Label :=
  {e | e.1.1.1 = a.dyad ∧ e.2 ∈ a.band}

private theorem cellEvent_measurable (a : Cell) : MeasurableSet (cellEvent a) :=
  ((measurable_fst.comp (measurable_fst.comp measurable_fst))
    (measurableSet_singleton a.dyad)).inter (measurable_snd measurableSet_Ico)

/-- The complementary reads on the native release measure, with their physical
dyad, band and parity laws. -/
structure Complement (A : Product M) (E : ReleasedColumn.Placement B R) where
  read : ∀ a, eligible M R a →
    (A.row a).product.complement.E →ₗᵢ[ℂ] Lp x.H.E 2 (measure E)
  support : ∀ a h u, ∀ᵐ e : Label ∂measure E,
    read a h u e ≠ 0 → e.1.1.1 = a.dyad ∧ e.2 ∈ a.band
  parity : ∀ a (h : eligible M R a) (h' : eligible M R {a with parity := !a.parity}) u v,
    ⟪read a h u, read {a with parity := !a.parity} h' v⟫_ℂ = 0

variable {A : Product M} (D : Complement A E)

/-- On each eligible cell the fibre is the isometric extension on the exact
split. Its value on an ineligible cell is zero. -/
def Complement.fibre (a : Cell) :
    (A.row a).product.internal.E →L[ℂ] Lp x.H.E 2 (measure E) :=
  if h : eligible M R a then
    (extension (A.row a).product.split E.residual (D.read a h)).toContinuousLinearMap
  else 0

theorem Complement.onPair (a : Cell) (hR : active R a.dyad)
    (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (t : x.H.E) (u : (A.row a).product.complement.E) :
    ∀ᵐ e : Label ∂measure E, D.fibre a ((A.row a).product.split.pair t u) e =
      E.residual.pair (D.read a ⟨hR, hfirst, hband⟩ u e) t := by
  rw [Complement.fibre, dite_eq_left (show eligible M R a from ⟨hR, hfirst, hband⟩)]
  exact extension_onPair (A.row a).product.split E.residual _ t u

theorem Complement.fibreNorm (a : Cell) (hR : active R a.dyad)
    (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (v : (A.row a).product.internal.E) : ‖D.fibre a v‖ = ‖v‖ := by
  rw [Complement.fibre, dite_eq_left (show eligible M R a from ⟨hR, hfirst, hband⟩)]
  exact (extension (A.row a).product.split E.residual _).norm_map v

theorem Complement.fibreSupport (a : Cell) (v : (A.row a).product.internal.E) :
    ∀ᵐ e : Label ∂measure E, D.fibre a v e ≠ 0 →
      active R a.dyad ∧ M.first ≤ a.scaleIndex ∧ e.1.1.1 = a.dyad ∧ e.2 ∈ a.band := by
  by_cases h : eligible M R a
  · rw [Complement.fibre, dite_eq_left h]
    filter_upwards [extension_support (A.row a).product.split E.residual (D.read a h)
      (cellEvent_measurable a) (D.support a h) v] with e he hn
    exact ⟨h.1, h.2.1, he hn⟩
  · rw [Complement.fibre, dite_eq_right h, zero_apply]
    filter_upwards [Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := measure E)] with e he hn
    exact (hn he).elim

theorem Complement.parityApart (a : Cell) (u : (A.row a).product.internal.E)
    (v : (A.row {a with parity := !a.parity}).product.internal.E) :
    ⟪D.fibre a u, D.fibre {a with parity := !a.parity} v⟫_ℂ = 0 := by
  let a' := {a with parity := !a.parity}
  change ⟪D.fibre a u, D.fibre a' v⟫_ℂ = 0
  by_cases h : eligible M R a
  · have h' : eligible M R a' := h
    simp only [Complement.fibre, dite_eq_left h, dite_eq_left h']
    exact extension_orthogonal (A.row a).product.split (A.row a').product.split
      E.residual (D.read a h) (D.read a' h') (D.parity a h h') u v
  · simp only [Complement.fibre, dite_eq_right h, zero_apply, inner_zero_left]

/-- Install the canonical release coordinates once the physical column
read is identified with the constructed fibre. -/
def Complement.toReleaseCoordinates
    (actual : ∀ (v : x.H.E) (side : Bool), ∀ᵐ z : ℝ × Space3 ∂volume,
      ∀ᵐ e : Label ∂measure E,
        let input := if side then E.output else E.reflected
        let mate := x.θ.boundary.symmetry.mate
        let working := if side then E.working v else mate (E.working (mate v))
        input.read working (e.1, z.1, e.2, z.2) =
          ∑ parity : Bool,
            let a := Cell.fromRead e.1 e.2 side parity
            let u := (A.row a).attach.toContinuousLinearMap.adjoint working
            a.phase b.b z.1 • D.fibre a ((A.row a).product.fibre u z.1 z.2) e)
    (supported : M.moving * E.working = E.working) (radius : E.shear = b.b) :
    ReleaseCoordinates A E where
  fibre := D.fibre
  complement a hR hfirst hband := D.read a ⟨hR, hfirst, hband⟩
  onPair := D.onPair
  fibreNorm := D.fibreNorm
  fibreSupport := D.fibreSupport
  parityApart := D.parityApart
  actual := actual
  supported := supported
  radius := radius

end QG.Scalar.Binding.MovingReleaseFibre

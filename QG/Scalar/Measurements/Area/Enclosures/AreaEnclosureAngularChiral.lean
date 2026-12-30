import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
import QG.Scalar.Measurements.Area.Modular.AreaAngularLogitGraph

/-! Transport of the joined logit graph to the chiral interval test space. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

/-- The original positive radial Lebesgue carrier with an unrestricted
square-summable angular multiplicity. -/
abbrev AreaAngularChiral (ι : Type*) :=
  lp (fun _ : ι => Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) 2

private theorem chiral_two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def chiralCoordinates {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) {ι : Type*}
    (v : AreaAngularLogit ι c) : AreaAngularChiral ι :=
  ⟨fun j => areaEnclosureChiralLogitIsometry B (v j),
    memℓp_gen (by simpa only [LinearIsometry.norm_map] using
      Memℓp.summable chiral_two_pos (lp.memℓp v))⟩

/-- The completed logit weights in all original modes give an isometry
into the positive radial carrier, with no finite-mode restriction. -/
def areaEnclosureAngularChiralIsometry {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) (ι : Type*) :
    AreaAngularLogit ι c →ₗᵢ[ℂ] AreaAngularChiral ι where
  toFun := chiralCoordinates B
  map_add' u v := lp.ext (funext fun j => (areaEnclosureChiralLogitIsometry B).map_add (u j) (v j))
  map_smul' r v := lp.ext (funext fun j => (areaEnclosureChiralLogitIsometry B).map_smul r (v j))
  norm_map' v := by
    change ‖chiralCoordinates B v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h₁ := lp.norm_rpow_eq_tsum chiral_two_pos (chiralCoordinates B v)
    have h₂ := lp.norm_rpow_eq_tsum chiral_two_pos v
    simp only [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two] at h₁ h₂
    rw [h₁, h₂]
    exact tsum_congr fun j => congrArg (fun x : ℝ => x^2)
      ((areaEnclosureChiralLogitIsometry B).norm_map (v j))

theorem areaEnclosureAngularChiralIsometry_apply {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {ι : Type*} (v : AreaAngularLogit ι c) (j : ι) :
    areaEnclosureAngularChiralIsometry B ι v j = areaEnclosureChiralLogitIsometry B (v j) := rfl

/-- The transported graph is evaluated in the full chiral norm and
uses the original Hilbert sum of maximal scalar graphs. -/
def areaEnclosureChiralTomitaGraph {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (ι : Type*) : Set (AreaAngularChiral ι × AreaAngularChiral ι) :=
  let A := areaEnclosureAngularChiralIsometry B ι
  Prod.map A A '' areaAngularLogitTomitaGraph ι c

theorem areaEnclosureChiralTomitaGraph_closed {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (ι : Type*) : IsClosed (areaEnclosureChiralTomitaGraph B ι) := by
  let A := areaEnclosureAngularChiralIsometry B ι
  have hi : Isometry (Prod.map A A) := Isometry.of_dist_eq fun u v => by
    rw [Prod.dist_eq, Prod.dist_eq]
    change max (dist (A u.1) (A v.1)) (dist (A u.2) (A v.2)) = _
    rw [A.isometry.dist_eq, A.isometry.dist_eq]
  exact hi.isClosedEmbedding.isClosedMap _ (areaAngularLogitTomita_closed ι c)

/-- In the physical interval coordinates, the transported graph is
the usual conjugate graph of the two real test components. -/
theorem areaEnclosureChiralTomitaGraph_real {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (ι : Type*) :
    let A := areaEnclosureAngularChiralIsometry B ι
    areaEnclosureChiralTomitaGraph B ι =
      {uv | ∃ f ∈ areaAngularLogitReal ι c, ∃ g ∈ areaAngularLogitReal ι c,
        uv = (A f + Complex.I • A g, A f - Complex.I • A g)} := by
  dsimp only
  rw [areaEnclosureChiralTomitaGraph, areaAngularLogitTomita_coordinates]
  ext uv
  constructor
  · rintro ⟨_, ⟨⟨f,g⟩, ⟨hf,hg⟩, rfl⟩, rfl⟩
    exact ⟨f,hf,g,hg,by simp [areaMonopoleTomitaCoordinates, map_sub]⟩
  · rintro ⟨f,hf,g,hg,rfl⟩
    refine ⟨_,⟨(f,g),⟨hf,hg⟩,rfl⟩,?_⟩
    simp [areaMonopoleTomitaCoordinates, map_sub]

/-- The modular form on the completed angular chiral space is exactly
the transported signed-frequency multiplier by `exp(-2π p)`. The
graph form tests all angular chiral columns in the Tomita domain. -/
theorem areaEnclosureChiralDelta_iff_tomita_form {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {ι : Type*} [DecidableEq ι] (u z : AreaAngularLogit ι c) :
    let A := areaEnclosureAngularChiralIsometry B ι
    (u,z) ∈ areaAngularLogitMulGraph ι c areaMonopoleLogitDelta ↔
      ∃ a, (A u,a) ∈ areaEnclosureChiralTomitaGraph B ι ∧
        ∀ y b : AreaAngularChiral ι, (y,b) ∈ areaEnclosureChiralTomitaGraph B ι →
          ⟪a,b⟫_ℂ = ⟪y,A z⟫_ℂ := by
  dsimp only
  let A := areaEnclosureAngularChiralIsometry B ι
  have hImage : ∀ {u v : AreaAngularLogit ι c}, (u,v) ∈ areaAngularLogitTomitaGraph ι c →
      (A u,A v) ∈ areaEnclosureChiralTomitaGraph B ι :=
    fun h => ⟨_, h, rfl⟩
  rw [areaAngularLogitDelta_graph_iff_tomita_form]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨A a,hImage ha,?_⟩
    rintro _ _ ⟨⟨y,b⟩,hy,hp⟩
    cases hp
    change ⟪A a, A b⟫_ℂ = ⟪A y, A z⟫_ℂ
    simpa only [A.inner_map_map] using h y b hy
  · rintro ⟨w,⟨⟨u',a⟩,ha,hp⟩,h⟩
    have hu : u' = u := A.injective (congrArg Prod.fst hp)
    subst u'
    refine ⟨a,ha,fun y b hy => ?_⟩
    have h' := h (A y) (A b) (hImage hy)
    have hw : A a = w := congrArg Prod.snd hp
    change ⟪w, A b⟫_ℂ = ⟪A y, A z⟫_ℂ at h'
    rw [← hw] at h'
    simpa only [A.inner_map_map] using h'

end QG.Scalar.Laboratory

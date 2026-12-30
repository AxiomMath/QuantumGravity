import QG.Scalar.BlackHoles.Binding.Occupation.NativePreplacement
import QG.Scalar.BlackHoles.Binding.Occupation.NativeRows

/-! Extend the native spatial read on eligible rows to every source parameter. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel hiding Index
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.NativeSelected

open NativeAmbient (Eligible Row encode exists_eligible_on_dyad)
open NativeRows (Index multiplier)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} (B : QG.Canonical.BH.System w f J F)

/-- Keep an eligible key and otherwise use the chosen zero-delay key on its dyad. -/
def select (j : ℕ) (b z : ℝ) : {p : ℝ × ℝ // Eligible B j p.1 p.2} :=
  if h : Eligible B j b z then ⟨(b, z), h⟩
  else ⟨((exists_eligible_on_dyad B j).choose, 0), (exists_eligible_on_dyad B j).choose_spec.2⟩

theorem select_of_eligible {j : ℕ} {b z : ℝ} (h : Eligible B j b z) :
    (select B j b z).val = (b, z) := by
  simp [select, h]

theorem select_of_ineligible {j : ℕ} {b z : ℝ} (h : ¬ Eligible B j b z) :
    (select B j b z).val = ((exists_eligible_on_dyad B j).choose, 0) := by
  simp [select, h]

/-- The original row law recorded on fine labels. -/
def law (σ : ℕ → ℝ → ℝ → Measure Row) (j : ℕ) (b z : ℝ) : Measure Front.Fine :=
  (σ j b z).map (encode j b z)

private def selectedLaws (σ : ℕ → ℝ → ℝ → Measure Row) : NativeRows.RowLaws :=
  fun j b z => law σ j (select B j b z).val.1 (select B j b z).val.2

private def selectedSpatial (S : SpatialInput.Residual x) : SpatialInput.Residual x where
  split := S.split
  read j b z := S.read j (select B j b z).val.1 (select B j b z).val.2
  full j b z := S.full j (select B j b z).val.1 (select B j b z).val.2

abbrev Source (x : Realized c) (ν : Measure Front.Fine) :=
  ReleasedColumn.Coefficients (x := x) x.H Index (ν.prod (volume : Measure Space3))

variable {B} {e : ℝ} {ρread : Measure Mat3} {C : Front.Centre}
    (read : QG.Canonical.BH.Front.Read B e ρread C)
    (σ : ℕ → ℝ → ℝ → Measure Row) (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))

local notation "μ" => NativePreplacement.measure read σ hσ

private theorem selected_dominated (j : ℕ) (b z : ℝ) : selectedLaws B σ j b z ≪ μ :=
  NativePreplacement.row_dominated read σ hσ (select B j b z).property

/-- The extended spatial read and full column on the common native measure. -/
def spatial (S : SpatialInput.Residual x) : SpatialInput.Residual x :=
  NativeRows.residual (selectedSpatial B S) (selectedLaws B σ) μ

theorem spatial_split (S : SpatialInput.Residual x) : (spatial read σ hσ S).split = S.split := rfl

theorem read_of_eligible (S : SpatialInput.Residual x) {j : ℕ} {b z : ℝ}
    (hk : Eligible B j b z) (v : x.H.E) (p : Index) :
    (spatial read σ hσ S).read j b z v p = (multiplier (law σ j b z) μ p.1 : ℂ) • S.read j b z v p := by
  simp only [spatial, NativeRows.residual_read, selectedLaws, selectedSpatial, select_of_eligible B hk]

theorem full_of_eligible (S : SpatialInput.Residual x) {j : ℕ} {b z : ℝ}
    (hk : Eligible B j b z) (v : x.H.E) (p : Index) :
    (spatial read σ hσ S).full j b z v p = (multiplier (law σ j b z) μ p.1 : ℂ) • S.full j b z v p := by
  simp only [spatial, NativeRows.residual_full, selectedLaws, selectedSpatial, select_of_eligible B hk]

variable (hfinite : ∀ j b z, Eligible B j b z → SigmaFinite (law σ j b z))

/-- Each original source is transported from its selected row law to the common measure. -/
def sources (D : ∀ j b z, Eligible B j b z → Source x (law σ j b z))
    (j : ℕ) (b z : ℝ) : Source x μ := by
  let k := select B j b z
  letI : SigmaFinite ((σ j k.val.1 k.val.2).map (encode j k.val.1 k.val.2)) :=
    hfinite j k.val.1 k.val.2 k.property
  exact NativeRows.coefficients (NativePreplacement.row_dominated read σ hσ k.property)
    (D j k.val.1 k.val.2 k.property)

theorem sourceCoordinates (S : SpatialInput.Residual x)
    (D : ∀ j b z, Eligible B j b z → Source x (law σ j b z))
    (hD : ∀ j b z (hk : Eligible B j b z) v, (D j b z hk).read v = S.read j b z v)
    (j : ℕ) (b z : ℝ) (v : x.H.E) :
    (sources read σ hσ hfinite D j b z).read v = (spatial read σ hσ S).read j b z v := by
  funext p
  let k := select B j b z
  change (multiplier (law σ j k.val.1 k.val.2) μ p.1 : ℂ) • (D j k.val.1 k.val.2 k.property).read v p =
    (multiplier (law σ j k.val.1 k.val.2) μ p.1 : ℂ) • S.read j k.val.1 k.val.2 v p
  rw [hD _ _ _ k.property v]

include hfinite in
theorem sourceTranslation (S : SpatialInput.Residual x)
    (ht : ∀ j b z, Eligible B j b z → ∀ v Y, ⟪x.o, v⟫_ℂ = 0 →
      S.read j b z (SpatialInput.translate x Y v) =ᵐ[(law σ j b z).prod volume]
        fun p : Index => S.read j b z v (p.1, p.2 - Y))
    (j : ℕ) (b z : ℝ) (v : x.H.E) (Y : Space3) (hv : ⟪x.o, v⟫_ℂ = 0) :
    (spatial read σ hσ S).read j b z (SpatialInput.translate x Y v) =ᵐ[(μ).prod volume]
      fun p : Index => (spatial read σ hσ S).read j b z v (p.1, p.2 - Y) := by
  let k := select B j b z
  let _ : SigmaFinite (selectedLaws B σ j b z) := hfinite j k.val.1 k.val.2 k.property
  exact NativeRows.sourceTranslation (selectedSpatial B S) (selectedLaws B σ)
    (selected_dominated read σ hσ j b z) v Y (ht j k.val.1 k.val.2 k.property v Y hv)

include hfinite in
theorem fullTranslation (S : SpatialInput.Residual x)
    (ht : ∀ j b z, Eligible B j b z → ∀ v Y, ⟪x.o, v⟫_ℂ = 0 →
      S.full j b z (SpatialInput.translate x Y v) =ᵐ[(law σ j b z).prod volume]
        fun p : Index => S.full j b z v (p.1, p.2 - Y))
    (j : ℕ) (b z : ℝ) (v : x.H.E) (Y : Space3) (hv : ⟪x.o, v⟫_ℂ = 0) :
    (spatial read σ hσ S).full j b z (SpatialInput.translate x Y v) =ᵐ[(μ).prod volume]
      fun p : Index => (spatial read σ hσ S).full j b z v (p.1, p.2 - Y) := by
  let k := select B j b z
  let _ : SigmaFinite (selectedLaws B σ j b z) := hfinite j k.val.1 k.val.2 k.property
  exact NativeRows.fullTranslation (selectedSpatial B S) (selectedLaws B σ)
    (selected_dominated read σ hσ j b z) v Y (ht j k.val.1 k.val.2 k.property v Y hv)

include hfinite in
theorem vacuumCorner (S : SpatialInput.Residual x) (vac : Op x.H)
    (ht : ∀ j b z, Eligible B j b z → ∀ v, ∀ᵐ p : Index ∂(law σ j b z).prod volume,
      p.1.1.2.2.2.2.2.1 = true →
      S.split.right.pull (QG.ScalarModel.outer x.o x.o) (S.full j b z v p) =
        S.split.pair (S.read j b z (vac v) p) x.o)
    (j : ℕ) (b z : ℝ) (v : x.H.E) :
    ∀ᵐ p : Index ∂(μ).prod volume, p.1.1.2.2.2.2.2.1 = true →
      (spatial read σ hσ S).split.right.pull (QG.ScalarModel.outer x.o x.o) ((spatial read σ hσ S).full j b z v p) =
        (spatial read σ hσ S).split.pair ((spatial read σ hσ S).read j b z (vac v) p) x.o := by
  let k := select B j b z
  let _ : SigmaFinite (selectedLaws B σ j b z) := hfinite j k.val.1 k.val.2 k.property
  exact NativeRows.vacuumCorner (selectedSpatial B S) (selectedLaws B σ)
    (selected_dominated read σ hσ j b z) vac v (ht j k.val.1 k.val.2 k.property v)

include hfinite in
theorem incidentWeyl {input : ∀ X, FourCurrents x e X} (S : SpatialInput.Residual x)
    (incident : SpatialInput.Incident input)
    (ht : ∀ j b z, Eligible B j b z → ∀ g, Amplitude g →
      (∀ᵐ k ∂volume, frequency c k ∉ Set.Ioo e (2 * e) → g k = 0) → ∀ v,
      ∀ᵐ p : Index ∂(law σ j b z).prod volume, p.1.1.2.2.2.2.2.1 = true →
        S.full j b z (x.F.D g v) p = S.split.right.pull (incident.weyl p.2 g) (S.full j b z v p))
    (j : ℕ) (b z : ℝ) (g : Amp) (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, frequency c k ∉ Set.Ioo e (2 * e) → g k = 0) (v : x.H.E) :
    ∀ᵐ p : Index ∂(μ).prod volume, p.1.1.2.2.2.2.2.1 = true →
      (spatial read σ hσ S).full j b z (x.F.D g v) p =
        (spatial read σ hσ S).split.right.pull (incident.weyl p.2 g) ((spatial read σ hσ S).full j b z v p) := by
  let k := select B j b z
  let _ : SigmaFinite (selectedLaws B σ j b z) := hfinite j k.val.1 k.val.2 k.property
  exact NativeRows.incidentWeyl (selectedSpatial B S) (selectedLaws B σ)
    (selected_dominated read σ hσ j b z) incident g v (ht j k.val.1 k.val.2 k.property g hg hs v)

end QG.Scalar.Binding.NativeSelected

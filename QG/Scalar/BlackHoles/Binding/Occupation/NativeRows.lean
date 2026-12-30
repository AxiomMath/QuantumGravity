import QG.Scalar.BlackHoles.Binding.Occupation.NativeDensity
import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Witness.Apparatus

/-! Transport the spatial residual rows and their canonical source coefficients to one measure. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness
open QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Binding.NativeRows

abbrev Index := Front.Fine × Space3
abbrev RowLaws := ℕ → ℝ → ℝ → Measure Front.Fine

private abbrev spatial (ν : Measure Front.Fine) : Measure Index := ν.prod (volume : Measure Space3)

/-- The physical half-density depends on the fine label alone. -/
def multiplier (ρ μ : Measure Front.Fine) (q : Front.Fine) : ℝ :=
  Real.sqrt ((ρ.rnDeriv μ q).toReal)

private theorem mul_congr {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {ρ μ : Measure Front.Fine} {q : Front.Fine} {u v : V}
    (he : (ρ.rnDeriv μ q).toReal ≠ 0 → u = v) :
    (multiplier ρ μ q : ℂ) • u = (multiplier ρ μ q : ℂ) • v := by
  by_cases hz : (ρ.rnDeriv μ q).toReal = 0
  · simp [multiplier, hz]
  · rw [he hz]

variable {c : Constants} {x : Realized c}

private def scaleLinear (ρ μ : Measure Front.Fine) :
    (Index → x.H.E) →ₗ[ℂ] (Index → x.H.E) where
  toFun v p := (multiplier ρ μ p.1 : ℂ) • v p
  map_add' v w := funext fun p => smul_add (multiplier ρ μ p.1 : ℂ) (v p) (w p)
  map_smul' a v := funext fun p => smul_comm (multiplier ρ μ p.1 : ℂ) a (v p)

/-- Change the read and full spatial columns by the same half-density, keeping the physical split. -/
def residual (S : SpatialInput.Residual x) (ρ : RowLaws) (μ : Measure Front.Fine) :
    SpatialInput.Residual x where
  split := S.split
  read j d z := (scaleLinear (ρ j d z) μ).comp (S.read j d z)
  full j d z := (scaleLinear (ρ j d z) μ).comp (S.full j d z)

@[simp] theorem residual_split (S : SpatialInput.Residual x) (ρ : RowLaws) (μ : Measure Front.Fine) :
    (residual S ρ μ).split = S.split := rfl

theorem residual_read (S : SpatialInput.Residual x) (ρ : RowLaws) (μ : Measure Front.Fine)
    (j : ℕ) (d z : ℝ) (v : x.H.E) (p : Index) :
    (residual S ρ μ).read j d z v p = (multiplier (ρ j d z) μ p.1 : ℂ) • S.read j d z v p := rfl

theorem residual_full (S : SpatialInput.Residual x) (ρ : RowLaws) (μ : Measure Front.Fine)
    (j : ℕ) (d z : ℝ) (v : x.H.E) (p : Index) :
    (residual S ρ μ).full j d z v p = (multiplier (ρ j d z) μ p.1 : ℂ) • S.full j d z v p := rfl

variable {ρ₀ μ : Measure Front.Fine} [SigmaFinite ρ₀] [IsFiniteMeasure μ]

/-- A raw original spatial column represents the same transported vector as its L² class. -/
theorem J_toLp_ae (H : Hilbert) (h : ρ₀ ≪ μ) {u : Index → H.E}
    (hu : MemLp u 2 (spatial ρ₀)) :
    ∀ᵐ p ∂spatial μ, NativeDensity.J H h (hu.toLp u) p = (multiplier ρ₀ μ p.1 : ℂ) • u p := by
  filter_upwards [NativeDensity.J_ae H h (hu.toLp u),
    NativeDensity.ae_of_density_ne_zero h hu.coeFn_toLp] with p hJ hp
  rw [hJ, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact mul_congr hp

theorem scaled_memLp (H : Hilbert) (h : ρ₀ ≪ μ) {u : Index → H.E} (hu : MemLp u 2 (spatial ρ₀)) :
    MemLp (fun p => (multiplier ρ₀ μ p.1 : ℂ) • u p) 2 (spatial μ) :=
  (memLp_congr_ae (J_toLp_ae H h hu)).mp (Lp.memLp (NativeDensity.J H h (hu.toLp u)))

/-- Change a canonical coefficient representation while keeping its actual pointwise read. -/
def coefficients {H : Hilbert} (h : ρ₀ ≪ μ)
    (D : ReleasedColumn.Coefficients (x := x) H Index (spatial ρ₀)) :
    ReleasedColumn.Coefficients (x := x) H Index (spatial μ) where
  read v p := (multiplier ρ₀ μ p.1 : ℂ) • D.read v p
  square v := scaled_memLp x.H h (D.square v)
  inner v w := by
    let u := (D.square v).toLp (D.read v)
    let t := (D.square w).toLp (D.read w)
    let U := NativeDensity.J x.H h
    calc
      _ = ⟪U u, U t⟫_ℂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [J_toLp_ae x.H h (D.square v), J_toLp_ae x.H h (D.square w)] with p hp hq
        change (U u) p = _ at hp
        change (U t) p = _ at hq
        rw [hp, hq]
      _ = ⟪u, t⟫_ℂ := U.inner_map_map u t
      _ = ∫ p, ⟪D.read v p, D.read w p⟫_ℂ ∂spatial ρ₀ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(D.square v).coeFn_toLp, (D.square w).coeFn_toLp] with p hp hq
        change u p = _ at hp
        change t p = _ at hq
        rw [hp, hq]
      _ = _ := D.inner v w

section Family

variable (ρ : RowLaws) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    [∀ j d z, SigmaFinite (ρ j d z)] (h : ∀ j d z, ρ j d z ≪ μ)

/-- The family of transported sources, all on the same common product measure. -/
def sources (D : ∀ j d z, ReleasedColumn.Coefficients (x := x) x.H Index (spatial (ρ j d z)))
    (j : ℕ) (d z : ℝ) : ReleasedColumn.Coefficients (x := x) x.H Index (spatial μ) :=
  coefficients (h j d z) (D j d z)

theorem sourceCoordinates (S : SpatialInput.Residual x)
    (D : ∀ j d z, ReleasedColumn.Coefficients (x := x) x.H Index (spatial (ρ j d z)))
    (hD : ∀ j d z v, (D j d z).read v = S.read j d z v)
    (j : ℕ) (d z : ℝ) (v : x.H.E) :
    (sources ρ μ h D j d z).read v = (residual S ρ μ).read j d z v := by
  funext p
  change (multiplier (ρ j d z) μ p.1 : ℂ) • (D j d z).read v p =
    (multiplier (ρ j d z) μ p.1 : ℂ) • S.read j d z v p
  rw [hD j d z v]

end Family

section Laws

variable (S : SpatialInput.Residual x) (ρ : RowLaws) {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {j : ℕ} {d z : ℝ} [SigmaFinite (ρ j d z)]

theorem sourceTranslation (h : ρ j d z ≪ μ) (v : x.H.E) (Y : Space3)
    (he : S.read j d z (SpatialInput.translate x Y v) =ᵐ[spatial (ρ j d z)]
      fun p : Index => S.read j d z v (p.1, p.2 - Y)) :
    (residual S ρ μ).read j d z (SpatialInput.translate x Y v) =ᵐ[spatial μ]
      fun p : Index => (residual S ρ μ).read j d z v (p.1, p.2 - Y) := by
  filter_upwards [NativeDensity.ae_of_density_ne_zero h he] with p hp
  exact mul_congr hp

theorem fullTranslation (h : ρ j d z ≪ μ) (v : x.H.E) (Y : Space3)
    (he : S.full j d z (SpatialInput.translate x Y v) =ᵐ[spatial (ρ j d z)]
      fun p : Index => S.full j d z v (p.1, p.2 - Y)) :
    (residual S ρ μ).full j d z (SpatialInput.translate x Y v) =ᵐ[spatial μ]
      fun p : Index => (residual S ρ μ).full j d z v (p.1, p.2 - Y) := by
  filter_upwards [NativeDensity.ae_of_density_ne_zero h he] with p hp
  exact mul_congr hp

theorem vacuumCorner (h : ρ j d z ≪ μ) (vac : Op x.H) (v : x.H.E)
    (he : ∀ᵐ p : Index ∂spatial (ρ j d z), p.1.1.2.2.2.2.2.1 = true →
      S.split.right.pull (QG.ScalarModel.outer x.o x.o) (S.full j d z v p) =
        S.split.pair (S.read j d z (vac v) p) x.o) :
    ∀ᵐ p : Index ∂spatial μ, p.1.1.2.2.2.2.2.1 = true →
      (residual S ρ μ).split.right.pull (QG.ScalarModel.outer x.o x.o) ((residual S ρ μ).full j d z v p) =
        (residual S ρ μ).split.pair ((residual S ρ μ).read j d z (vac v) p) x.o := by
  filter_upwards [NativeDensity.ae_of_density_ne_zero h he] with p hp hflag
  let a : ℂ := multiplier (ρ j d z) μ p.1
  change S.split.right.pull (QG.ScalarModel.outer x.o x.o) (a • S.full j d z v p) =
    pairWith S.split x.o (a • S.read j d z (vac v) p)
  rw [map_smul, map_smul]
  exact mul_congr fun hn => hp hn hflag

theorem incidentWeyl {e : ℝ} {input : ∀ X, FourCurrents x e X}
    (h : ρ j d z ≪ μ) (incident : SpatialInput.Incident input) (g : Amp) (v : x.H.E)
    (he : ∀ᵐ p : Index ∂spatial (ρ j d z), p.1.1.2.2.2.2.2.1 = true →
      S.full j d z (x.F.D g v) p = S.split.right.pull (incident.weyl p.2 g) (S.full j d z v p)) :
    ∀ᵐ p : Index ∂spatial μ, p.1.1.2.2.2.2.2.1 = true →
      (residual S ρ μ).full j d z (x.F.D g v) p =
        (residual S ρ μ).split.right.pull (incident.weyl p.2 g) ((residual S ρ μ).full j d z v p) := by
  filter_upwards [NativeDensity.ae_of_density_ne_zero h he] with p hp hflag
  let a : ℂ := multiplier (ρ j d z) μ p.1
  change a • S.full j d z (x.F.D g v) p = S.split.right.pull (incident.weyl p.2 g) (a • S.full j d z v p)
  rw [map_smul]
  exact mul_congr fun hn => hp hn hflag

end Laws

end QG.Scalar.Binding.NativeRows

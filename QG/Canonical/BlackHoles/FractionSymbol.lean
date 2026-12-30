import QG.Canonical.BlackHoles.ClockFit
import QG.Canonical.CommonDevelopment
import QG.Canonical.FirstOrder
import QG.Cosmology.Model.Windows

/-! Volume IV (5.14), `sp:IV:eq:raw-area-fraction`. Before rounding and the reversed wait,
the raw fraction is the regular scalar constraint reading at six times its own mass. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.BH.FractionSymbol
open ScalarModel ScalarModel.BH

def scalar (z : Amp) : Amp := fun k => Sum.elim (fun _ => 0) (fun _ => z k sc)

/-- Averaging the scalar amplitude over the sphere averages both real
Cauchy slots. The TT slot of the projected datum is zero. -/
def spherical (z : Amp) : Amp := fun k => Sum.elim (fun _ => 0) (fun _ =>
  (∫ n : Angle, z (‖k‖ • (n : Space3)) sc ∂solid) / (4*Real.pi : ℝ))

def probePower {m : ℕ} (probe : Fin m → Amp) (z : Amp) : ℝ :=
  ∑ i, ‖pairAmp (probe i) (scalar z)‖^2

def weight {m : ℕ} (probe : Fin m → Amp) (cut : ℝ → ℝ) (z : Amp) (y : Space3) : ℝ :=
  cut (probePower probe (DS.translate y z))

def normalization {m : ℕ} (probe : Fin m → Amp) (cut : ℝ → ℝ) (z : Amp) : ℝ :=
  ∫ y, weight probe cut z y

def centre {m : ℕ} (probe : Fin m → Amp) (cut : ℝ → ℝ) (z : Amp) : Space3 :=
  -(normalization probe cut z)⁻¹ • ∫ y, weight probe cut z y • y

def areaRadius (ψ : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * ψ ρ ^ 2

def mass (ψ : ℝ → ℝ) : ℝ := -(∫ x : Space3, grad2 (fun y => ψ ‖y‖) x)/(2*Real.pi)

def radialPoint (ρ : ℝ) : Space3 := ρ • axis (0 : Axis)

def angularCurvature (q : Amp) (a : Aux) (ρ : ℝ) : ℝ :=
  (CommonDevelopment.cauchyData units a (toEnergy units q)).curvature (radialPoint ρ) 1 1

def areaMass (q : Amp) (a : Aux) (ψ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  let r := areaRadius ψ ρ
  let e := deriv (areaRadius ψ) ρ / ψ ρ ^ 2
  let n := r * angularCurvature q a ρ / ψ ρ ^ 4
  r/2 * (1-e^2+n^2)

def sixSphere (ψ : ℝ → ℝ) : Set ℝ := {ρ | 0 < ρ ∧ areaRadius ψ ρ = 6*mass ψ}

/-- The radial constraint with general ADM mass, in the isotropic unit
end coordinates. `A` is the conformally rescaled momentum. -/
def regularSolve (q : Amp) (a : Aux) (ψ : ℝ → ℝ) : Prop :=
  let y := toEnergy units q
  let u := fun p : Space3 => ψ ‖p‖
  let A := fun p => u p ^ 4 • spatialMomentum units y a p
  let φ := position y sc
  let π := velocity y sc
  SmoothEnergy y ∧ Energy.Stationary units y 0 a ∧
  (∀ p : Space3, 0 < u p ∧ a.1.1 p = u p ^ 4 - 1 ∧ (A p).trace = 0 ∧
    (∀ i, (∑ j, partialD (fun z => A z i j) j p) = π p * partialD φ i p / 2) ∧
    -grad2 u p = Real.pi * (∑ i, partialD φ i p ^ 2) * u p +
      (Real.pi*π p^2 + 32*Real.pi^2*dot3 (A p) (A p))*u p^(-7:ℤ)) ∧
  (∀ k : ℕ, ContDiff ℝ k u) ∧ Integrable (grad2 u) ∧
  Tendsto u (Bornology.cobounded Space3) (𝓝 1) ∧ Tendsto A (Bornology.cobounded Space3) (𝓝 0) ∧
  ∀ ρ > (0:ℝ), ∀ p v : Space3, ‖p‖ = ρ → ‖v‖ = 1 → ⟪p,v⟫_ℝ = 0 →
    CommonDevelopment.tensorPair ((CommonDevelopment.cauchyData units a y).curvature p) v v =
      angularCurvature q a ρ

def meshProject (E : DS.Modes) (P : Matrix (Fin E.d) (Fin E.d) ℂ) (z : Amp) : Amp :=
  ∑ i, (P.mulVec (fun k => pairAmp (E.b k) z) i) • E.b i

def radialScalar (z : Amp) : Prop :=
  ∀ k k' : Space3, ‖k‖ = ‖k'‖ → z k sc = z k' sc

def pullScalar (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) : Amp := fun k => scalar z (U k)

structure Stage (s : Schedule) (j : ℕ) where
  count : ℕ
  probe : Fin count → Amp
  probes : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i
  radial : ∀ i, radialScalar (probe i)
  centredPower : ∀ z, radialScalar z → ∀ y,
    probePower probe (DS.translate (-y) z) = probePower probe (DS.translate y z)
  edge : ℝ
  edgePositive : 0 < edge
  cutoff : ℝ → ℝ
  cutoffStep : step cutoff edge (2*edge)
  taper : ℝ → ℝ
  taperStep : step (fun h => 1-taper h) (s.band j/2) (s.band j)
  modes : DS.Modes
  mesh : Matrix (Fin modes.d) (Fin modes.d) ℂ
  symmetric : mesh.IsHermitian
  modesBand : ∀ i, tsupport (modes.b i) ⊆ {k : Space3 | ‖k‖ ≤ 2*s.band j}
  normControl : ∀ z, Amplitude z → normAmp (meshProject modes mesh z) ≤ normAmp z
  projectScalar : ∀ z, scalar (meshProject modes mesh z) = scalar (meshProject modes mesh (scalar z))
  reality : ∀ z, Amplitude z →
    scalar (meshProject modes mesh (realMate z)) =ᵐ[volume] realMate (scalar (meshProject modes mesh z))
  rotations : ∀ U z, Amplitude z →
    scalar (meshProject modes mesh (pullScalar U z)) =ᵐ[volume] pullScalar U (meshProject modes mesh z)
  tube : Set Amp
  solve : Amp → Aux
  conformal : Amp → ℝ → ℝ
  localSymbol : Amp → ℝ

variable {s : Schedule} {j : ℕ}

def Stage.project (S : Stage s j) := meshProject S.modes S.mesh

/-- On the radial orbit the first moment changes sign under y ↦ -y. -/
theorem Stage.centre_zero (S : Stage s j) {z : Amp} (hz : radialScalar z) :
    centre S.probe S.cutoff z = 0 := by
  let g := fun y => weight S.probe S.cutoff z y • y
  have odd : (fun y => g (-y)) = fun y => -g y := by
    funext y
    simp only [g, weight, S.centredPower z hz y, smul_neg]
  have flip := integral_neg_eq_self g volume
  rw [odd, integral_neg] at flip
  have h : (∫ y, g y) = 0 := by
    have both : (2:ℝ) • (∫ y, g y) = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact flip
    exact (smul_eq_zero.mp both).resolve_left (by norm_num)
  unfold centre
  rw [h, smul_zero]

def Stage.radialData (S : Stage s j) (z : Amp) : Amp :=
  spherical (weightedAmp (DS.translate (-centre S.probe S.cutoff z) z) fun k => S.taper ‖k‖)

def Stage.six (S : Stage s j) (z : Amp) : ℝ :=
  let q := S.radialData z
  let ψ := S.conformal q
  1-areaMass q (S.solve q) ψ (sSup (sixSphere ψ))/mass ψ

def Stage.fitted (S : Stage s j) (z : Amp) : ℝ :=
  ∫ y, probePower S.probe (DS.translate y z) ^ 2 * S.localSymbol (S.project (DS.translate y z))

/-- The local symbol is extended through the annular cutoff. A single
positive margin controls the ADM denominator and the outer root in the
used tube, including the projected inputs of the translated integral. -/
def Stage.valid (S : Stage s j) : Prop :=
  (∀ z, probePower S.probe z ≤ S.edge → S.localSymbol z = 0) ∧
  ∃ lower > (0:ℝ), ∃ H > (0:ℝ), ∀ z ∈ S.tube,
    let q := S.radialData z
    let ψ := S.conformal q
    let A := probePower S.probe z
    (Function.support (weight S.probe S.cutoff z) ⊆ Metric.closedBall (0 : Space3) H) ∧
    Integrable (weight S.probe S.cutoff z) ∧
    Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
    lower ≤ normalization S.probe S.cutoff z ∧ regularSolve q (S.solve q) ψ ∧
    lower ≤ mass ψ ∧ IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
    lower ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)) ∧
    S.localSymbol z = S.cutoff A / A^2 * (S.six z / normalization S.probe S.cutoff z)

def Stage.onTube (S : Stage s j) (z : Amp) : Prop :=
  z ∈ S.tube ∧
  (∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
    S.project (DS.translate y z) ∈ S.tube) ∧
  Integrable (fun y => probePower S.probe (DS.translate y z)^2 *
    S.localSymbol (S.project (DS.translate y z)))

theorem scalar_translate (z : Amp) (y : Space3) :
    scalar (DS.translate y z) = DS.translate y (scalar z) := by
  funext k a
  cases a <;> simp [scalar, DS.translate, sc]

theorem translate_add (z : Amp) (y a : Space3) :
    DS.translate y (DS.translate a z) = DS.translate (y+a) z := by
  funext k i
  simp only [DS.translate, Pi.smul_apply, smul_eq_mul, cis, inner_add_right, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem Stage.fitted_translate (S : Stage s j) (z : Amp) (a : Space3) :
    S.fitted (DS.translate a z) = S.fitted z := by
  simp only [Stage.fitted, translate_add]
  exact integral_add_right_eq_self (μ := (volume : Measure Space3))
    (fun y : Space3 => probePower S.probe (DS.translate y z)^2 *
      S.localSymbol (S.project (DS.translate y z))) a

theorem Stage.radialData_congr (S : Stage s j) {z z' : Amp} (h : scalar z = scalar z') :
    S.radialData z = S.radialData z' := by
  have hw : weight S.probe S.cutoff z = weight S.probe S.cutoff z' := by
    funext y
    simp only [weight, probePower, scalar_translate, h]
  have hx : centre S.probe S.cutoff z = centre S.probe S.cutoff z' := by
    simp only [centre, normalization, hw]
  have hz : ∀ k, z k (.inr ()) = z' k (.inr ()) := fun k => congrFun (congrFun h k) sc
  simp only [Stage.radialData, hx]
  funext k a
  cases a <;> simp [spherical, weightedAmp, DS.translate, hz, sc]

theorem Stage.fitted_congr (S : Stage s j) (valid : S.valid) {z z' : Amp}
    (h : scalar z = scalar z') (hz : S.onTube z) (hz' : S.onTube z') :
    S.fitted z = S.fitted z' := by
  obtain ⟨zero, lower, _, H, _, law⟩ := valid
  apply integral_congr_ae
  filter_upwards with y
  let q := S.project (DS.translate y z)
  let q' := S.project (DS.translate y z')
  have hy : scalar (DS.translate y z) = scalar (DS.translate y z') := by
    rw [scalar_translate, scalar_translate, h]
  have hq : scalar q = scalar q' := by
    calc
      scalar q = scalar (S.project (scalar (DS.translate y z))) := S.projectScalar _
      _ = scalar (S.project (scalar (DS.translate y z'))) := by rw [hy]
      _ = scalar q' := (S.projectScalar _).symm
  have ap : ∀ {v v'}, scalar v = scalar v' → probePower S.probe v = probePower S.probe v' :=
    fun h => by simp only [probePower, h]
  have hloc : S.localSymbol q = S.localSymbol q' := by
    by_cases ha : S.edge < probePower S.probe q
    · have ha' : S.edge < probePower S.probe q' := ap hq ▸ ha
      have Hq := (law q (hz.2.1 y ha)).2.2.2.2.2.2.2.2
      have Hq' := (law q' (hz'.2.1 y ha')).2.2.2.2.2.2.2.2
      have hD : normalization S.probe S.cutoff q = normalization S.probe S.cutoff q' := by
        simp only [normalization, weight, probePower, scalar_translate, hq]
      have hs : S.six q = S.six q' := by simp only [Stage.six, S.radialData_congr hq]
      rw [Hq, Hq', ap hq, hs, hD]
    · rw [zero q (le_of_not_gt ha), zero q' (ap hq ▸ le_of_not_gt ha)]
  change probePower S.probe (DS.translate y z)^2 * S.localSymbol q =
    probePower S.probe (DS.translate y z')^2 * S.localSymbol q'
  rw [ap hy, hloc]

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

def nativeVector (j : ℕ) (z : Amp) : x.H.E :=
  x.F.D (r j • dilate (length c (r j)) z) x.F.o

/-- The finite fit used in the existing coherent jet test is fixed on
whole native perturbation germs. The active raw operator is tested with
the count guard of `d.data.windows`, on these same coherent vectors. -/
def Calibrates (d : HighClock x f J) (b : Fits) (centres : ℝ → Set Amp) : Prop :=
  ∃ S : ∀ j, Stage d.s j, (∀ j ≥ d.s.floor, (S j).valid) ∧
    (∀ z, Amplitude z → Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z))
      atTop (𝓝 0)) ∧
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        ∃ η > (0:ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
          let z := native R j (y + ∑ i, p i • toEnergy units (v i))
          let u := nativeVector (x := x) j z
          (S j).onTube z ∧ b.fraction j z = (S j).fitted z ∧
          u ∈ x.F.number.root.domain ∧ rawMean x.F.number u ≤
            (r j)^2 * (d.data.windows.counts.edge j - η)

end QG.Canonical.BH.FractionSymbol

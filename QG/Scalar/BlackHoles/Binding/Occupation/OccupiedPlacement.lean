import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartCut
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartTravel
import QG.Scalar.BlackHoles.Binding.Occupation.NativeFlags
import QG.Scalar.BlackHoles.Binding.Occupation.NativePlacement
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedEnlargement

/-! The released placement on the original optical and moving-row coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (Placement TravelSplit Coefficients)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedPlacement

open OccupiedWorking (reserveWorking working_project)
open OccupiedChartSum (chart output output_read)
open OccupiedMateAxes (Positive ordered)
open OccupiedSeparation (Ready)
open OccupiedOutput (joint)
open NativeAmbient (Eligible Row)
open NativeSelected (Source law)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)
    {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)

local notation "ready[" R "]" => Ready B.prices.edge R

section Placement

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (source : ∀ (_ : ℕ) (_ _ : ℝ), Source x μ)
    (S : Split x.H x.H x.H) (travel : ∀ j, TravelSplit x j S)
    (P : Positive x.H μ n)
    (hpair : ∀ u t, x.θ.boundary.symmetry.mate (S.pair u t) =
      S.pair (x.θ.boundary.symmetry.mate u) (x.θ.boundary.symmetry.mate t))

local notation "G" => ordered x μ P
local notation "W[" R "]" => reserveWorking D R ready[R] true
local notation "O[" R "]" => output D μ S G R ready[R] hμ

/-- The same physical attachment fixes the working projection, both
clock signs, both charges and the full travelling algebra. -/
def make (R : ℝ) : Placement B R := by
  refine {
    labelMeasure := μ
    source := source
    residual := S
    travel := travel
    output := O[R]
    reflected := OccupiedOutput.reflected μ O[R]
    working := W[R]
    reversal := OccupiedOutput.reversal μ O[R] W[R]
    workingProjection := ?_
    hard := ?_
    momentum := ?_
    ordinaryTravel := ?_
    ordinaryTravelReflected := ?_
    shear := b.b
    shearPositive := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.5364) b.shot.1.1.1 }
  · exact ⟨(working_project D R ready[R] true).isSelfAdjoint,
      (working_project D R ready[R] true).isIdempotentElem.eq⟩
  · exact OccupiedChartCut.hard D μ S G R B.prices hμ
  · intro U hU
    exact ⟨OccupiedCharges.cut x R U, fun v n => OccupiedCharges.cut_wave x R hU n v,
      OccupiedChartCut.momentum D μ S G R B.prices hμ U hU⟩
  · exact fun _ hg hs => OccupiedChartTravel.ordinaryTravel D μ S G B.prices.edge R hg hs hμ
  · exact fun _ hg hs =>
      OccupiedChartTravel.ordinaryTravelReflected D μ S B.prices.edge R hg hs hμ P hpair

/-- Both actual output reads on their signed working projections. -/
theorem read (R : ℝ) (side : Bool) (v : x.H.E) :
    let A := make B D μ hμ source S travel P hpair R
    (if side then A.output else A.reflected).read (reserveWorking D R ready[R] side v)
      =ᵐ[joint μ] chart D μ S G R ready[R] side v := by
  cases side
  · exact OccupiedReflected.reflected_read D μ S P hpair R ready[R] hμ v
  · exact output_read D μ S G R ready[R] hμ v

end Placement

section Native

variable {B} {e : ℝ} {ρ : Measure Mat3} {C₀ : Front.Centre}
    (front : QG.Canonical.BH.Front.Read B e ρ C₀)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SigmaFinite (σ j d z))
    (Y : ∀ j d z, Eligible B j d z → Source x (law σ j d z))

include hσ in
theorem sf (j : ℕ) (d z : ℝ) (hk : Eligible B j d z) : SFinite (σ j d z) := by
  let _ := hσ j d z hk
  infer_instance

local notation "hs" => sf σ hσ
local notation "μ" => NativePreplacement.measure front σ hs
local notation "hr" => NativePreplacement.reverse front σ hs

include Y

/-- A norm-preserving original source gives positive row measure, also
when all its unused multiplicities are retained. -/
theorem row_ne_zero (j : ℕ) (d z : ℝ) (hk : Eligible B j d z) : σ j d z ≠ 0 := by
  have h := (Y j d z hk).inner x.o x.o
  intro hz
  simp [law, hz, inner_self_eq_norm_sq_to_K, show ‖x.o‖ = 1 from QG.Cutoffs.vacuumNorm x.C.D] at h

theorem dyad_pos (j : ℕ) : 0 < (μ) {q | q.1.1 = j} :=
  NativePreplacement.dyad_pos front σ hs (row_ne_zero σ Y) j

theorem nonzero : μ ≠ 0 := by
  intro he
  have hp := dyad_pos front σ hσ Y 0
  rw [he] at hp
  exact (lt_irrefl _ hp)

variable {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2
      ((NativePreplacement.measure front σ (sf σ hσ)).prod (volume : Measure ℝ)))

local notation "A" => OccupiedOrdering.positive D μ hr (dyad_pos front σ hσ Y) entries
local notation "sourceRows" => NativeSelected.sources front σ hs
  (fun j d z hk => NativeFlags.law_sigmaFinite σ j d z (hσ j d z hk)) Y

/-- One measure and one list before selecting the occupied factor. The
two full spatial factors, travelling insert and optical complement are
fixed on the original Fock space, independently of the choice of list. -/
def reserveNative (R : ℝ) : Placement B R :=
  make B D μ (nonzero front σ hσ Y) sourceRows
    (OccupiedResidualSplit.residual x) (OccupiedEnlargement.travel x) A
    (OccupiedResidualSplit.mate x) R

/-- Transport the actual output reads to any installation of this placement. -/
theorem native_read (R : ℝ) (V : Placement B R) [IsFiniteMeasure V.labelMeasure]
    (hV : V = reserveNative D front σ hσ Y entries R) (he : V.labelMeasure = μ)
    (side : Bool) (v : x.H.E) :
    (if side then V.output else V.reflected).read (reserveWorking D R ready[R] side v)
      =ᵐ[joint V.labelMeasure] chart D V.labelMeasure V.residual
        (he.symm ▸ ordered x μ A) R ready[R] side v := by
  subst V
  exact read B D μ (nonzero front σ hσ Y) sourceRows
    (OccupiedResidualSplit.residual x) (OccupiedEnlargement.travel x) A
    (OccupiedResidualSplit.mate x) R side v

end Native

end QG.Scalar.Binding.OccupiedPlacement

namespace QG.Scalar.Binding.OccupiedPlacement

open NativeAmbient (Eligible Row)
open NativeSelected (Source law)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}

variable (D : BindingReserveInputs.Data x p n C τ)
    {e : ℝ} {ρ : Measure Mat3} {C₀ : Front.Centre}
    (front : QG.Canonical.BH.Front.Read B e ρ C₀)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SigmaFinite (σ j d z))
    (Y : ∀ j d z, Eligible B j d z → Source x (law σ j d z))
    {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2
      ((NativePreplacement.measure front σ (sf σ hσ)).prod (volume : Measure ℝ)))

abbrev native (R : ℝ) : Placement B R :=
  reserveNative (OccupiedReserve.original D) front σ hσ Y entries R

end QG.Scalar.Binding.OccupiedPlacement

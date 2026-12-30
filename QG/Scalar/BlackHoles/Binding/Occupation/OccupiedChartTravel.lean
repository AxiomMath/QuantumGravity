import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartAction
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveMeasurements
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReflected

/-! The two ordinary travelling Weyl matrix elements in the physical release placement. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Coefficients)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedChartTravel

open GlobalTableSpectrum (floor)
open OccupiedWorking (reserveWorking cells mem_cells working_apply reserveWorking_mate)
open OccupiedChartSum (term term_apply chart chart_apply output output_read)
open OccupiedOutput (joint reflected)
open OccupiedMateAxes (Positive ordered)
open OccupiedSeparation (Ready)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (S : Split x.H x.H x.H)
    (G : OccupiedAnalysis.Ordered x.H μ n) (edge R : ℝ)
    {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

local notation "J[" a "]" => OccupiedReserve.attachment D a
local notation "read[" a "]" => ContinuousLinearMap.adjoint (LinearIsometry.toContinuousLinearMap J[a])
local notation "mesh[" side "]" => cells (floor n) R (Ready edge R) side
local notation "W[" side "]" => reserveWorking D R (Ready edge R) side
local notation "T" => unitaryOp (x.F.D g)
local notation "U" => S.right.pull T

include hg hs

private theorem entry (side : Bool) (a : Cell) (ha : a ∈ mesh[side])
    (a' : Cell) (ha' : a' ∈ mesh[side]) (v w : x.H.E) :
    ⟪projector J[a] v, T (projector J[a'] w)⟫_ℂ =
      ⟪term D μ S G a v, (U).compLpL 2 (joint μ) (term D μ S G a' w)⟫_ℂ := by
  obtain ⟨hr, hR, hf, hb, ht⟩ := mem_cells.mp ha
  obtain ⟨_, hR', hf', hb', ht'⟩ := mem_cells.mp ha'
  rw [term_apply D μ S G a ⟨hf,hb⟩, term_apply D μ S G a' ⟨hf',hb'⟩]
  by_cases he : a = a'
  · subst a'
    exact (D.travel hr hg hs a hR ⟨hf,hb⟩ (read[a] v) (read[a] w)).trans
      (OccupiedChartAction.movingProduct μ S G a ⟨hf,hb⟩ b.b T (read[a] v) (read[a] w)).symm
  · exact (D.travel_apart hr hg hs a hR ⟨hf,hb⟩ a' hR' ⟨hf',hb'⟩ he
      (read[a] v) (read[a'] w)).trans (OccupiedChartAction.movingProduct_apart μ S G a ⟨hf,hb⟩ b.b
        T a' ⟨hf',hb'⟩ (ht.trans ht'.symm) he (read[a] v) (read[a'] w)).symm

private theorem matrix (side : Bool) (v w : x.H.E) :
    ⟪W[side] v, T (W[side] w)⟫_ℂ =
      ⟪chart D μ S G R (Ready edge R) side v,
        (U).compLpL 2 (joint μ) (chart D μ S G R (Ready edge R) side w)⟫_ℂ := by
  rw [working_apply, working_apply, chart_apply, chart_apply, map_sum, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun a' ha' => entry D μ S G edge R hg hs side a ha a' ha' v w

private theorem read_matrix (side : Bool) (A : Coefficients (x := x) x.H JointIndex (joint μ))
    (hA : ∀ v, A.read (W[side] v) =ᵐ[joint μ] chart D μ S G R (Ready edge R) side v)
    (v w : x.H.E) :
    ⟪W[side] v, x.F.D g (W[side] w)⟫_ℂ =
      ∫ p, ⟪A.read (W[side] v) p, U (A.read (W[side] w) p)⟫_ℂ ∂joint μ := by
  let Y := chart D μ S G R (Ready edge R) side
  refine (matrix D μ S G edge R hg hs side v w).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA v, hA w, (U).coeFn_compLpL (Y w)] with p hv hw hu
  change ⟪Y v p, (U).compLpL 2 (joint μ) (Y w) p⟫_ℂ =
    ⟪A.read (W[side] v) p, U (A.read (W[side] w) p)⟫_ℂ
  rw [hu, hv, hw]

variable (hμ : μ ≠ 0)

local notation "O" => output D μ S G R (Ready edge R) hμ

theorem ordinaryTravel (v w : x.H.E) :
    ⟪W[true] v, x.F.D g (W[true] w)⟫_ℂ =
      ∫ p, ⟪(O).read (W[true] v) p, U ((O).read (W[true] w) p)⟫_ℂ ∂joint μ :=
  read_matrix D μ S G edge R hg hs true O (output_read D μ S G R _ hμ) v w

variable (P : Positive x.H μ n)

local notation "mate" => x.θ.boundary.symmetry.mate
local notation "A" => reflected μ (output D μ S (ordered x μ P) R (Ready edge R) hμ)

theorem ordinaryTravelReflected
    (hpair : ∀ (u t : x.H.E), mate (S.pair u t) = S.pair (mate u) (mate t))
    (v w : x.H.E) :
    ⟪mate (W[true] v), x.F.D g (mate (W[true] w))⟫_ℂ =
      ∫ p, ⟪(A).read (mate (W[true] v)) p, U ((A).read (mate (W[true] w)) p)⟫_ℂ ∂joint μ := by
  simp only [reserveWorking_mate]
  exact read_matrix D μ S (ordered x μ P) edge R hg hs false A
    (OccupiedReflected.reflected_read D μ S P hpair R _ hμ) (mate v) (mate w)

end QG.Scalar.Binding.OccupiedChartTravel

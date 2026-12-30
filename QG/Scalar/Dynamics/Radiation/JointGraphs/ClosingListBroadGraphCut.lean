import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadLift
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawGroup

/-! The generator of a raw row on the third number graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private numberCut_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

private theorem broad_raw_colour_row (Y : NewtonRows Z visible Ec δ a) (masked b : Bool) (j : ℕ) :
    NewtonColourAt Z.window Y.U (fun i => if masked then Y.mask j i else 1)
      (newtonRawKeep Z.window.d b j) (fun n => Y.A masked b n j) := by
  cases masked
  · exact Y.unmasked b j
  · exact Y.masked b j

/-- The raw generator is the limit of the number cuts, with an
inverse-cutoff error bounded by the third number graph norm. -/
theorem BroadRawGroup.number_cut {Y : NewtonRows Z visible Ec δ a} {masked b : Bool} {j : ℕ}
    (G : BroadRawGroup Y masked b j) {v z : completedHilbert.E}
    (hv : Graph ((base c).F.number.power 3) v z) :
    ∃ x, Graph G.generator.operator v x ∧ ∀ m : ℕ, 3 ≤ m →
      ‖x - Y.A masked b m j ((base c).F.number.P (Iic (m : ℝ)) v)‖ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ := by
  let E : Spectrum completedHilbert := (base c).F.number
  let M (n : ℕ) : Op completedHilbert := E.P (Iic (n : ℝ))
  let T (n : ℕ) : Op completedHilbert := Y.A masked b n j * M n
  have hGraph (n : ℕ) (u : completedHilbert.E) :
      Graph G.generator.operator (M n u) (T n u) :=
    G.step n (M n u) (numberCut_finiteCount c n u)
  have hCount {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) (n : ℕ) :
      finiteCount (base c) k (M n u) := by
    by_cases hn : n ≤ k
    · exact finiteCount_mono hn (numberCut_finiteCount c n u)
    · rw [show M n u = u from finiteCount_mono (le_of_not_ge hn) hu]
      exact hu
  have hRow {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) (n : ℕ) :
      T n u = Y.A masked b k j (M n u) :=
    graphUnique (hGraph n u) (G.step k (M n u) (hCount hu n))
  have hStable {k : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) k u) :
      Tendsto (fun n => T n u) atTop (𝓝 (Y.A masked b k j u)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun n hn => ?_)
    change Y.A masked b k j u = T n u
    rw [hRow hu n, show M n u = u from finiteCount_mono hn hu]
  have hWindow (A : ℝ) (hA : 3 ≤ A) (u : completedHilbert.E) (hu : E.P (Iic A) u = u) :
      (∀ n, ‖T n u‖ ≤ A^2 * ‖u‖) ∧ ∃ y, Tendsto (fun n => T n u) atTop (𝓝 y) := by
    let k := ⌈A⌉₊
    have hk : finiteCount (base c) k u := by
      change M k u = u
      calc
        _ = M k (E.P (Iic A) u) := congrArg (M k) hu.symm
        _ = E.P (Iic A) u :=
          DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (Nat.le_ceil A)).1 u
        _ = u := hu
    have hDegree : (k : ℝ) + 1 ≤ A^2 := by
      have hCeil : (k : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith only [hA])
      nlinarith only [hA, hCeil, sq_nonneg (A - 2)]
    refine ⟨fun n => ?_, _, hStable hk⟩
    rw [hRow hk n]
    have hCost := (broad_raw_colour_row Y masked b j).step k (M n u) (hCount hk n)
    have hContract : ‖M n u‖ ≤ ‖u‖ := (fromSpectral E).toEvents.contract measurableSet_Iic u
    exact (by simpa only [one_mul] using hCost.2 : ‖Y.A masked b k j (M n u)‖ ≤
      ((k : ℝ) + 1) * ‖M n u‖).trans
      (mul_le_mul hDegree hContract (norm_nonneg _) (sq_nonneg A))
  have hOrder : (2 : ℕ) < 3 := by decide
  obtain ⟨x, hx⟩ := broad_strong_of_energy E hOrder T
    ((eventually_ge_atTop (3 : ℝ)).mono fun A hA => hWindow A hA) hv
  refine ⟨x, graphLimit (G.generator.real id measurable_id).isClosed
    (spectrum_Iic_tendsto E v) hx (Eventually.of_forall fun n => hGraph n v), ?_⟩
  intro m hm
  have hm' : 3 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw := hStable (numberCut_finiteCount c m v)
  apply le_of_tendsto' (hx.sub hw).norm
  intro n
  calc
    _ ≤ (2 : ℝ)^(2+1) * (m : ℝ)^2 * ((m : ℝ)^3)⁻¹ * ‖z‖ :=
      broad_energy_tail E hOrder (by linarith only [hm']) (T n)
        (fun A hA u hu => (hWindow A (hm'.trans hA) u hu).1 n) hv
    _ = _ := by
      have hm₀ : (m : ℝ) ≠ 0 := by linarith only [hm']
      field_simp
      ring

end QG.Scalar.Dynamics.Radiation

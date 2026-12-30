import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourScales
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftWindow
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalClosure
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalExp
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalLeak
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalNumber
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOperator

/-! The Stone generators of the actual local splitting. Both the
number estimate and the exponential estimate refer to the rotation
already selected at the common clock. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000

/-- Use Stone time on both sides of a comparison. Physical unit
time is -1/ℏ. The bounded row is the generator after the input cut. -/
structure NewtonLocalGroup (c : Constants) where
  generator : Spectrum completedHilbert
  flow : ℝ → Unitary completedHilbert completedHilbert
  stone : Stone generator flow
  row : ℕ → Op completedHilbert
  C : ℝ
  nonneg : 0 ≤ C
  step : ∀ n v, finiteCount (base c) n v →
    Graph generator.operator v (row n v) ∧ ‖row n v‖ ≤ C*((n:ℝ)+1)*‖v‖
  raises : ∀ n v, finiteCount (base c) n v → finiteCount (base c) (n+1) (row n v)
  K : ℝ
  positive : 0 < K
  number : ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    let A := (completedSectors.fock c.hbar).number
    ∀ {v y}, Graph (A.power 8) v y → A.graphBound 8 (flow t v) (K*‖y‖)
  growth : ∀ᶠ d : ℝ in atTop, ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let W : Op completedHilbert := (base c).F.energy.bounded (newtonColourWeight d σ)
    ∀ v, ‖W (flow t v)‖ ≤ Real.exp (d/2000) * ‖W v‖
  transfer : ∀ᶠ d : ℝ in atTop, ∀ {n v}, finiteCount (base c) n v →
    let E : Spectrum completedHilbert := (base c).F.energy
    E.P (newtonColourBand d 3) v = v → E.P (newtonColourBand d 4) (row n v) = row n v

/-- The empty high-frequency band at the square-block gap. -/
def newtonLocalVacuum (K : ℕ) : Op completedHilbert :=
  let A := {k : Space3 | ‖k‖ ∈ Ioi (6/(2 : ℝ)^(K*K))}
  let N := relativeEntry_countBandNumber A (measurableSet_Ioi.preimage continuous_norm.measurable)
  (N.spectral completedSectors).P (Iio 1)

/-- Every finite-count value is a strong limit of the same literal
prefixes, with the original window form on both colours. -/
def NewtonLocalRotation {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (Z : Choice c C q ε j₀ W)
    (D : Bool → NewtonLocalGroup c) : Prop :=
  let w := Z.window
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let e (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  let t := -1 / c.hbar
  Z.inner.map = ((D false).flow t).trans ((D true).flow t) ∧
    (∀ i : Bool, ∀ K : ℕ, K % 2 = (if i then 1 else 0) → ∀ t v,
      newtonLocalVacuum K ((D i).flow t v) = (D i).flow t (newtonLocalVacuum K v)) ∧
    ∃ U : Fin 2 → ℕ → ℕ → Op completedHilbert,
      (∀ i j n u v, ⟪u, U i j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c (ramp c) (profile c) (r n) (ℓ n) (w.I n)
          completedSectors (w.cap n) (w.F n) (e j) u v) ∧
      ∀ i : Bool, ∀ n v, finiteCount (base c) n v →
        Tendsto (fun k => newtonLocalPrefix w U (if i then 1 else 0) k (k+1) v)
          atTop (𝓝 ((D i).row n v))

/-- The stage floor depends only on the fixed cube and physical
constants. No choice of incoming column or outer product enters. -/
theorem newton_local_groups (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {q : ℕ} {ε : ℝ} (Z : Choice c C q ε j₀ W),
      ∃ D, NewtonLocalRotation Z D := by
  filter_upwards [newton_local_exp c C] with j₀ exponential
  intro W q ε Z
  obtain ⟨U,Y,V,hU,hY,hV,hZ,_,K,hK,number⟩ := newton_local_number Z
  obtain ⟨B,hB,step⟩ := newton_local_prefix Z U hU
  let w := Z.window
  let T := newtonLocalPrefix w U
  have hc := c.quantum
  have hWidth : 0 < 2*w.C₁+1 := by linarith [w.energy]
  have hTime {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) : |-t*c.hbar| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_right ht hc.le).trans_eq (inv_mul_cancel₀ hc.ne')
  have hG (i : Fin 2) := poleColour_windowGraph C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 completedSectors Z.start
    w.J w.stage w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
    (U i) (hU i) (Y i) (V i) (hY i) (hV i)
  choose G hWave hGraph using hG
  have closed (i : Fin 2) := newton_local_closure c w.d w.J i hWidth (T i)
    (G i) hB (hGraph i) (fun M j => (step i M j).2)
  have hRow (i : Fin 2) := newton_local_operator c (G i) hB (fun n v hv => by
    obtain ⟨y,hy,_,_,hN⟩ := closed i n v hv
    exact ⟨y,hy,hN⟩)
  choose F hF using hRow
  have graph (i : Fin 2) (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      Graph (G i).operator v (F i n v) := by
    have h := (hF i n).2 v
    rwa [show (base c).F.number.P (Iic (n : ℝ)) v = v from hv] at h
  have limit (i : Fin 2) (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      Tendsto (fun k => T i k (k+1) v) atTop (𝓝 (F i n v)) := by
    obtain ⟨y,hy,hlim,_⟩ := closed i n v hv
    rwa [graphUnique (graph i n v hv) hy]
  let flow (i : Fin 2) (t : ℝ) := V i (-t*c.hbar)
  have growth (i : Fin 2) : ∀ᶠ d : ℝ in atTop, ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let R : Op completedHilbert := (base c).F.energy.bounded (newtonColourWeight d σ)
      ∀ v, ‖R (flow i t v)‖ ≤ Real.exp (d/2000) * ‖R v‖ := by
    filter_upwards [exponential Z U hU, eventually_gt_atTop (0:ℝ)] with d comm hd
    intro t ht σ hσ R v
    have hLimit (s : ℝ) (v : completedHilbert.E) :
        Tendsto (fun M => Y i M (1*s) v) atTop (𝓝 (flow i s v)) := by
      simpa only [flow, one_mul, neg_mul, neg_neg, mul_div_cancel_right₀ _ hc.ne'] using
        (hV i v).tendsto_at (-s*c.hbar)
    refine (wickVertexDyadic_colourFlow_cutoffBound (T i) (fun M j => (step i M j).1)
      R (comm σ hσ i) (Y i) (flow i) 1 (hY i) hLimit t v).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [abs_one, mul_one]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c.hbar*d/2000)).trans_eq
      (by field_simp)
  let group (i : Fin 2) : NewtonLocalGroup c :=
    { generator := G i
      flow := flow i
      stone := stoneOfGroup (G i) fun t v => by
        unfold flow
        rw [hWave, neg_mul, neg_neg, mul_div_cancel_right₀ _ hc.ne']
      row := F i
      C := B
      nonneg := hB
      step := fun n v hv => ⟨graph i n v hv, (F i n).le_of_opNorm_le (hF i n).1 v⟩
      raises := fun n v hv => by
        obtain ⟨y,hy,_,hc,_⟩ := closed i n v hv
        rwa [graphUnique (graph i n v hv) hy]
      K := K
      positive := hK
      number := fun ht => number i _ (hTime ht)
      growth := growth i
      transfer := by
        filter_upwards [newton_local_leak Z U] with d leak
        exact fun hv h => leak i h (limit i _ _ hv) }
  refine ⟨fun i => group (if i then 1 else 0), ?_, ?_, U,hU,fun i => limit (if i then 1 else 0)⟩
  · change Z.inner.map = (V 0 (-(-1/c.hbar)*c.hbar)).trans (V 1 (-(-1/c.hbar)*c.hbar))
    rwa [neg_div, neg_neg, div_mul_cancel₀ _ hc.ne']
  · intro i k hParity t v
    let a : Fin 2 := if i then 1 else 0
    have ha : k % 2 = a.val := by cases i <;> exact hParity
    have gap := rareReturn_closing_colour_radial_gap w Z.start a k ha
    exact (rareReturn_closing_colour_soft_window C (ramp c) (profile c) w completedSectors a k
      measurableSet_Ioi (U a) (Y a) (V a) gap.1 gap.2 (hU a) (hY a) (hV a)).1 (-t*c.hbar) v

end QG.Scalar.Laboratory

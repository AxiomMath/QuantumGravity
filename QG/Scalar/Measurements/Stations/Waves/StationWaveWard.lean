import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbes
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePath
import QG.Scalar.Measurements.Stations.Waves.StationWaveReadClosure

/-! A single family of homogeneous probes on the two concentric cones. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b t a l d C q : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z}
  {H : Harmonics} {I : Band} {X g : ℝ → ℝ} {u v χ : ℝ × ℝ → ℝ}
  {W : Label → ModeIndex → ℝ × ℝ → ℝ}

def stationWaveFace (b : ℝ) (X : ℝ → ℝ) (W : Label → ModeIndex → ℝ × ℝ → ℝ) :
    Label → Profile := fun p m s => W p m (b-X s,X s)

/-- Only the odd Ward fields are used in the monochromatic comparison. -/
def StationWaveWard (b t : ℝ) (u v : ℝ × ℝ → ℝ)
    (W : Label → ModeIndex → ℝ × ℝ → ℝ) : Prop :=
  ∀ p m, m.type = .odd →
    StationWaveField b t 0 (stationWavePotential id u v m) (W p m)
      (fun _ r => W p m (b-r,r))

theorem StationWaveWard.restrict (h : StationWaveWard d t u v W) (hb : b ≤ d) (ha : t ≤ a) :
    StationWaveWard b a u v W := by
  intro p m hm
  have F := h p m hm
  refine ⟨fun q hq hqd => F.regular q (ha.trans hq) (hqd.trans hb),
    fun q hq hqd => F.equation q (ha.trans hq) (hqd.trans hb),
    fun s hs => F.axis s ⟨ha.trans hs.1,hs.2.trans hb⟩,?_⟩
  intro r _ i hi
  rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]

/-- Compact tests of one odd harmonic against arbitrary smooth incident
variations, on the entire upper face. -/
def StationWaveReading (V : Canonical.Null.Inverse H D true C) (G : Label → Profile) : Prop :=
  ∀ (p : Label) (m : ModeIndex), m.type = .odd →
    ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 D.B →
      (∫ s in (0:ℝ)..D.B, f s * deriv (G p m) s - deriv f s * G p m s) =
        2 * (pairAmp (amplitude c.hbar p) (V.f (fun j => if j = m then f else 0))).im

theorem StationWaveReading.edge {V : Canonical.Null.Inverse H D true C}
    {G : Label → Profile} (h : StationWaveReading V G)
    (p : Label) {m : ModeIndex} (hm : m.type = .odd)
    (hG : ∀ s ∈ Icc 0 D.B, ContDiffAt ℝ 1 (G p m) s)
    {f : ℝ → ℝ} (hf : StationWaveEdge D.B f) :
    2 * (pairAmp (amplitude c.hbar p) (V.f (stationWaveSingle m D.B f))).im =
      ∫ s in (0:ℝ)..D.B, f s * deriv (G p m) s - deriv f s * G p m s := by
  have hB := D.regular.2.2.2.2.2.2.1
  refine (stationWaveReadClosure V p m hG (h p m hm) _ (hf.single hB m)).symm.trans ?_
  rw [intervalIntegral.integral_of_le hB.le,intervalIntegral.integral_of_le hB.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he : (Ioo 0 D.B).indicator f =ᶠ[𝓝 s] f :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ h => indicator_of_mem h f
  simp only [he.eq_of_nhds,he.deriv_eq]

theorem StationWaveReading.band {V : Canonical.Null.Inverse H D true C}
    {G : Label → Profile} (h : StationWaveReading V G)
    (ha : 0 ≤ I.A) (hb : I.B ≤ D.B) : StationOddReading V I G := by
  intro p m hm f hf hs
  have hI : I.A ≤ I.B := by
    unfold Band.A Band.B
    linarith only [I.inside.1]
  have hB := D.regular.2.2.2.2.2.2.1
  have hIn : I.range ⊆ Ioo 0 D.B := Ioo_subset_Ioo ha hb
  rw [← h p m hm f hf (hs.trans hIn)]
  let U (s : ℝ) := f s * deriv (G p m) s - deriv f s * G p m s
  have hOff (s : ℝ) (hs₁ : s ∉ I.range) : U s = 0 := by
    have hOut : s ∉ tsupport f := fun ht => hs₁ (hs ht)
    simp [U,image_eq_zero_of_notMem_tsupport hOut,deriv_of_notMem_tsupport hOut]
  rw [intervalIntegral.integral_of_le hI,intervalIntegral.integral_of_le hB.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIn
    (fun s hs' => hOff s hs'.2)

/-- Localize the larger solution once. On the switch support the same
representative and its strong derivative recover the smaller solution. -/
theorem StationWaveWard.probes (h : StationWaveWard d t u v W) (hb : b ≤ d) (ha : t ≤ a)
    (hl : l < d) (hχ : StationWaveWindow a l d χ) (X : ℝ → ℝ) (I : Band)
    (hOne : ∀ p : ℝ × ℝ, p.1 ∈ tsupport g → 0 ≤ p.2 → p.1+p.2 ≤ b →
      χ =ᶠ[𝓝 p] (fun _ => 1)) :
    ∃ P : StationWaveProbes I X b t a l u v g,
      P.trace = stationWaveFace b X W ∧ ∀ p m, m.type = .odd →
        ∀ s, ⇑(P.path p m s) =ᵐ[volume] fun r => stationWaveLoad χ (W p m) (s,r) := by
  have hD := h.restrict le_rfl ha
  have hB := h.restrict hb le_rfl
  choose P U hP hU hDer hPath hRep using fun p m hm => stationWaveProbePath hl hχ (hD p m hm)
  let Q (p : Label) (m : ModeIndex) := if hm : m.type = .odd then P p m hm else 0
  have hC (p : Label) (m : ModeIndex) : Continuous (Q p m) := by
    by_cases hm : m.type = .odd
    · simpa only [Q,dite_eq_left hm] using hP p m hm
    · simp only [Q,dite_eq_right hm]
      exact continuous_const
  refine ⟨⟨Q,stationWaveFace b X W,hC,fun p m hm => dite_eq_right hm,?_⟩,rfl,?_⟩
  · intro p m hm
    rw [show Q p m = P p m hm from dite_eq_left hm]
    refine ⟨W p m,fun r => W p m (b-r,r),U p m hm,hB p m hm,fun _ _ => rfl,
      (hU p m hm).continuousOn,fun s _ => hDer p m hm s,?_⟩
    intro s hs
    filter_upwards [hRep p m hm s] with r hr hx ht
    exact hr hx (hOne (s,r) hs hx.le ht.le)
  · intro p m hm s
    simpa only [Q,dite_eq_left hm] using hPath p m hm s

end QG.Scalar.Measurements.Stations

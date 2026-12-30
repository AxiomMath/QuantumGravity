import QG.Geometry.Hamiltonian.MultiplierLine

/-! Freeze a weighted multiplier independently of the state. The
neighborhood for the first variation is taken in the product. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Constants} {s : ℕ}

structure FrozenAt (c : Constants) (z : E → Fields) (p : E → Potentials)
    (m : Potentials) (y : E) : Prop where
  integrable : ∀ᶠ w in 𝓝 y, Integrable ((z w).hamiltonianDensity c (p w) m)
  variation : Generates c z p m (fun w => potential c (z w) (p w) m) y

set_option maxHeartbeats 500000 in
theorem small_frozen {Z : E → FreeData s} {P : E → Unknown s}
    (hz : Z 0 = 0) (hp : P 0 = 0)
    (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0)
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (readData (Z y)) (readPotential (P y))) :
    ∀ᶠ y in 𝓝 0, RegularState c (readData (Z y)) (readPotential (P y)) ∧
      ∀ᶠ m : Unknown s in 𝓝 0,
        FrozenAt c (readData ∘ Z) (readPotential ∘ P) (readPotential m) y := by
  let L : E × Unknown s → FreeData s := Z ∘ Prod.fst
  let U : E × Unknown s → Unknown s := P ∘ Prod.fst
  let M : E × Unknown s → Unknown s := Prod.snd
  have hl : AnalyticAt ℝ L 0 := ha.comp_of_eq analyticAt_fst rfl
  have hu : AnalyticAt ℝ U 0 := hb.comp_of_eq analyticAt_fst rfl
  have hm : AnalyticAt ℝ M 0 := analyticAt_snd
  have ht : Tendsto (Prod.fst : E × Unknown s → E) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have h := first_variation (c := c) (Z := L) (P := U) (M := M) hz hp rfl hl hu hm
    (ht.eventually hs)
  obtain ⟨hm₁, hm₂⟩ := potential_decay hm
  have hd := (fieldBounds_of_analytic (Z := L) (P := U) hz hp hl hu).hamiltonian_decay c
    (m := readPotential ∘ M) hm₁ hm₂
  have hi := (hd.integral (by decide)).1
  have he := (hi.eventually_nhds.and h).curry_nhds (x := (0:E)) (y := (0:Unknown s))
  filter_upwards [hs, state_regular (fieldBounds_of_analytic hz hp ha hb) c, he] with y hy hr hf
  refine ⟨hr hy.1 hy.2, hf.mono fun m h' => ⟨?_, ?_⟩⟩
  · have hπ : Tendsto (fun w : E => (w, m)) (𝓝 y) (𝓝 (y,m)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hπ.eventually h'.1
  · intro a heq hda
    exact h'.2 (fun t => (a t, m)) (Prod.ext heq rfl) (hda.prodMk (differentiableAt_const m))

end QG.Geometry.Hamiltonian

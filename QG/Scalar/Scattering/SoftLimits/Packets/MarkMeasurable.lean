import QG.Scalar.Scattering.Trees.Vertices.TreeMeasurable
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

section Coordinates

variable {X : Type} [MeasurableSpace X]

private theorem markMeasurable_coord {f : X → Space3} (hf : Measurable f) (i : Axis) :
    Measurable (fun x => f x i) :=
  (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).measurable.comp hf

private theorem markMeasurable_null {f : X → Space3} (hf : Measurable f) :
    Measurable (fun x => nullVec (f x)) :=
  hf.norm.prodMk hf

private theorem markMeasurable_total {n : ℕ} {f : X → Shell n} (hf : Measurable f) :
    Measurable (fun x => total (f x)) :=
  Finset.measurable_sum _ fun i _ => markMeasurable_null ((measurable_pi_apply i).comp hf)

private theorem markMeasurable_minkowski {p q : X → Four}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => minkowski (p x) (q x)) :=
  (hp.fst.neg.mul hq.fst).add (hp.snd.inner hq.snd)

private theorem markMeasurable_mass {p : X → Four} (hp : Measurable p) :
    Measurable (fun x => invariantMass (p x)) :=
  Real.continuous_sqrt.measurable.comp (markMeasurable_minkowski hp hp).neg

private theorem markMeasurable_boost {p q : X → Four}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => boostTo (p x) (q x)) := by
  have hm := markMeasurable_mass hp
  have hi : Measurable (fun x => ⟪(p x).2, (q x).2⟫_ℝ) := hp.snd.inner hq.snd
  exact (((hp.fst.mul hq.fst).add hi).div hm).prodMk
    (hq.snd.add (((hq.fst.add (hi.div (hp.fst.add hm))).div hm).smul hp.snd))

private theorem markMeasurable_rest {p q : X → Four}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => rest (p x) (q x)) :=
  markMeasurable_boost (hp.fst.prodMk hp.snd.neg) hq

private theorem markMeasurable_direction {p : X → Space3} (hp : Measurable p) :
    Measurable (fun x => unitDirection (p x)) :=
  hp.norm.inv.smul hp

private theorem markMeasurable_TTproject {l : X → Space3} {T : X → Mat3}
    (hl : Measurable l) (hT : ∀ i j, Measurable (fun x => T x i j)) (i j : Axis) :
    Measurable (fun x => TTproject (l x) (T x) i j) := by
  have hP (i j : Axis) : Measurable (fun x => Project (l x) i j) :=
    measurable_const.sub (((markMeasurable_coord hl i).mul (markMeasurable_coord hl j)).div
      (hl.norm.pow_const 2))
  have hPT (i j : Axis) : Measurable (fun x => (Project (l x) * T x) i j) := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ => (hP i a).mul (hT a j)
  have hPTP : Measurable (fun x => (Project (l x) * T x * Project (l x)) i j) := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ => (hPT i a).mul (hP a j)
  have htrace : Measurable (fun x => (Project (l x) * T x).trace) :=
    Finset.measurable_sum _ fun a _ => hPT a a
  exact hPTP.sub ((htrace.div_const 2).mul (hP i j))

private theorem markMeasurable_Tsoft {p : X → Four} {l : X → Space3}
    (hp : Measurable p) (hl : Measurable l) (i j : Axis) :
    Measurable (fun x => Tsoft (p x) (l x) i j) := by
  have hden : Measurable (fun x => (p x).1 - ⟪(p x).2, l x⟫_ℝ) :=
    hp.fst.sub (hp.snd.inner hl)
  exact hden.inv.mul (markMeasurable_TTproject hl
    (fun a b => (markMeasurable_coord hp.snd a).mul (markMeasurable_coord hp.snd b)) i j)

private theorem markMeasurable_softSum (c : Constants)
    {p : X → Four} {n l : X → Space3}
    (hp : Measurable p) (hn : Measurable n) (hl : Measurable l) (i j : Axis) :
    Measurable (fun x => softSum c (p x) (n x) (l x) i j) := by
  have hm := markMeasurable_mass hp
  have hopp (a : Fin 2) : Measurable (fun x => opposite (invariantMass (p x)) (n x) a) := by
    fin_cases a
    · exact (hm.div_const 2).smul hn
    · exact (hm.neg.div_const 2).smul hn
  simp only [softSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun a _ =>
    markMeasurable_Tsoft (markMeasurable_boost hp (markMeasurable_null (hopp a))) hl i j)

private theorem markMeasurable_ratio (A : CollisionData) {t ρ : X → ℝ}
    (ht : Measurable t) (hρ : Measurable ρ) (ht₀ : ∀ x, 0 ≤ t x)
    (hzero : ∀ x, t x = 0 → ρ x = 0) :
    Measurable (fun x => A.ratio (t x) (ρ x)) := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  let R := U.piecewise (Function.uncurry A.ratio) (fun _ => A.ratio 0 0)
  have hR : Measurable R :=
    (A.windows.1 0).1.continuousOn.measurable_piecewise continuousOn_const
      (isOpen_Ioi.prod isOpen_univ).measurableSet
  have hEq : (fun x => A.ratio (t x) (ρ x)) = R ∘ (fun x => (t x, ρ x)) := by
    funext x
    by_cases hx : 0 < t x
    · simp [R, U, hx]
    · have hx₀ : t x = 0 := le_antisymm (le_of_not_gt hx) (ht₀ x)
      simp [R, U, hx₀, hzero x hx₀]
  rw [hEq]
  exact hR.comp (ht.prodMk hρ)

end Coordinates

local notation "MarkShells" => Shell 2 × Shell 3

/-- The original scalar-to-marked entry is measurable on all shell pairs. -/
theorem measurable_originalMark (A : CollisionData) (c : Constants) (a : Fin 3) (i j : Axis) :
    Measurable (fun z : MarkShells => originalMark A c z.1 z.2 a i j) := by
  let P := fun z : MarkShells => total z.1
  let m := fun z => invariantMass (P z)
  let t := fun z => m z / c.mass
  let k := fun z : MarkShells => z.2 a
  let l := fun z => unitDirection (k z)
  let n := fun z : MarkShells => unitDirection (rest (P z) (nullVec (z.1 0))).2
  let B := fun z => rest (P z) (P z - nullVec (k z))
  let n' := fun z : MarkShells => unitDirection (rest (B z) (rest (P z) (nullVec (z.2 (a + 1))))).2
  let b := fun z => ⟪n z, n' z⟫_ℝ
  let r := fun z => (1 - b z) / 2
  let d := fun z => r z * (1 - r z)
  let ρ := fun z => -minkowski (P z) (nullVec (k z)) / m z ^ 2
  have hP : Measurable P := markMeasurable_total measurable_fst
  have hm : Measurable m := markMeasurable_mass hP
  have ht : Measurable t := hm.div_const _
  have hk : Measurable k := (measurable_pi_apply a).comp measurable_snd
  have hN (i : Fin 2) : Measurable (fun z : MarkShells => nullVec (z.1 i)) :=
    markMeasurable_null ((measurable_pi_apply i).comp measurable_fst)
  have hn : Measurable n := markMeasurable_direction (markMeasurable_rest hP (hN 0)).snd
  have hB : Measurable B := markMeasurable_rest hP (hP.sub (markMeasurable_null hk))
  have hn' : Measurable n' := markMeasurable_direction (markMeasurable_rest hB
    (markMeasurable_rest hP (markMeasurable_null ((measurable_pi_apply (a + 1)).comp
      measurable_snd)))).snd
  have hb : Measurable b := hn.inner hn'
  have hr : Measurable r := (measurable_const.sub hb).div_const _
  have hd : Measurable d := hr.mul (measurable_const.sub hr)
  have hρ : Measurable ρ :=
    (markMeasurable_minkowski hP (markMeasurable_null hk)).neg.div (hm.pow_const 2)
  have hratio : Measurable (fun z => A.ratio (t z) (ρ z)) := by
    apply markMeasurable_ratio A ht hρ
    · exact fun z => div_nonneg (Real.sqrt_nonneg _) (planck_pos c).le
    · intro z hz
      have hm₀ : m z = 0 := (div_eq_zero_iff.mp hz).resolve_right (planck_pos c).ne'
      simp [ρ, hm₀]
  have hχ : Measurable A.χ := (A.smooth 0).continuous.measurable
  have hceiling : Measurable A.ceiling := (A.windows.1 0).2.continuous.measurable
  have hl : Measurable l := markMeasurable_direction hk
  have hdiff := (markMeasurable_softSum c hP hn hl i j).sub
    (markMeasurable_softSum c hP hn' hl i j)
  have htree : Measurable (fun z => (c.vertex * m z)^2 / 8 * ((d z)⁻¹ - 2 + d z)) :=
    (((measurable_const.mul hm).pow_const 2).div_const 8).mul ((hd.inv.sub_const 2).add hd)
  have hwindow : Measurable (fun z => A.χ ((1 - b z ^ 2) * (1 + |Real.log (t z)|))) :=
    hχ.comp ((measurable_const.sub (hb.pow_const 2)).mul
      (measurable_const.add (Real.measurable_log.comp ht).abs))
  exact ((((((hceiling.comp ht).mul hwindow).mul htree).mul hdiff).div hk.norm).mul hratio).div_const _

/-- The marked cutoff is measurable on all shell pairs. -/
theorem measurable_markedWindow (A : CollisionData) (c : Constants) (a : Fin 3) :
    Measurable (fun z : MarkShells => markedWindow A c z.1 z.2 a) := by
  let P := fun z : MarkShells => total z.1
  let m := fun z => invariantMass (P z)
  let w := fun z => c.vertex * m z
  let ρ := fun z : MarkShells => -minkowski (P z) (nullVec (z.2 a)) / m z ^ 2
  let n := fun z k => rest (P z) (nullVec k)
  let angle := fun z v u => A.χ ((1 + Real.log (1 / w z)) *
    (1 - ⟪unitDirection (n z v).2, unitDirection (n z u).2⟫_ℝ))
  let hard := fun z v => A.χ (12 * (n z v).1 / m z - 2)
  have hP : Measurable P := markMeasurable_total measurable_fst
  have hm : Measurable m := markMeasurable_mass hP
  have hw : Measurable w := measurable_const.mul hm
  have hp (i : Fin 2) : Measurable (fun z : MarkShells => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hq (j : Fin 3) : Measurable (fun z : MarkShells => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hρ : Measurable ρ :=
    (markMeasurable_minkowski hP (markMeasurable_null (hq a))).neg.div (hm.pow_const 2)
  have hN {k : MarkShells → Space3} (hk : Measurable k) : Measurable (fun z => n z (k z)) :=
    markMeasurable_rest hP (markMeasurable_null hk)
  have hχ : Measurable A.χ := (A.smooth 0).continuous.measurable
  have hangle {u v : MarkShells → Space3} (hv : Measurable v) (hu : Measurable u) :
      Measurable (fun z => angle z (v z) (u z)) := by
    have hlog : Measurable (fun z => Real.log (1 / w z)) :=
      Real.measurable_log.comp (measurable_const.div hw)
    have hinner : Measurable (fun z => ⟪unitDirection (n z (v z)).2, unitDirection (n z (u z)).2⟫_ℝ) :=
      (markMeasurable_direction (hN hv).snd).inner (markMeasurable_direction (hN hu).snd)
    exact hχ.comp ((measurable_const.add hlog).mul (measurable_const.sub hinner))
  have hhard {v : MarkShells → Space3} (hv : Measurable v) :
      Measurable (fun z => hard z (v z)) :=
    hχ.comp (((measurable_const.mul (hN hv).fst).div hm).sub_const 2)
  have hzeta : Measurable (fun z => A.zeta (w z / A.Rs)) :=
    measurable_const.sub (hχ.comp (measurable_const.mul (hw.div_const _)))
  have hin : Measurable (fun z : MarkShells =>
      ∏ i, hard z (z.1 i) * angle z (z.2 a) (z.1 i)) :=
    Finset.measurable_prod _ fun i _ => (hhard (hp i)).mul (hangle (hq a) (hp i))
  have hout : Measurable (fun z : MarkShells =>
      ∏ j ∈ Finset.univ.erase a,
        hard z (z.2 j) * angle z (z.2 a) (z.2 j) * ∏ i, angle z (z.1 i) (z.2 j)) :=
    Finset.measurable_prod _ fun j _ => ((hhard (hq j)).mul (hangle (hq a) (hq j))).mul
      (Finset.measurable_prod _ fun i _ => hangle (hp i) (hq j))
  exact (((hzeta.mul (hχ.comp (hρ.div (hw.pow_const 6)))).mul
    (hχ.comp ((hw.pow_const 4).div hρ))).mul hin).mul hout

/-- The original and additional marked terms are measurable for each spin entry. -/
theorem measurable_marked (A : CollisionData) (c : Constants) (full : Bool)
    (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : MarkShells => marked A c full z.1 z.2 i j) := by
  unfold marked
  refine Finset.measurable_sum _ fun a _ => ?_
  rcases j a with ⟨b, d⟩ | u
  · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · simp only [ite_eq_left h]
      exact Complex.continuous_ofReal.measurable.comp (measurable_originalMark A c a b d)
    · simp only [ite_eq_right h]
      cases full
      · exact measurable_const
      · exact ((Complex.continuous_ofReal.measurable.comp (measurable_markedWindow A c a)).mul
          (measurable_treeEntry c i j)).div_const _
  · exact measurable_const

end QG.Scalar.Scattering

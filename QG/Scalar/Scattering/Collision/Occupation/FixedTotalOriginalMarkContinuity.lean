import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkEnvelope

/-! Local continuity of the original mark where its projected soft terms are regular. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private continuousAt_boost_joint continuousAt_rest_joint continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

set_option maxHeartbeats 650000 in
private theorem continuousAt_softSum_component {X : Type*} [TopologicalSpace X] {x : X}
    (c : Constants) {P : X → Four} {n l : X → Space3}
    (hP : ContinuousAt P x) (hn : ContinuousAt n x) (hl : ContinuousAt l x)
    (hT : P x ∈ futureCone) (hl₀ : l x ≠ 0) (i j : Axis)
    (hgap : ∀ k : Fin 2,
      let p := boostTo (P x) (nullVec (opposite (invariantMass (P x)) (n x) k))
      p.1 - ⟪p.2, l x⟫_ℝ ≠ 0) :
    ContinuousAt (fun y => softSum c (P y) (n y) (l y) i j) x := by
  let p (k : Fin 2) (y : X) := boostTo (P y) (nullVec (opposite (invariantMass (P y)) (n y) k))
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hc (k) : ContinuousAt (p k) x := by
    have ho : ContinuousAt (fun y => opposite (invariantMass (P y)) (n y) k) x := by
      fin_cases k
      · exact ((hm.continuousAt.comp hP).div_const 2).smul hn
      · exact (((hm.continuousAt.comp hP).neg).div_const 2).smul hn
    exact (continuousAt_boost_joint hT _).comp_of_eq (hP.prodMk (hnull.continuousAt.comp ho)) rfl
  have hs (k) : ContinuousAt (fun y => Tsoft (p k y) (l y) i j) x := by
    have hinv := (((hc k).fst.sub ((hc k).snd.inner hl))).inv₀ (hgap k)
    have hcoord (i : Axis) : Continuous (fun v : Space3 => v i) := by fun_prop
    have hnorm : ‖l x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hl₀)
    have hPr (i j : Axis) : ContinuousAt (fun y => Project (l y) i j) x := by
      simp only [Project, Matrix.of_apply]
      exact continuousAt_const.sub ((((hcoord i).continuousAt.comp hl).mul
        ((hcoord j).continuousAt.comp hl)).div ((continuous_norm.continuousAt.comp hl).pow 2) hnorm)
    let M (y : X) := Matrix.of fun i j => (p k y).2 i * (p k y).2 j
    have hM (i j : Axis) : ContinuousAt (fun y => M y i j) x :=
      ((hcoord i).continuousAt.comp (hc k).snd).mul ((hcoord j).continuousAt.comp (hc k).snd)
    have hPM (i j : Axis) :
        ContinuousAt (fun y => (Project (l y) * M y) i j) x := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun d _ => (hPr i d).mul (hM d j)
    have hproj : ContinuousAt (fun y => TTproject (l y) (M y) i j) x := by
      simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hprod : ContinuousAt (fun y => (Project (l y) * M y * Project (l y)) i j) x := by
        simp only [Matrix.mul_apply]
        exact tendsto_finsetSum _ fun d _ => (hPM i d).mul (hPr d j)
      have htrace : ContinuousAt (fun y => (Project (l y) * M y).trace) x := by
        simp only [Matrix.trace, Matrix.diag]
        exact tendsto_finsetSum _ fun d _ => hPM d d
      exact hprod.sub ((htrace.div_const 2).mul (hPr i j))
    exact hinv.mul hproj
  simp only [softSum, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact continuousAt_const.mul ((hs 0).add (hs 1))

/-- Local continuity on the physical chart at nonzero nominal soft gaps.
The separate hard-angle denominator is covered by the reference angular cutoff. -/
theorem continuousAt_originalMark_of_softGaps {X : Type*} [TopologicalSpace X] {x : X}
    (A : CollisionData) (c : Constants) (p : X → Shell 2) (q : X → Shell 3)
    (hp : ContinuousAt p x) (hq : ContinuousAt q x) (a : Fin 3) (i j : Axis)
    (hT : total (p x) ∈ futureCone) (hR : total (p x) - nullVec (q x a) ∈ futureCone)
    (hp0 : p x 0 ≠ 0) (hq0 : q x a ≠ 0) (hq1 : q x (a+1) ≠ 0)
    (hgap :
      let T := total (p x)
      let l := unitDirection (q x a)
      let B := rest T (T - nullVec (q x a))
      let n := unitDirection (rest T (nullVec (p x 0))).2
      let n' := unitDirection (rest B (rest T (nullVec (q x (a+1))))).2
      ∀ (u : Space3), (u = n ∨ u = n') → ∀ k : Fin 2,
        let v := boostTo T (nullVec (opposite (invariantMass T) u k))
        v.1 - ⟪v.2, l⟫_ℝ ≠ 0) :
    ContinuousAt (fun y => originalMark A c (p y) (q y) a i j) x := by
  let T (y : X) := total (p y)
  let m (y : X) := invariantMass (T y)
  let t (y : X) := m y / c.mass
  let k (y : X) := q y a
  let B (y : X) := rest (T y) (T y - nullVec (k y))
  let l (y : X) := unitDirection (k y)
  let n (y : X) := unitDirection (rest (T y) (nullVec (p y 0))).2
  let n' (y : X) := unitDirection (rest (B y) (rest (T y) (nullVec (q y (a+1))))).2
  let b (y : X) := ⟪n y, n' y⟫_ℝ
  let d (y : X) := ((1-b y)/2) * (1-(1-b y)/2)
  let ρ (y : X) := -minkowski (T y) (nullVec (k y)) / (m y)^2
  have hTc : ContinuousAt T x :=
    (show Continuous (total (n := 2)) by unfold total nullVec; fun_prop).continuousAt.comp hp
  have hm := invariantMass_pos_of_future _ hT
  have hz : 0 < t x := div_pos hm (planck_pos c)
  have hk : ContinuousAt k x := (continuous_apply a).continuousAt.comp hq
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hmc : ContinuousAt m x :=
    (show Continuous invariantMass by unfold invariantMass minkowski; fun_prop).continuousAt.comp hTc
  have htc : ContinuousAt t x := hmc.div_const _
  have hl : ContinuousAt l x := (continuousAt_unitDirection_of_ne_zero hq0).comp_of_eq hk rfl
  let L := inverseBoost (pairBoost (T x) hT)
  have hBx : B x ∈ futureCone := lorentz_mem_futureCone L hR
  have hBc : ContinuousAt B x := (continuousAt_rest_joint hT _).comp_of_eq
    (hTc.prodMk (hTc.sub (hnull.continuousAt.comp hk))) rfl
  have hnconv {f : X → Space3} (hf : ContinuousAt f x) :
      ContinuousAt (fun y => rest (T y) (nullVec (f y))) x :=
    (continuousAt_rest_joint hT _).comp_of_eq (hTc.prodMk (hnull.continuousAt.comp hf)) rfl
  have hnz {v : Space3} (hv : v ≠ 0) : (rest (T x) (nullVec v)).2 ≠ 0 := by
    change momentumMap L v ≠ 0
    intro he
    rw [← momentumMap_zero L] at he
    exact hv (momentumMap_injective L he)
  have hn : ContinuousAt n x := by
    exact (continuousAt_unitDirection_of_ne_zero (hnz hp0)).comp_of_eq
      (hnconv ((continuous_apply 0).continuousAt.comp hp)).snd rfl
  have hn' : ContinuousAt n' x := by
    let R := inverseBoost (pairBoost (B x) hBx)
    have hrest := hnconv ((continuous_apply (a+1 : Fin 3)).continuousAt.comp hq)
    have hdouble := (continuousAt_rest_joint hBx (rest (T x) (nullVec (q x (a+1))))).comp_of_eq
      (hBc.prodMk hrest) rfl
    have hnonzero : (rest (B x) (rest (T x) (nullVec (q x (a+1))))).2 ≠ 0 := by
      change (R.L (L.L (nullVec (q x (a+1))))).2 ≠ 0
      rw [momentum_null L]
      change momentumMap R (momentumMap L (q x (a+1))) ≠ 0
      intro he
      rw [← momentumMap_zero R] at he
      exact hnz hq1 (momentumMap_injective R he)
    exact (continuousAt_unitDirection_of_ne_zero hnonzero).comp_of_eq hdouble.snd rfl
  have hb : ContinuousAt b x := hn.inner hn'
  have hℓ : ContinuousAt (fun y => 1 + |Real.log (t y)|) x :=
    continuousAt_const.add (htc.log hz.ne').abs
  have harg : ContinuousAt (fun y => (1-b y^2) * (1+|Real.log (t y)|)) x :=
    (continuousAt_const.sub (hb.pow 2)).mul hℓ
  have hχ : ContinuousAt (fun y => A.χ ((1-b y^2) * (1+|Real.log (t y)|))) x :=
    (A.smooth 0).continuous.continuousAt.comp harg
  by_cases hd : d x = 0
  · have hbzero : 1-b x^2 = 0 := by
      have he : d x = (1-b x^2)/4 := by unfold d; ring
      linarith
    have hargx : (1-b x^2) * (1+|Real.log (t x)|) = 0 := by simp only [hbzero, zero_mul]
    have hcut : ∀ᶠ y in 𝓝 x, (1-b y^2) * (1+|Real.log (t y)|) < 1 := by
      exact harg.eventually (show ∀ᶠ v : ℝ in 𝓝 ((1-b x^2) * (1+|Real.log (t x)|)), v < 1 by
        rw [hargx]
        exact Iio_mem_nhds zero_lt_one)
    have he (y : X) (hy : (1-b y^2) * (1+|Real.log (t y)|) ≤ 1) :
        originalMark A c (p y) (q y) a i j = 0 := by
      unfold originalMark
      dsimp only
      rw [show A.χ ((1-b y^2) * (1+|Real.log (t y)|)) = 0 from A.step.2.1 _ hy]
      simp only [mul_zero, zero_mul, zero_div]
    exact (continuousAt_const (y := (0 : ℝ))).congr (hcut.mono fun y hy => (he y hy.le).symm)
  have hρ : ContinuousAt ρ x := by
    have hmi : Continuous (fun z : Four × Four => minkowski z.1 z.2) := by unfold minkowski; fun_prop
    exact (hmi.continuousAt.comp (hTc.prodMk (hnull.continuousAt.comp hk))).neg.div
      (hmc.pow 2) (pow_ne_zero _ hm.ne')
  have hratio : ContinuousAt (fun y => A.ratio (t y) (ρ y)) x := by
    have hs : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    exact ((A.windows.1 0).1.continuousOn.continuousAt
      (hs.mem_nhds (show (t x, ρ x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨hz, mem_univ _⟩))).comp_of_eq (htc.prodMk hρ) rfl
  have hceil : ContinuousAt (fun y => A.ceiling (t y)) x :=
    (A.windows.1 0).2.continuous.continuousAt.comp htc
  have hr : ContinuousAt (fun y => (1-b y)/2) x := (continuousAt_const.sub hb).div_const 2
  have hdc : ContinuousAt d x := hr.mul (continuousAt_const.sub hr)
  have htree : ContinuousAt (fun y => (c.vertex * m y)^2 / 8 * ( (d y)⁻¹ - 2 + d y)) x :=
    (((continuousAt_const.mul hmc).pow 2).div_const 8).mul
    (((hdc.inv₀ hd).sub continuousAt_const).add hdc)
  have hl₀ : l x ≠ 0 := by
    have h := norm_unitDirection_eq_one hq0
    change ‖l x‖ = 1 at h
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hsoft := (continuousAt_softSum_component c hTc hn hl hT hl₀ i j (hgap _ (Or.inl rfl))).sub
    (continuousAt_softSum_component c hTc hn' hl hT hl₀ i j (hgap _ (Or.inr rfl)))
  simp only [originalMark, Matrix.sub_apply]
  exact (((((hceil.mul hχ).mul htree).mul hsoft).div
    (continuous_norm.continuousAt.comp hk) (norm_ne_zero_iff.mpr hq0)).mul hratio).div_const _

end QG.Scalar.Scattering

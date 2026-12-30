import QG.Scalar.Geometry.Flow.ReadingMixedBound
import QG.Scalar.Geometry.Flow.ReadingExtend

/-! Signed Duhamel and real bilinearity of the smooth reading. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1900000

variable {c : Constants} {F : EinsteinFlow c}

private theorem tangent_coordinates_linear {K T t : ℝ} {x u v z : Amp}
    (I : F.TangentInterval K x T) (ht : |t| < T) (α : ℝ)
    (hu : SmoothEnergy u) (hv : SmoothEnergy v) (hz : SmoothEnergy z)
    (he : coordinates 0 z = α • coordinates 0 u + coordinates 0 v) (m : ℕ) :
    coordinates m (F.tangent x z t) =
      α • coordinates m (F.tangent x u t) + coordinates m (F.tangent x v t) := by
  have hs : SmoothEnergy (α • u + v) := fun j => x_add (x_smul α (hu j)) (hv j)
  have he' : z =ᵐ[volume] α • u + v := SmallBranch.ae_eq_of_coordinates_eq (hz 0) (hs 0) (by
    rw [coordinates_add (x_smul α (hu 0)) (hv 0), coordinates_smul α (hu 0)]
    exact he)
  have hdiff := I.unique ht.le (F.gradient.tangent_mono (I.equation z hz) ht.le)
    (F.gradient.tangent_mono (I.equation _ hs) ht.le)
    ((I.initial z hz).trans (he'.trans (I.initial _ hs).symm)) t le_rfl
  have hut := (I.equation u hu t ht.le).1 m
  have hvt := (I.equation v hv t ht.le).1 m
  rw [SmallBranch.coordinates_congr ((I.equation z hz t ht.le).1 m)
    (x_add (x_smul α hut) hvt) (hdiff.trans (I.linear ht hu hv α)),
    coordinates_add (x_smul α hut) hvt, coordinates_smul α hut]

private theorem tangent_coordinates_comb {K T t : ℝ} {x u v : Amp}
    (I : F.TangentInterval K x T) (ht : |t| < T) (α : ℝ)
    (hu : SmoothEnergy u) (hv : SmoothEnergy v) (m : ℕ) :
    coordinates m (F.tangent x (α • u + v) t) =
      α • coordinates m (F.tangent x u t) + coordinates m (F.tangent x v t) :=
  tangent_coordinates_linear I ht α hu hv (fun j => x_add (x_smul α (hu j)) (hv j))
    (by rw [coordinates_add (x_smul α (hu 0)) (hv 0), coordinates_smul α (hu 0)]) m

private theorem mixed_value_linear {ε K t : ℝ} {x : Amp} (α : ℝ)
    (W : F.TangentWindow ε K)
    (hI : ∀ s ∈ uIcc 0 t, F.TangentInterval K (F.flow x s) (F.time / ε) ∧
      |t-s| < F.time / ε)
    (hc : ∀ m, ContinuousOn (coordinates m ∘ F.flow x) (uIcc 0 t))
    (hbase : ∀ s ∈ uIcc 0 t, SmoothEnergy (F.flow x s) ∧ xNorm 6 (F.flow x s) ≤ ε)
    {a₁ w₁ a₂ w₂ a₃ w₃ : Amp} (R₁ : F.ReadingMixed x a₁ w₁ t)
    (R₂ : F.ReadingMixed x a₂ w₂ t) (R₃ : F.ReadingMixed x a₃ w₃ t)
    (hR : ∀ s ∈ uIcc 0 t, coordinates 0 (R₃.source s) =
      α • coordinates 0 (R₁.source s) + coordinates 0 (R₂.source s)) :
    coordinates 0 R₃.value = α • coordinates 0 R₁.value + coordinates 0 R₂.value := by
  let pass (b : ℝ → Amp) (s : ℝ) :=
    coordinates 0 (F.tangent (F.flow x s) (b s) (t-s))
  have hcont {b : ℝ → Amp} (hb : ∀ s ∈ uIcc 0 t, SmoothEnergy (b s))
      (hbc : ∀ m, ContinuousOn (coordinates m ∘ b) (uIcc 0 t)) :
      ContinuousOn (pass b) (uIcc 0 t) :=
    W.continuous (x := F.flow x) (v := b) (t := fun s => t - s)
      ⟨W.positive, le_rfl⟩ isCompact_uIcc
      (fun s hs => ⟨(hbase s hs).1, hb s hs, (hbase s hs).2, (hI s hs).2.le⟩)
      hc hbc (continuous_const.sub continuous_id).continuousOn 0
  have hpass : EqOn (pass R₃.source) (fun s => α • pass R₁.source s + pass R₂.source s)
      (uIcc 0 t) := fun s hs =>
    tangent_coordinates_linear (hI s hs).1 (hI s hs).2 α
      (R₁.source_smooth s hs) (R₂.source_smooth s hs) (R₃.source_smooth s hs) (hR s hs) 0
  rw [R₃.integral, R₁.integral, R₂.integral]
  change (∫ s in (0:ℝ)..t, pass R₃.source s) =
    α • (∫ s in (0:ℝ)..t, pass R₁.source s) + ∫ s in (0:ℝ)..t, pass R₂.source s
  have hi : IntervalIntegrable (fun s => α • pass R₁.source s) volume 0 t :=
    ((hcont R₁.source_smooth R₁.source_continuous).const_smul α).intervalIntegrable
  rw [intervalIntegral.integral_congr hpass, intervalIntegral.integral_add hi
    (hcont R₂.source_smooth R₂.source_continuous).intervalIntegrable,
    intervalIntegral.integral_smul]

private def linearOfCombination {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A → B)
    (h : ∀ (α : ℝ) u v, f (α • u + v) = α • f u + f v) : A →ₗ[ℝ] B where
  toFun := f
  map_add' u v := by simpa only [one_smul] using h 1 u v
  map_smul' α u := by
    have hzero : f 0 = 0 := by
      have he : f 0 = f 0 + f 0 := by simpa only [one_smul, add_zero] using h 1 0 0
      exact add_left_cancel (by simpa only [add_zero] using he.symm : f 0 + f 0 = f 0 + 0)
    simpa only [add_zero, hzero, RingHom.id_apply] using h α u 0

/-- The scalar reading of every actual mixed energy derivative is represented
by one bounded bilinear map on the canonical order-six coordinates. -/
theorem reading_second_extension (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
    ∀ {δ : ℝ}, δ ∈ Ioc 0 d → ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ {x : Amp} {t : ℝ}, SmoothEnergy x → xNorm 6 x ≤ δ → |t| ≤ τ / δ →
        ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
          ∀ {a w : Amp}, SmoothEnergy a → SmoothEnergy w →
            ∃ u : Amp, SmoothEnergy u ∧
              HasDerivAt (fun h : ℝ => deriv
                (fun k : ℝ => coordinates 0 (F.flow (x + h • a + k • w) t)) 0)
                (coordinates 0 u) 0 ∧
              ell c b u = L (coordinates 6 a) (coordinates 6 w) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, H⟩ := F.reading_mixed_bound
  refine ⟨d, hd, hdF, τ, hτ, hτF, ?_⟩
  intro δ hδ
  obtain ⟨C, hC, ε, K, W, H'⟩ := H hδ
  let D := Real.sqrt (Fintype.card Component)
  refine ⟨fun b => C b * D ^ 2 * ‖projectToFree‖ ^ 2,
    fun b => mul_nonneg (mul_nonneg (hC b) (sq_nonneg _)) (sq_nonneg _), ?_⟩
  intro x t hx hb ht b hbA
  obtain ⟨I, htε, hI, hc, hbase, hmixed⟩ := H' hx hb ht
  have hm (a w : smoothEnergies) := hmixed a.property w.property
  choose R hR using hm
  let f (a w : smoothEnergies) := annularPhase c b (coordinates 0 (R a w).value)
  have hts (s : ℝ) (hs : s ∈ uIcc 0 t) : |s| < F.time / ε :=
    (abs_le.mpr (ordConnected_Icc.uIcc_subset
      (abs_le.mp (abs_zero.le.trans (abs_nonneg t))) (abs_le.mp le_rfl) hs)).trans_lt htε
  have hLeft (α : ℝ) (a a' w : smoothEnergies) :
      f (α • a + a') w = α • f a w + f a' w := by
    dsimp only [f]
    rw [mixed_value_linear α W hI hc hbase (R a w) (R a' w) (R (α • a + a') w) ?_,
      map_add, map_smul]
    intro s hs
    rw [(R (α • a + a') w).source_coordinates s hs, (R a w).source_coordinates s hs,
      (R a' w).source_coordinates s hs]
    change F.gradient.orderZeroForcing _ (coordinates 3 (F.tangent x (α • (a : Amp) + a') s)) _ = _
    rw [tangent_coordinates_comb I (hts s hs) α a.property a'.property 3,
      map_add, map_smul, add_apply, smul_apply]
  have hRight (α : ℝ) (a w w' : smoothEnergies) :
      f a (α • w + w') = α • f a w + f a w' := by
    dsimp only [f]
    rw [mixed_value_linear α W hI hc hbase (R a w) (R a w') (R a (α • w + w')) ?_,
      map_add, map_smul]
    intro s hs
    rw [(R a (α • w + w')).source_coordinates s hs, (R a w).source_coordinates s hs,
      (R a w').source_coordinates s hs]
    change F.gradient.orderZeroForcing _ _ (coordinates 3 (F.tangent x (α • (w : Amp) + w') s)) = _
    rw [tangent_coordinates_comb I (hts s hs) α w.property w'.property 3, map_add, map_smul]
  let T : smoothEnergies →ₗ[ℝ] smoothEnergies →ₗ[ℝ] ℝ :=
    linearOfCombination (fun a => linearOfCombination (f a) (fun α w w' => hRight α a w w'))
      (fun α a a' => LinearMap.ext (hLeft α a a'))
  have hT (a w : smoothEnergies) : ‖T a w‖ ≤ C b * xNorm 6 a * xNorm 6 w := by
    change ‖annularPhase c b (coordinates 0 (R a w).value)‖ ≤ _
    rw [annularPhase_coordinates c hbA ((R a w).value_smooth 0), Real.norm_eq_abs]
    exact hR a w b hbA
  obtain ⟨L, hL, hLe⟩ := extend_smooth_reading T (hC b) hT
  refine ⟨L, hL, ?_⟩
  intro a w ha hw
  let A : smoothEnergies := ⟨a, ha⟩
  let B : smoothEnergies := ⟨w, hw⟩
  let Q := R A B
  refine ⟨Q.value, Q.value_smooth, Q.derivative, ?_⟩
  rw [← annularPhase_coordinates c hbA (Q.value_smooth 0)]
  exact (hLe A B).symm

end QG.Scalar.Geometry.EinsteinFlow

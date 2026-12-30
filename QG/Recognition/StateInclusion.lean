import QG.Recognition.Instruments
import QG.Recognition.Blocks
import QG.Recognition.TraceDistance

/-! Trace comparison with general into-isometries. Push the entire density
presentation and its off-diagonal blocks through a second isometry. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K L : Hilbert} {R ι : Type} {l : Filter ι}

theorem includeTwice (V : Iso K L) (J : Iso H K) (T : Op H) :
    includeOp (V.comp J) T = includeOp V (includeOp J T) := by
  have hc : (V.comp J).toContinuousLinearMap = V.toContinuousLinearMap.comp J.toContinuousLinearMap :=
    rfl
  rw [includeOp, includeOp, includeOp, hc, ContinuousLinearMap.adjoint_comp]
  rfl

theorem includedTwice {V : Iso K L} {J : Iso H K} {ρ : Density (Idle H R)}
    {τ : Density (Idle K R)} {σ : Density (Idle L R)}
    (h : Included J ρ τ) (h' : Included V τ σ) : Included (V.comp J) ρ σ := by
  have hc : (V.comp J).toContinuousLinearMap = V.toContinuousLinearMap.comp J.toContinuousLinearMap :=
    rfl
  intro i j B
  rw [h', h, hc, ContinuousLinearMap.adjoint_comp]
  rfl

theorem pushReading (V : Iso H K) (ρ : Density (Idle H R)) (T : Idle K R →L[ℂ] Idle K R) :
    let W := amplify R V.toContinuousLinearMap
    (includeDensity V ρ).read T = ρ.read (W.adjoint.comp (T.comp W)) := by
  intro W
  exact tsum_congr fun n => (ContinuousLinearMap.adjoint_inner_right W _ (T (W (ρ.vec n)))).symm

theorem pushError (V : Iso H K) (ρ σ : Density (Idle H R)) (T : Idle K R →L[ℂ] Idle K R)
    (ht : ‖T‖ ≤ 1) :
    ‖(includeDensity V ρ).read T - (includeDensity V σ).read T‖ ≤ predual ρ σ := by
  let W := amplify R V.toContinuousLinearMap
  have hw : ‖W‖ ≤ 1 := (amplifyBound _ _).trans V.norm_toContinuousLinearMap_le
  have hk : ‖W.adjoint.comp (T.comp W)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hw)
  rw [pushReading, pushReading]
  simpa only [one_mul] using predualBound ρ σ zero_lt_one hk

theorem pushPredual (V : Iso H H) (ρ σ : Density (Idle H R)) :
    predual (includeDensity V ρ) σ ≤ predual ρ σ + predual (includeDensity V σ) σ := by
  refine csSup_le (Set.nonempty_of_mem (zeroReading _ _)) ?_
  rintro _ ⟨T, _, ht, rfl⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((includeDensity V σ).read T) _).trans
    (add_le_add (pushError V ρ σ T ht)
      (le_csSup (unitBound _ _) ⟨T, Set.mem_univ _, ht, rfl⟩))

theorem pushedLimit {V : ι → Iso H H} (hv : ∀ x, Tendsto (fun i => V i x) l (𝓝 x))
    {τ : ι → Density (Idle H R)} {σ : Density (Idle H R)}
    (ht : Tendsto (fun i => predual (τ i) σ) l (𝓝 0)) :
    Tendsto (fun i => predual (includeDensity (V i) (τ i)) σ) l (𝓝 0) := by
  have hs : Tendsto (fun i => predual (includeDensity (V i) σ) σ) l (𝓝 0) := by
    apply squareLimit
    · intro n
      have he : amplify R (1 : Op H) (σ.vec n) = σ.vec n := lp.ext (funext fun _ => rfl)
      have ha := amplifyLimits (V := (1 : Op H)) (fun i => (V i).norm_toContinuousLinearMap_le) hv
        (σ.vec n)
      rw [he] at ha
      exact ha
    · apply Eventually.of_forall
      intro i n
      refine idleBound (v := σ.vec n) zero_le_two (fun j => ?_)
      change ‖V i (σ.vec n j)‖ ≤ _
      rw [LinearIsometry.norm_map]
      exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  exact squeeze_zero (fun _ => predualPos _ _) (fun i => pushPredual (V i) (τ i) σ)
    (by simpa only [add_zero] using ht.add hs)

theorem includedReading {J : Iso H K} {ρ : Density (Idle H R)} {σ : Density (Idle K R)}
    (h : Included J ρ σ) (T : Op H) :
    σ.read (amplify R (includeOp J T)) = ρ.read (amplify R T) := by
  have he : (J.toContinuousLinearMap.adjoint.comp (includeOp J T)).comp
      J.toContinuousLinearMap = T := by
    ext x
    change J.toContinuousLinearMap.adjoint (includeOp J T (J x)) = T x
    rw [includeApply, adjointIso]
  rw [← (sumBlocks σ _).tsum_eq, ← (sumBlocks ρ _).tsum_eq]
  exact tsum_congr fun j => by rw [h, he]

end QG.Recognition

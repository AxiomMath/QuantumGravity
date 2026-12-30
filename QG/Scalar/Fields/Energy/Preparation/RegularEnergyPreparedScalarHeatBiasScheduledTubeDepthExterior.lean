import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeExterior

/-! The strict exterior exclusion for the finite probe bank at one depth. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativePlaneLocality
open QG.Scalar.Integration (ScheduleInputs)

open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates

set_option maxHeartbeats 1300000

/-- The exterior budget of a template pays both support endpoints, the
radial mesh error and the strict cutoff gap of the same probe bank. -/
theorem regularHeatScheduledTube_template_exterior_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s₀ : Schedule} {j₀ : ℕ} (T : Stage s₀ j₀) :
    ∃ W ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      (hCount : S.count = T.count),
      (∀ q, S.probe q = T.probe (Fin.cast hCount q)) → S.edge = T.edge →
      1 ≤ s.m j → W ≤ s.band j → W ≤ r j →
      (∀ z : Amp, Amplitude z →
        scalar (S.project z) = scalar (nativeRadialPhysicalProject s j z)) →
      ReferenceActivationCost a s 10 j (2 * s.band j) →
      ∀ {R : ℝ}, active R j → ∀ (i : Bool) {z : Amp}, Amplitude z →
      ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => z k sc - native R j (referencePath a i t) k sc) 2 volume ≤ 1 / s.band j →
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        probePower S.probe (S.project (DS.translate y z)) ≤ S.edge / 2 := by
  classical
  choose V hV lo hi hlo hMesh using fun q =>
    regularHeatScheduledTube_probe_native_mesh_price (T.probes q).1 (T.radial q)
  choose D hD hRead using fun q =>
    regularHeatScheduledTube_probe_exterior_of_mesh_price a (T.probes q).1 (T.probes q).2 (hV q)
  let A q := D q + normAmp (T.probe q)
  let E := (T.count : ℝ) * (∑ q, A q)^2
  let L := ∑ q, max 0 (max (lo q)⁻¹ (hi q))
  let W := L + 2 * E / T.edge
  have hA q : 0 ≤ A q := add_nonneg (hD q) (Real.sqrt_nonneg _)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hW : 0 ≤ W := add_nonneg hL (div_nonneg (mul_nonneg (by norm_num) hE) T.edgePositive.le)
  refine ⟨W, hW, ?_⟩
  intro s j S hc hp he hm hBand hR hProj hRef R hActive i z hz t ht hErr y hy
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hEndpoints q : (lo q)⁻¹ ≤ W ∧ hi q ≤ W := by
    have hq : max 0 (max (lo q)⁻¹ (hi q)) ≤ L :=
      Finset.single_le_sum (f := fun l => max 0 (max (lo l)⁻¹ (hi l)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ q)
    have hLW : L ≤ W := le_add_of_nonneg_right (div_nonneg (by positivity) T.edgePositive.le)
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (hq.trans hLW)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (hq.trans hLW))⟩
  have hEach (q : Fin S.count) :
      ‖pairAmp (S.probe q) (scalar (S.project (DS.translate y z)))‖ ≤ (∑ l, A l) / b := by
    let l := Fin.cast hc q
    have hP := hp q
    have hProj' (k : Space3) :
        S.project (T.probe l) k sc = nativeRadialPhysicalProject s j (T.probe l) k sc :=
      congrFun (congrFun (hProj _ (T.probes l).1.1) k) sc
    have hMesh' : lpNorm (fun k => S.project (T.probe l) k sc - (T.probe l) k sc) 2 volume ≤
        V l / b ^ (31 : ℕ) := by
      simpa only [hProj'] using hMesh l s j ((hEndpoints l).2.trans hBand) ((hEndpoints l).1.trans hR) hm
    rw [hP]
    calc
      _ ≤ D l / b + normAmp (T.probe l) * (1 / b) :=
        (hRead l S q hP hMesh' hRef hActive i t ht hz y hy).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hErr
            (show 0 ≤ normAmp (T.probe l) from Real.sqrt_nonneg _)) _)
      _ = A l / b := by dsimp only [A]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun q _ => hA q) (Finset.mem_univ l)) hb₀.le
  calc
    _ ≤ ∑ _q : Fin S.count, ((∑ l, A l) / b) ^ (2 : ℕ) :=
      Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hEach q) 2
    _ = E / b ^ (2 : ℕ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc, E, div_pow, mul_div_assoc]
    _ ≤ S.edge / 2 := by
      have hW' : 2 * E / T.edge ≤ b ^ (2 : ℕ) :=
        ((le_add_of_nonneg_left hL).trans hBand).trans (le_self_pow₀ hb (by decide))
      have hEE := (div_le_iff₀ T.edgePositive).mp hW'
      rw [he]
      apply (div_le_iff₀ (pow_pos hb₀ _)).mpr
      linarith only [hEE]

end QG.Scalar.Fields

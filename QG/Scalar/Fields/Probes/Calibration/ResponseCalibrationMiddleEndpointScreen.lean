import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleSplit
import QG.Scalar.Fields.Occupation.TripleSymmetry
import QG.Scalar.Scattering.Radial.RadialSpectator

/-! The common-spectator pairing inherits each ordered active screen. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private section_mem_ae from QG.Boson.TripleBound
open private screen_integral from QG.Scalar.Fields.Occupation.TripleSymmetry
open private append_update_left from QG.Scalar.Scattering.Radial.RadialSpectator
open private middleEndpointKernel middleEndpointKernel_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleKernelLimit

private theorem middle_raw_screen {d m : ℕ} {u : Sector (d + m)}
    (hu : SymmetricSector u) :
    ∀ᵐ q : Shell d ∂volume, ∀ᵐ a ∂dm m, ∀ p : Spins d, ∀ j : Fin d,
      Screen (q j) (fun b => raw u (q, Function.update p j b) a) := by
  have h := ((join_preserving d m).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (d + m))))
      (ν := (Measure.count : Measure (Spins (d + m))))).ae hu.2.2))
  have hs : ∀ᵐ z : Modes d × Modes m ∂(dm d).prod (dm m),
      ∀ p : Spins d, ∀ j : Fin d,
        Screen (z.1.1 j) (fun b => raw u (z.1.1, Function.update p j b) z.2) := by
    filter_upwards [h] with z hz p j
    have hp := hz (Fin.append p z.2.2) (Fin.castAdd m j)
    have hscale := screen_smul
      (Real.sqrt (((d + m).factorial : ℝ) / m.factorial) : ℂ) hp
    change Screen _ (fun b => (Real.sqrt (((d + m).factorial : ℝ) / m.factorial) : ℂ) *
      u _ (Function.update (Fin.append p z.2.2) (Fin.castAdd m j) b)) at hscale
    simpa only [raw, Function.uncurry_def, Removal.join, Fin.append_left, append_update_left,
      Pi.smul_apply, smul_eq_mul] using hscale
  have hq := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hs)
  filter_upwards [hq] with q hq
  exact (Measure.ae_count_iff.mp hq) (fun _ => sc)

private theorem middle_raw_rows {d m : ℕ} {u : Sector (d + m)}
    (hu : SymmetricSector u) :
    ∀ᵐ q : Shell d ∂volume, ∀ p : Spins d, MemLp (fun a => raw u (q, p) a) 2 (dm m) := by
  have h := Measure.ae_ae_of_ae_prod (section_mem_ae (count_raw_memLp hu))
  exact h.mono fun _ hq => Measure.ae_count_iff.mp hq

private theorem middle_screen_conj {k : Space3} {f : Fibre} (hf : Screen k f) :
    Screen k (fun a => conj (f a)) := by
  refine ⟨fun i j => congrArg conj (hf.1 i j), ?_, fun j => ?_⟩
  · simpa only [map_sum, map_zero] using congrArg conj hf.2.1
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using congrArg conj (hf.2.2 j)

private theorem middle_join_preserving (l k : ℕ) :
    MeasurePreserving (joinEquiv l k) ((dm l).prod (dm k)) (dm (l + k)) := by
  simpa only [funext (joinEquiv_apply (d := l) (n := k)), Function.uncurry_def] using
    join_preserving l k

private def middle_shellJoin (l k : ℕ) : (Shell l × Shell k) ≃ᵐ Shell (l + k) where
  toEquiv := Fin.appendEquiv l k
  measurable_toFun := (fin_append_volume_preserving (V := Space3) l k).measurable
  measurable_invFun :=
    (Measurable.of_eval fun j => measurable_pi_apply (Fin.castAdd k j)).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (Fin.natAdd l j))

private theorem middle_shellJoin_preserving (l k : ℕ) :
    MeasurePreserving (middle_shellJoin l k) ((volume : Measure (Shell l)).prod volume) volume :=
  fin_append_volume_preserving l k

private theorem middle_join_symm {l k : ℕ} (q : Shell (l + k)) (p : Spins (l + k)) :
    (joinEquiv l k).symm (q, p) =
      ((q ∘ Fin.castAdd k, p ∘ Fin.castAdd k), (q ∘ Fin.natAdd l, p ∘ Fin.natAdd l)) := by
  apply (joinEquiv l k).injective
  rw [MeasurableEquiv.apply_symm_apply, joinEquiv_apply]
  exact Prod.ext ((Fin.appendEquiv l k).apply_symm_apply q).symm
    ((Fin.appendEquiv l k).apply_symm_apply p).symm

private def middle_joinedEndpoint {l k m : ℕ}
    (u : Sector (l + m)) (v : Sector (k + m)) : Sector (l + k) :=
  fun q p => middleEndpointKernel (dm m) (fun z => raw u z.1 z.2) (fun z => raw v z.1 z.2)
    ((joinEquiv l k).symm (q, p))

private theorem middle_joinedEndpoint_apply {l k m : ℕ}
    (u : Sector (l + m)) (v : Sector (k + m)) (q : Shell (l + k)) (p : Spins (l + k)) :
    middle_joinedEndpoint u v q p =
      ∫ a, raw u (q ∘ Fin.castAdd k, p ∘ Fin.castAdd k) a *
        conj (raw v (q ∘ Fin.natAdd l, p ∘ Fin.natAdd l) a) ∂dm m := by
  simp only [middle_joinedEndpoint, middleEndpointKernel, middle_join_symm, ← integral_conj,
    map_mul, RCLike.conj_conj]

private theorem middle_joinedEndpoint_memLp {l k m : ℕ}
    {u : Sector (l + m)} {v : Sector (k + m)}
    (hu : SymmetricSector u) (hv : SymmetricSector v) :
    MemLp (fun z : Modes (l + k) => middle_joinedEndpoint u v z.1 z.2) 2 (dm (l + k)) := by
  exact (middleEndpointKernel_memLp (count_raw_memLp hu) (count_raw_memLp hv)).comp_measurePreserving
    ((middle_join_preserving l k).symm (joinEquiv l k))

private theorem middle_joinedEndpoint_screen {l k m : ℕ}
    {u : Sector (l + m)} {v : Sector (k + m)}
    (hu : SymmetricSector u) (hv : SymmetricSector v) :
    ∀ᵐ q : Shell (l + k) ∂volume, ∀ p j,
      Screen (q j) (fun b => middle_joinedEndpoint u v q (Function.update p j b)) := by
  have hSplit := ((middle_shellJoin_preserving l k).symm (middle_shellJoin l k)).quasiMeasurePreserving
  have hLeft := Measure.quasiMeasurePreserving_fst.comp hSplit
  have hRight := Measure.quasiMeasurePreserving_snd.comp hSplit
  filter_upwards [hLeft.ae (middle_raw_screen hu), hRight.ae (middle_raw_screen hv),
    hLeft.ae (middle_raw_rows hu), hRight.ae (middle_raw_rows hv)] with q huS hvS huL hvL p j
  simp_rw [middle_joinedEndpoint_apply]
  cases j using Fin.addCases with
  | left j =>
    have hDisj : Fin.castAdd k j ∉ range (Fin.natAdd l : Fin k → Fin (l + k)) := by
      rintro ⟨t, ht⟩
      have hval : l + t.val = j.val := congrArg Fin.val ht
      omega
    simp_rw [Function.update_comp_eq_of_injective _ (Fin.castAdd_injective l k),
      Function.update_comp_eq_of_notMem_range _ _ hDisj]
    refine screen_integral (dm m) (fun b => (huL _).integrable_mul (hvL _).star) ?_
    filter_upwards [huS] with a ha
    have hs := screen_smul (conj (raw v (q ∘ Fin.natAdd l, p ∘ Fin.natAdd l) a))
      (ha (p ∘ Fin.castAdd k) j)
    change Screen (q (Fin.castAdd k j)) (fun b => conj (raw v (q ∘ Fin.natAdd l, p ∘ Fin.natAdd l) a) *
      raw u (q ∘ Fin.castAdd k, Function.update (p ∘ Fin.castAdd k) j b) a) at hs
    simpa only [mul_comm] using hs
  | right j =>
    have hDisj : Fin.natAdd l j ∉ range (Fin.castAdd k : Fin l → Fin (l + k)) := by
      rintro ⟨t, ht⟩
      have hval : t.val = l + j.val := congrArg Fin.val ht
      omega
    simp_rw [Function.update_comp_eq_of_notMem_range _ _ hDisj,
      Function.update_comp_eq_of_injective _ (Fin.natAdd_injective k l)]
    refine screen_integral (dm m) (fun b => (huL _).integrable_mul (hvL _).star) ?_
    filter_upwards [hvS] with a ha
    exact screen_smul (raw u (q ∘ Fin.castAdd k, p ∘ Fin.castAdd k) a)
      (middle_screen_conj (ha (p ∘ Fin.natAdd l) j))

end QG.Scalar.Fields

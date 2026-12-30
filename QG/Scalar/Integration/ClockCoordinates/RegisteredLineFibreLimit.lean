import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Recognition.Spectral
import QG.Recognition.Transfer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Subsequential convergence of the shifted adjoint multipliers on the
spectral fibres of one travelling vector. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition
open Canonical.ReleasedColumn (JointIndex)
open Records.RotorFubini (productFubini ae_productFubini_coe)

set_option autoImplicit false

/-- Domination of the shifted product law transfers the multiplier limit in
L² to norm convergence along one subsequence on almost every original fibre. -/
theorem lineFibre_limit {H : Hilbert} (E : ScalarModel.Spectral H Space3) (b : H.E)
    (ν : Measure JointIndex) [IsFiniteMeasure ν] (q : JointIndex × Space3 → Space3)
    (hq : Measurable q) (ρ : Measure Space3) [IsFiniteMeasure ρ]
    (hle : (ν.prod (E.law b)).map q ≤ ρ) {u : ℕ → Space3 → ℂ} {f : Space3 → ℂ}
    (hu : ∀ n, IsBoundedBorel (u n)) (hf : IsBoundedBorel f)
    (hl : Tendsto (fun n => sqRep ρ (u n)) atTop (𝓝 (sqRep ρ f))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ p ∂ν,
      Tendsto (fun n => E.bounded (star (u (r n)) ∘ (fun z => q (p, z))) b) atTop
        (𝓝 (E.bounded (star f ∘ (fun z => q (p, z))) b)) := by
  let m := E.law b
  let _ : IsFiniteMeasure m := E.finite b
  let σ := (ν.prod m).map q
  have hpres : MeasurePreserving q (ν.prod m) σ := ⟨hq, rfl⟩
  have hStar := sqMulLimit (μ := σ) hle (fun n => bbStar (hu n)) (bbStar hf) bbOne
    (sqStarLimit hu hf hl)
  simp only [mul_one] at hStar
  let pull := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ q hpres
  let curry := productFubini (V := ℂ) ν m
  let slices (g : Space3 → ℂ) := curry (pull (sqRep σ g))
  have hlim : Tendsto (fun n => slices (star (u n))) atTop (𝓝 (slices (star f))) :=
    ((curry.continuous.comp pull.continuous).continuousAt.tendsto).comp hStar
  obtain ⟨r, hr, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hbb {g : Space3 → ℂ} (hg : IsBoundedBorel g) (p : JointIndex) :
      IsBoundedBorel (g ∘ (fun z => q (p, z))) := by
    obtain ⟨C, hC⟩ := hg.2
    exact ⟨hg.1.comp (hq.comp (measurable_const.prodMk measurable_id)), C, fun z => hC (q (p, z))⟩
  have hslice {g : Space3 → ℂ} (hg : IsBoundedBorel g) :
      ∀ᵐ p ∂ν, slices g p = sqRep m (g ∘ (fun z => q (p, z))) := by
    have hpull : pull (sqRep σ g) =ᵐ[ν.prod m] g ∘ q :=
      (Lp.coeFn_compMeasurePreserving (sqRep σ g) hpres).trans
        (hpres.quasiMeasurePreserving.ae (sqCoe ((bbLp ρ hg).mono_measure hle)))
    filter_upwards [ae_productFubini_coe (pull (sqRep σ g)), Measure.ae_ae_eq_curry_of_prod hpull]
      with p hp hq'
    apply Lp.ext
    exact hp.trans (hq'.trans (sqCoe (bbLp m (hbb hg p))).symm)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hpoint, ae_all_iff.mpr (fun n => hslice (bbStar (hu (r n)))), hslice (bbStar hf)]
    with p hp hn hf'
  let J := ((fromSpectral E).repr b).iso
  have hEval {g : Space3 → ℂ} (hg : IsBoundedBorel g) :
      E.bounded (g ∘ (fun z => q (p, z))) b = J (sqRep m (g ∘ (fun z => q (p, z)))) :=
    boundedEval E (hbb hg p) b
  have h := J.continuous.continuousAt.tendsto.comp hp
  rw [hf'] at h
  rw [hEval (bbStar hf)]
  exact h.congr fun n => (congrArg J (hn n)).trans (hEval (bbStar (hu (r n)))).symm

end QG.Scalar.Integration.RegisteredClockBlocks

import QG.Boson.Sectors
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The completed bosonic space with the sector representatives of `Sectors`. -/

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Boson
open ScalarModel

private abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Spins n)
private abbrev AmbientSector (n : ℕ) := Lp (SpinSpace n) 2 (volume : Measure (Shell n))

private def sectorRep {n : ℕ} (v : AmbientSector n) : Sector n := fun k i => v k i

private theorem isClosed_screen (k : Space3) : IsClosed {v : Fibre | Screen k v} := by
  simp only [Screen, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_apply (tt i j)) (continuous_apply (tt j i))).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (tt i i)) continuous_const
  · exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (tt i j))) continuous_const

private def SectorConstraints {n : ℕ} (f : Sector n) : Prop :=
  (∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂volume, ∀ i, f (k ∘ σ) (i ∘ σ) = f k i) ∧
  ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => f k (Function.update i j a)

private theorem constraints_congr {n : ℕ} {f g : Sector n} (h : f =ᵐ[volume] g)
    (hf : SectorConstraints f) : SectorConstraints g := by
  refine ⟨fun σ => ?_, ?_⟩
  · filter_upwards [hf.1 σ, h, (shell_perm_preserving σ).quasiMeasurePreserving.ae h] with k hk h₁ h₂ i
    rw [← h₁, ← h₂, hk]
  · filter_upwards [hf.2, h] with k hk hfg
    simpa only [← hfg] using hk

private theorem constraints_add {n : ℕ} {f g : Sector n}
    (hf : SectorConstraints f) (hg : SectorConstraints g) : SectorConstraints (f + g) := by
  refine ⟨fun σ => ?_, ?_⟩
  · filter_upwards [hf.1 σ, hg.1 σ] with k hkf hkg i
    simp only [Pi.add_apply, hkf i, hkg i]
  · filter_upwards [hf.2, hg.2] with k hkf hkg i j
    exact screen_add (hkf i j) (hkg i j)

private theorem constraints_smul {n : ℕ} {f : Sector n} (c : ℂ)
    (hf : SectorConstraints f) : SectorConstraints (c • f) := by
  refine ⟨fun σ => ?_, ?_⟩
  · filter_upwards [hf.1 σ] with k hk i
    simp only [Pi.smul_apply, hk i]
  · filter_upwards [hf.2] with k hk i j
    exact screen_smul c (hk i j)

private def sectorSpace (n : ℕ) : Submodule ℂ (AmbientSector n) where
  carrier := {v | SectorConstraints (sectorRep v)}
  zero_mem' := by
    apply constraints_congr (f := (0 : Sector n))
    · filter_upwards [Lp.coeFn_zero (SpinSpace n) 2 (volume : Measure (Shell n))] with k hk
      exact congrArg WithLp.ofLp hk.symm
    · exact ⟨fun _ => Eventually.of_forall fun _ _ => rfl,
        Eventually.of_forall fun k _ j => screen_zero (k j)⟩
  add_mem' := by
    intro v w hv hw
    apply constraints_congr (f := sectorRep v + sectorRep w) _ (constraints_add hv hw)
    filter_upwards [Lp.coeFn_add v w] with k hk
    exact congrArg WithLp.ofLp hk.symm
  smul_mem' := by
    intro c v hv
    apply constraints_congr (f := c • sectorRep v) _ (constraints_smul c hv)
    filter_upwards [Lp.coeFn_smul c v] with k hk
    exact congrArg WithLp.ofLp hk.symm

private theorem isClosed_sectorSpace (n : ℕ) : IsClosed (sectorSpace n : Set (AmbientSector n)) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  change SectorConstraints (sectorRep w)
  have hvalid (m : ℕ) : SectorConstraints (sectorRep (v (u m))) := hv (u m)
  refine ⟨fun σ => ?_, ?_⟩
  · have hperm : ∀ᵐ k ∂volume, ∀ m i,
        sectorRep (v (u m)) (k ∘ σ) (i ∘ σ) = sectorRep (v (u m)) k i :=
      ae_all_iff.mpr fun m => (hvalid m).1 σ
    filter_upwards [hu, (shell_perm_preserving σ).quasiMeasurePreserving.ae hu, hperm] with k hk hkσ hp i
    have hl : Tendsto (fun m => sectorRep (v (u m)) (k ∘ σ) (i ∘ σ)) atTop
        (𝓝 (sectorRep w (k ∘ σ) (i ∘ σ))) :=
      (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) (i ∘ σ)).continuousAt.tendsto.comp hkσ
    have hr := (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) i).continuousAt.tendsto.comp hk
    rw [show (fun m => sectorRep (v (u m)) (k ∘ σ) (i ∘ σ)) =
      (fun m => sectorRep (v (u m)) k i) from funext (fun m => hp m i)] at hl
    exact tendsto_nhds_unique hl hr
  · have hscreen : ∀ᵐ k ∂volume, ∀ m i j,
        Screen (k j) fun a => sectorRep (v (u m)) k (Function.update i j a) :=
      ae_all_iff.mpr fun m => (hvalid m).2
    filter_upwards [hu, hscreen] with k hk hs i j
    change (fun a => sectorRep w k (Function.update i j a)) ∈ {g : Fibre | Screen (k j) g}
    refine (isClosed_screen (k j)).mem_of_tendsto (b := atTop) (f := fun m a =>
      sectorRep (v (u m)) k (Function.update i j a)) ?_ (Eventually.of_forall fun m => hs m i j)
    exact tendsto_pi_nhds.mpr fun a =>
      (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) (Function.update i j a)).continuousAt.tendsto.comp hk

private instance (n : ℕ) : CompleteSpace (sectorSpace n) :=
  (isClosed_sectorSpace n).completeSpace_coe

private instance (n : ℕ) : SeparableSpace (sectorSpace n) := by
  let : IsSeparable (volume : Measure (Shell n)) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (AmbientSector n) := Lp.SecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.separableSpace

private abbrev SectorSum := lp (fun n => sectorSpace n) 2

private theorem separable_sectorSum : SeparableSpace SectorSum := by
  let finiteSum (s : Finset ℕ) (f : ∀ i : s, sectorSpace i) : SectorSum :=
    ∑ i : s, lp.single 2 i.1 (f i)
  let D := ⋃ s : Finset ℕ, Set.range (finiteSum s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (p := 2) (E := fun n => sectorSpace n) i.1).continuous.comp (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, (fun i => v i.1), ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

private theorem sectorRep_memLp {n : ℕ} (v : AmbientSector n) (i : Spins n) :
    MemLp (fun k => sectorRep v k i) 2 volume :=
  (PiLp.proj 2 (fun _ : Spins n => ℂ) (𝕜 := ℂ) i).comp_memLp v

private theorem sectorInner_rep {n : ℕ} (v w : AmbientSector n) :
    sectorInner (sectorRep v) (sectorRep w) = ⟪v, w⟫_ℂ := by
  simp only [sectorInner, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply', sectorRep]

private def packWave {n : ℕ} (f : Sector n) : Shell n → SpinSpace n :=
  fun k => WithLp.toLp 2 (f k)

private theorem packWave_memLp {n : ℕ} (f : Sector n) (hf : SymmetricSector f) :
    MemLp (packWave f) 2 volume :=
  (EuclideanSpace.equiv (Spins n) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval hf.1)

private theorem packWave_rep {n : ℕ} (f : Sector n) (hf : SymmetricSector f) :
    sectorRep ((packWave_memLp f hf).toLp (packWave f)) =ᵐ[volume] f := by
  filter_upwards [(packWave_memLp f hf).coeFn_toLp] with k hk
  exact congrArg WithLp.ofLp hk

private def sectorOfWave {n : ℕ} (f : Sector n) (hf : SymmetricSector f) : sectorSpace n :=
  ⟨(packWave_memLp f hf).toLp (packWave f), constraints_congr (packWave_rep f hf).symm hf.2⟩

private theorem sectorOfWave_rep {n : ℕ} (f : Sector n) (hf : SymmetricSector f) :
    sectorRep (sectorOfWave f hf : AmbientSector n) =ᵐ[volume] f :=
  packWave_rep f hf

private theorem sectorOfWave_norm_sq {n : ℕ} (f : Sector n) (hf : SymmetricSector f) :
    ‖sectorOfWave f hf‖ ^ 2 = (sectorInner f f).re := by
  calc
    ‖sectorOfWave f hf‖ ^ 2 = (sectorInner (sectorRep (sectorOfWave f hf))
        (sectorRep (sectorOfWave f hf))).re := by
      rw [sectorInner_rep]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (sectorOfWave f hf : AmbientSector n)
    _ = (sectorInner f f).re := by
      rw [sectorInner_congr (sectorOfWave_rep f hf) (sectorOfWave_rep f hf)]

/-- The Hilbert sum of the completed symmetric screen sectors over every occupation. -/
def completedHilbert : ScalarModel.Hilbert where
  E := SectorSum
  separable := separable_sectorSum

/-- The Fock coordinates of the completed Hilbert sum, expressed by a.e. representatives. -/
def completedSectors : Sectors completedHilbert where
  wave n (v : SectorSum) := sectorRep (v n : AmbientSector n)
  valid n (v : SectorSum) := ⟨sectorRep_memLp (v n : AmbientSector n), (v n).property⟩
  inner (v w : SectorSum) := by
    simp_rw [sectorInner_rep]
    change HasSum (fun n => ⟪v n, w n⟫_ℂ) ⟪v, w⟫_ℂ
    exact lp.hasSum_inner (𝕜 := ℂ) v w
  full f hf hs := by
    let v n := sectorOfWave (f n) (hf n)
    have hv : Memℓp v 2 := by
      apply (memℓp_gen_iff (p := 2) (by simp)).mpr
      convert hs using 1
      funext n
      rw [ENNReal.toReal_ofNat, Real.rpow_two]
      exact sectorOfWave_norm_sq (f n) (hf n)
    exact ⟨⟨v, hv⟩, fun n => sectorOfWave_rep (f n) (hf n)⟩

end QG.Boson

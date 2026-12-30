import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTripleMate
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.Fields.Occupation.TripleSeries
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Spectral.Forms

/-! Conjugate reflection preserves the selector's mean on the finite number cut. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson QG.Scalar.Binding Fields Scattering QG.Spectral
open private shell_neg_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

set_option autoImplicit false

/-- The canonical selector has the same first moment on a finite-number
vector and on its mate. -/
theorem lineSelector_mate_mean {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (N : ℕ) (v : x.H.E)
    (hN : x.F.number.P (Set.Iic (N : ℝ)) v = v) :
    rawMean g.M (RadialMotion.mate.act x v) = rawMean g.M v := by
  let M := RadialMotion.mate
  have hmN : x.F.number.P (Set.Iic (N : ℝ)) (M.act x v) = M.act x v := M.count hN
  obtain ⟨μ, _, hRows⟩ := g.separated.2
  obtain ⟨y, hy, hOriginal⟩ := hRows N v hN
  obtain ⟨z, hz, hMoved⟩ := hRows N (M.act x v) hmN
  have hzEq : z = M.act x y := by
    apply wave_extensionality x.F
    intro n
    have hInput := vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n
    have hTriple (j : ℕ) : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l : Spins n,
        Guard.triples c μ j (x.F.wave n (M.act x v)) k l =
          conj (Guard.triples c μ j (x.F.wave n v) (-k) l) := by
      filter_upwards [guardTriples_congr_ae c μ j hInput] with k hk l
      exact (congrFun hk l).trans (lineGuardTriples_mate c μ j (x.F.wave n v) k l)
    have hReflect := (shell_neg_measurePreserving n).quasiMeasurePreserving.ae (hOriginal n)
    filter_upwards [hMoved n, hReflect, ae_all_iff.mpr hTriple,
      vacancyFock_wave_mate x.F x.θ.boundary.symmetry y n] with k hNew hOld hTrips hOut
    funext l
    change x.F.wave n z k l = x.F.wave n (x.θ.boundary.symmetry.mate y) k l
    rw [congrFun hOut l]
    change x.F.wave n z k l = conj (x.F.wave n y (-k) l)
    have hA : Guard.A c (-k) = Guard.A c k := by
      simp only [Guard.A, sumEnergy, Pi.neg_apply, frequency, norm_neg]
    have hConj := (hOld l).mapL Complex.conjCLE.toContinuousLinearMap
    refine (hNew l).unique (hConj.congr_fun ?_)
    intro j
    symm
    change conj (((g.w (Guard.A c (-k)) * s.χ j (Guard.A c (-k)) ^ 2 : ℝ) : ℂ) *
      Guard.triples c μ j (x.F.wave n v) (-k) l) =
        ((g.w (Guard.A c k) * s.χ j (Guard.A c k) ^ 2 : ℝ) : ℂ) *
          Guard.triples c μ j (x.F.wave n (M.act x v)) k l
    rw [map_mul, Complex.conj_ofReal, hA, hTrips j l]
  change (∫ e, e ∂g.M.law (M.act x v)) = ∫ e, e ∂g.M.law v
  rw [← operatorPair hz, ← operatorPair hy, hzEq, M.inner_act]
  exact Complex.conj_re _

end QG.Scalar.Integration.RegisteredClockBlocks

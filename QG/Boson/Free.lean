import QG.Boson.Mate
import QG.Boson.Completion
import QG.Boson.Diagonal
import QG.Spectral.Translations

/-! The free supply on a single completed space. Energy is exactly
the time marginal of the joint resolution. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {hbar : ℝ}

namespace Sectors
variable (S : Sectors H)

def fock (hbar : ℝ) : Fock H hbar where
  wave := S.wave
  valid := S.valid
  inner := S.inner
  full := S.full
  expVec := S.expVec
  exponential _ := S.exponential
  total := S.expVec_total
  D := S.displacement
  ordinary _ _ := S.ordinary
  charge := (ShellObservable.charge hbar).spectral S
  number := ShellObservable.number.spectral S
  energy := (marginal ((ShellObservable.charge hbar).spectral S) measurable_fst).spectral
  particles := (ShellObservable.charge hbar).spectral_event S
  count := ShellObservable.number.spectral_event S
  totalEnergy _ _ := rfl
  boost := S.boost
  helicity := S.helicity
  scaling := S.scaling
  scalingLaw := S.scalingLaw

def symmetries (hbar : ℝ) : Symmetries (S.fock hbar) where
  sign := S.sign
  mate := S.mate
  onSign _ := S.onSign
  onMate := S.onMate
  involutive := S.mate_sq
  anti := S.anti

theorem charge_graph {f : Four → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((S.fock hbar).charge.mult f) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = f (freeTotal hbar k) • S.wave n v k :=
  (ShellObservable.charge hbar).spectral_graph S hf v w

theorem energy_graph {f : ℝ → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((S.fock hbar).energy.mult f) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = f (freeTotal hbar k).1 • S.wave n v k :=
  (marginalGraph (S.fock hbar).charge measurable_fst hf v w).trans
    (S.charge_graph (hf.comp measurable_fst) v w)

theorem number_graph {f : ℝ → ℂ} (hf : Measurable f) (v w : H.E) :
    Graph ((S.fock hbar).number.mult f) v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = f n • S.wave n v k :=
  ShellObservable.number.spectral_graph S hf v w

theorem charge_bounded {f : Four → ℂ} (hf : IsBoundedBorel f) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock hbar).charge.bounded f v) k =
      f (freeTotal hbar k) • S.wave n v k :=
  (ShellObservable.charge hbar).spectral_bounded S hf n v

end Sectors

def fock (hbar : ℝ) : Fock completedHilbert hbar := completedSectors.fock hbar

def symmetries (hbar : ℝ) : Symmetries (fock hbar) := completedSectors.symmetries hbar

def freeOrbit (F : Fock H hbar) (hh : 0 < hbar) : Construction.FreeOrbit F :=
  QG.Spectral.freeOrbit F (charge_future F hh.le) (vacuum_unit F)
    (vacuum_energy F) (energy_unique F hh)

end QG.Boson

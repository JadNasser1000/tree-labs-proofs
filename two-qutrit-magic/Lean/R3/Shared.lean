import R3.Bridge

noncomputable section
open Finset ComplexConjugate
namespace R3.Magic.Certificate

abbrev F := ZMod 3

def pFourier (z : State) (x : QP) : ℂ :=
  (Real.sqrt 3 : ℂ)⁻¹ * ∑ j : F, ZMod.stdAddChar (x.2*j) * z (x.1,j)
def relabel (g : QP → QP) (z : State) (x : QP) := z (g x)
def IsAffine (g : QP → QP) : Prop :=
  Function.Bijective g ∧ ∀ x y, g (x+y) = g x + g y - g 0
def chirp (P : QP → F) (z : State) (x : QP) := ZMod.stdAddChar (P x) * z x
def Quadratic (P : QP → F) : Prop :=
  ∀ a, ∃ b : QP, ∀ x, P (x+a)-P x = dot x b + (P a-P 0)
def conjugate (z : State) (x : QP) := conj (z x)
def Balanced (f : State → ℂ) : Prop :=
  ∀ u v : State, (∀ x y, conj (u x) * u y = conj (v x) * v y) → f u = f v

structure Ensemble (z : State) where
  Ω : Type
  [fin : Fintype Ω]
  U : Ω → State
  μ : Ω → ℝ
  prob : ∀ s, 0 ≤ μ s
  tot : ∑ s, μ s = 1
  unit : ∀ s, energy (U s) = 1
  inv : ∀ s, purity (U s) = purity z
  affine : ∀ g, IsAffine g → ∀ f, Balanced f →
    ∑ s, (μ s : ℂ) * f (relabel g (U s)) = ∑ s, (μ s : ℂ) * f (U s)
  fourier : ∀ f, Balanced f →
    ∑ s, (μ s : ℂ) * f (pFourier (U s)) = ∑ s, (μ s : ℂ) * f (U s)
  quadratic : ∀ P, Quadratic P → ∀ f, Balanced f →
    ∑ s, (μ s : ℂ) * f (chirp P (U s)) = ∑ s, (μ s : ℂ) * f (U s)
  conjugation : ∀ f, Balanced f →
    ∑ s, (μ s : ℂ) * f (conjugate (U s)) = ∑ s, (μ s : ℂ) * f (U s)

attribute [instance] Ensemble.fin

variable {n : ℕ} {z : State}
def mon (a : Word n) (u : State) := ∏ i, u (a i)
def bim (a b : Word n) (u : State) := mon a u * conj (mon b u)
lemma bim_balanced (a b : Word n) : Balanced (bim a b) := by
  intro u v h
  simp only [bim, mon, map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [mul_comm, h, mul_comm]

namespace Ensemble
def avg (e : Ensemble z) (f : State → ℂ) := ∑ s, (e.μ s : ℂ) * f (e.U s)
def moment (e : Ensemble z) (a b : Word n) := e.avg (bim a b)
theorem moment_affine (e : Ensemble z) (g : QP → QP) (hg : IsAffine g) (a b : Word n) :
    e.moment (g ∘ a) (g ∘ b) = e.moment a b :=
  e.affine g hg _ (bim_balanced a b)
theorem moment_fourier (e : Ensemble z) (a b : Word n) :
    e.avg (fun u => bim a b (pFourier u)) = e.moment a b :=
  e.fourier _ (bim_balanced a b)
end Ensemble
end R3.Magic.Certificate

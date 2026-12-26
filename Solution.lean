module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import SubWeylImpl.Results.SubWeyl.Solution

/-!
# Solution: Uniform Sub-Weyl Bounds for Periodic Twists over the Real Quadratic Field of Discriminant Eight

This module re-declares the definitions from `Challenge.lean` and proves `raySubWeyl` by delegating
to the self-contained internal development under `SubWeylImpl/`.
-/

@[expose] public section

noncomputable section

namespace SubWeyl

open Filter Topology Real

/-- An exponent pair `(k, l)`. -/
structure Pair where
  k : ℝ
  l : ℝ

namespace Pair

/-- The trivial exponent pair `(0, 1)`. -/
def easy : Pair := ⟨0, 1⟩

/-- The van der Corput `A`-process `(k, l) ↦ (k / (2 (1 + k)), (1 + k + l) / (2 (1 + k)))`. -/
def A (w : Pair) : Pair := ⟨w.k / (2 * (1 + w.k)), (1 + w.k + w.l) / (2 * (1 + w.k))⟩

/-- The van der Corput `B`-process `(k, l) ↦ (l - 1/2, k + 1/2)`. -/
def B (w : Pair) : Pair := ⟨w.l - 1 / 2, w.k + 1 / 2⟩

/-- The central-line subconvexity exponent `(k + l) / 2 - 1 / 4` associated to `(k, l)`. -/
def central (w : Pair) := (w.k + w.l) / 2 - 1 / 4

end Pair

/-- Finite words in the `A` and `B` exponent-pair processes acting from right to left on `(0, 1)`. -/
inductive Word
  | start
  | A (w : Word)
  | B (w : Word)

namespace Word

/-- Evaluate a word in the `A`/`B` processes starting from `(0, 1)`. -/
def pair : Word → Pair
  | .start => .easy
  | .A w => w.pair.A
  | .B w => w.pair.B

end Word

namespace DiscEight

/-- The ring of integers `ℤ[X] / (X² - 2) ≅ ℤ[√2]` of the field of discriminant eight. -/
abbrev R := QuadraticAlgebra ℤ 2 0

/-- The fundamental unit `1 + √2` in the positive real embedding. -/
def u₀ : ℝ := 1 + √2

/-- First real embedding `a + b √2 ↦ a + √2 b`. -/
def x₁ (z : R) : ℝ := z.re + √2 * z.im

/-- Second real embedding `a + b √2 ↦ a - √2 b`. -/
def x₂ (z : R) : ℝ := z.re - √2 * z.im

/-- Nonzero ideals of `ℤ[√2]`. -/
abbrev NonzeroIdeal := {I : Ideal R // I ≠ ⊥}

/-- Absolute norm of an ideal `I ⊆ ℤ[√2]`, defined as the additive index `Submodule.cardQuot I`. -/
def index (I : Ideal R) : ℕ := Submodule.cardQuot I

end DiscEight

/-- The angular frequency `π j / log u` at the first embedding. -/
def angleFreq (u : ℝ) (j : ℤ) : ℝ := π * j / log u

/-- Purely imaginary exponent `i (π j / log u)`. -/
def beta (u : ℝ) (j : ℤ) : ℂ := ↑(angleFreq u j) * Complex.I

/-- Complex power `|x|^ρ = exp (ρ log |x|)` off zero. -/
def absPower (ρ : ℂ) (x : ℝ) := Complex.exp (ρ * ↑(log |x|))

/-- Normalized archimedean analytic conductor `(2 + |λ j - t|) (2 + |-λ j - t|)`. -/
def height (u : ℝ) (j : ℤ) (t : ℝ) :=
  (2 + |angleFreq u j - t|) * (2 + |-angleFreq u j - t|)

open DiscEight

/-- The ordinary finite-part Hecke L-series summand `ψ(I)^j N(I)^{-s}`. -/
def idealTerm (ψ : Ideal R →*₀ ℂ) (j : ℤ) (s : ℂ) (I : NonzeroIdeal) : ℂ :=
  ψ I.val ^ j * absPower (-s) (index I.val : ℝ)

/-- Periodic coefficient function on the complete residue ring `R ⧸ q`. -/
abbrev Coefficients (q : NonzeroIdeal) := R ⧸ q.val → ℂ

/-- Unit-invariance of a residue coefficient function `a : R ⧸ q → ℂ`. -/
def Invariant (q : NonzeroIdeal) (a : Coefficients q) : Prop :=
  ∀ (v : Rˣ) (z : R),
    a (Ideal.Quotient.mk q.val ((v : R) * z)) = a (Ideal.Quotient.mk q.val z)

/-- Root mean square norm on the complete residue ring `R ⧸ q`, including nonunits. -/
def residueNorm (q : NonzeroIdeal) (a : Coefficients q) : ℝ :=
  √((∑' r, ‖a r‖ ^ 2) / (index q.val : ℝ))

/-- Twisted ideal L-series summand `a(g(I) mod q) ψ(I)^j N(I)^{-s}`. -/
def rayTerm (ψ : Ideal R →*₀ ℂ) (g : NonzeroIdeal → R)
    (q : NonzeroIdeal) (a : Coefficients q) (j : ℤ) (s : ℂ) (I : NonzeroIdeal) : ℂ :=
  a (Ideal.Quotient.mk q.val (g I)) * idealTerm ψ j s I

/-- Family of complex-valued twisted L-functions indexed by modulus `q`, coefficients `a`,
non-trivial character power `j`, and complex variable `s`. -/
abbrev Values := (q : NonzeroIdeal) → Coefficients q → ℤ → ℂ → ℂ

/-- Entire analytic continuation of `L q a j` agreeing with the absolutely convergent ideal series
on `Re s > 1` for every unit-invariant `a` and every `j ≠ 0`. -/
def Continues (ψ : Ideal R →*₀ ℂ) (g : NonzeroIdeal → R) (L : Values) : Prop :=
  ∀ q a, Invariant q a → ∀ j, j ≠ 0 → Differentiable ℂ (L q a j) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (rayTerm ψ g q a j s) (L q a j s)

/-- Simultaneous conductor bound `(√Q + C^δ) C^ε` where `Q = N(q)` and `C = Q * height u₀ j t`. -/
def rayBound (δ ε : ℝ) (q : NonzeroIdeal) (j : ℤ) (t : ℝ) : ℝ :=
  let Q := (index q.val : ℝ)
  let C := Q * height u₀ j t
  (√Q + C ^ δ) * C ^ ε

open scoped ComplexConjugate in
/-- Finite family of unit-invariant residue functions of RMS norm `≤ 1` that are pairwise orthogonal
on `R ⧸ q`. -/
def OrthogonalRows (q : NonzeroIdeal) {N : ℕ} (a : Fin N → Coefficients q) : Prop :=
  (∀ i, Invariant q (a i)) ∧
  (∀ i, residueNorm q (a i) ≤ 1) ∧
  ∀ i k, i ≠ k → (∑' r, a i r * conj (a k r)) = 0

/-- Uniform critical-line individual and orthogonal-family estimates in every period ideal `q`,
nonzero angular power `j`, and height `t ∈ ℝ`. -/
def Estimates (L : Values) (δ ε D : ℝ) : Prop :=
  ∀ (q : NonzeroIdeal) (j : ℤ), j ≠ 0 → ∀ t : ℝ,
    (∀ a, Invariant q a →
      ‖L q a j (1 / 2 + t * Complex.I)‖ ≤ residueNorm q a * (D * rayBound δ ε q j t)) ∧
    (∀ (N : ℕ) (a : Fin N → Coefficients q), OrthogonalRows q a →
      (∑ i, ‖L q (a i) j (1 / 2 + t * Complex.I)‖ ^ 2) ≤ (D * rayBound δ ε q j t) ^ 2)

end SubWeyl

end
end

namespace SubWeyl

open DiscEight

private def toImplWord : Word → SubWeylImpl.Results.SubWeyl.Word
  | .start => .start
  | .A w => .A (toImplWord w)
  | .B w => .B (toImplWord w)

private theorem toImplWord_pair (w : Word) :
    (toImplWord w).pair.k = w.pair.k ∧ (toImplWord w).pair.l = w.pair.l := by
  induction w with
  | start => exact ⟨rfl, rfl⟩
  | A w ih =>
    rcases ih with ⟨hk, hl⟩
    simp [toImplWord, Word.pair, Pair.A, SubWeylImpl.Results.SubWeyl.Word.pair,
      SubWeylImpl.Results.SubWeyl.Pair.A, hk, hl]
  | B w ih =>
    rcases ih with ⟨hk, hl⟩
    simp [toImplWord, Word.pair, Pair.B, SubWeylImpl.Results.SubWeyl.Word.pair,
      SubWeylImpl.Results.SubWeyl.Pair.B, hk, hl]

private theorem toImplWord_central (w : Word) :
    (toImplWord w).pair.central = w.pair.central := by
  rcases toImplWord_pair w with ⟨hk, hl⟩
  simp [Pair.central, SubWeylImpl.Results.SubWeyl.Pair.central, hk, hl]

/-- Existence of the infinite-order unramified unitary Hecke character `ψ`, principal ideal
generators `g`, and entire analytic continuations `L` satisfying uniform individual and
orthogonal-family sub-Weyl estimates for every `A`/`B` exponent-pair word `w` and every `ε > 0`. -/
public theorem raySubWeyl :
    ∃ ψ : Ideal R →*₀ ℂ,
      (∀ z : R, z ≠ 0 → ψ (Ideal.span {z}) =
        absPower (beta u₀ 1) (x₁ z) * absPower (-beta u₀ 1) (x₂ z)) ∧
      (∀ I : Ideal R, I ≠ ⊥ → ‖ψ I‖ = 1) ∧
      (∃ I J : Ideal R, index I = 7 ∧ index J = 7 ∧
        ∀ n : ℕ, n ≠ 0 → ψ I ^ n ≠ ψ J ^ n) ∧
      (∀ I : NonzeroIdeal, 0 < index I.val) ∧
      (∀ z : R, (index (Ideal.span {z}) : ℝ) = |x₁ z| * |x₂ z|) ∧
      ∃ g : NonzeroIdeal → R, (∀ I, Ideal.span {g I} = I.val) ∧
      ∃ L : Values, Continues ψ g L ∧
        ∀ (w : Word) (ε : ℝ), 0 < ε → ∃ D : ℝ, 0 < D ∧ Estimates L w.pair.central ε D := by
  rcases SubWeylImpl.Results.SubWeyl.raySubWeyl with
    ⟨ψ, hspan, hnorm, hsplit, hpos, hindex, g, hgen, L, hcont, hest⟩
  refine ⟨ψ, hspan, hnorm, hsplit, hpos, hindex, g, hgen, L, hcont, ?_⟩
  intro w ε hε
  rw [← toImplWord_central w]
  exact hest (toImplWord w) ε hε

end SubWeyl

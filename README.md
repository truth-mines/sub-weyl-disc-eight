# Uniform Sub-Weyl Bounds for Periodic Twists of Hecke L-Series over `ℚ(√2)`

Standalone MIT-licensed Lean 4.35.0 formalization over Mathlib packaged for the [Palomar Registry](https://palomar-registry.org/).

## Mathematical Summary

Let `R = ℤ[√2]` (`QuadraticAlgebra ℤ 2 0`), with real embeddings `x₁(a + b √2) = a + √2 b`, `x₂(a + b √2) = a - √2 b`, fundamental unit `u₀ = 1 + √2`, and ideal norm `index I = Submodule.cardQuot I`. For a nonzero period ideal `q ⊆ R` of norm `Q = index q`, a unit-invariant coefficient function `a : R ⧸ q → ℂ`, and a nonzero angular power `j ∈ ℤ \ {0}`, consider the twisted ideal L-series
```text
L(q, a, j, s) = ∑_{I ≠ 0} a(g(I) mod q) ψ(I)^j N(I)^{-s}   (Re s > 1),
```
where `ψ` is the unramified unitary Hecke character given on principal ideals `⟨z⟩` by `|x₁(z)|^{i λ} |x₂(z)|^{-i λ}` with `λ = π / log(1 + √2)`, and `g(I)` chooses a generator of `I`.

With normalized conductor `C = Q * (2 + |λ j - t|) * (2 + |-λ j - t|)` and complete-residue-ring RMS norm `residueNorm q a = √((∑' r, ‖a r‖²) / Q)`, [`Challenge.lean`](Challenge.lean) states and [`Solution.lean`](Solution.lean) proves the headline theorem (`SubWeyl.raySubWeyl`):

1. **Infinite-order Hecke character & arithmetic**: There exist `ψ : Ideal R →*₀ ℂ` with `‖ψ I‖ = 1` for all `I ≠ ⊥`, matching the principal-ideal formula and distinguishing every positive power `ψ I ^ n ≠ ψ J ^ n` (`n ≠ 0`) on two ideals of norm `7`, together with `0 < index I`, `index ⟨z⟩ = |x₁(z)| |x₂(z)|`, and principal generators `g : NonzeroIdeal → R`.
2. **Entire continuation**: There exists `L : Values` such that for every nonzero ideal `q`, unit-invariant `a : R ⧸ q → ℂ`, and `j ≠ 0`, `L q a j` is entire on `ℂ` and agrees with `∑' I, rayTerm ψ g q a j s I` on `Re s > 1`.
3. **Uniform individual and orthogonal-family sub-Weyl estimates**: For every finite word `w : Word` in the classical van der Corput `A`/`B` exponent-pair processes starting from `(0, 1)` (with central exponent `δ = w.pair.central = (k + l) / 2 - 1 / 4`) and every `ε > 0`, there exists `D > 0` such that uniformly for all nonzero ideals `q`, all `j ≠ 0`, and all `t ∈ ℝ`:
   - `‖L q a j (1/2 + i t)‖ ≤ residueNorm q a * D * (√Q + C^δ) * C^ε` for every unit-invariant `a`; and
   - `∑ i : Fin N, ‖L q (a i) j (1/2 + i t)‖² ≤ (D * (√Q + C^δ) * C^ε)²` for every finite family of pairwise orthogonal unit-invariant residue functions `a : Fin N → R ⧸ q → ℂ` with `residueNorm q (a i) ≤ 1`.

Evaluating `w.pair.central` on classical `A`/`B` words gives strictly sub-Weyl exponents such as `229 / 1392 = 1/6 - 1/464` (Phillips word) and `335509 / 2039436 < 229 / 1392` (a longer word). For any fixed `α < 1/3`, whenever `Q ≤ C^α` (including trivial modulus `Q = 1` and any fixed modulus `q`), `(√Q + C^δ) C^ε` strictly improves on the Weyl exponent `1/6` ([Söhne 1997](https://doi.org/10.1006/jnth.1997.2167); [Wu `arXiv:1604.08551`](https://arxiv.org/abs/1604.08551); [Balkanova–Frolenkov–Wu `arXiv:2108.12283`](https://arxiv.org/abs/2108.12283); cf. [Milićević `arXiv:1407.4100`](https://arxiv.org/abs/1407.4100)) even for the Euclidean norm over any finite orthogonal family; for `Q ≥ C^{2δ}` (e.g. `Q ≥ C^{335509/1019718}`), the `√Q` term dominates and the sum of squares is `O_ε(Q C^ε)`.

**Scope note**: `raySubWeyl` applies to the fixed ring `ℤ[√2]` (`QuadraticAlgebra ℤ 2 0`), nonzero powers `j ≠ 0`, and critical-line subconvexity / mean-value estimates (not discriminant uniformity across varying fields, `j = 0`, or zero-free regions).

## Proof Architecture

- [`Challenge.lean`](Challenge.lean): Mathlib-only problem specification (`Pair`, `Word`, `DiscEight`, all 25 pure definitions, and `raySubWeyl` with a `sorry` placeholder for Comparator).
- [`Solution.lean`](Solution.lean): Public proof matching `Challenge.lean` via the internal `SubWeylImpl/` closure.
- `SubWeylImpl/Results/SubWeyl/` (75 self-contained modules, max 200 lines each):
  - `Box`, `Supply`, `Shift`, `Difference`, `Poisson`, `Dual`, `Program`: van der Corput `A` and `B` processes on unweighted lattices and local stationary-phase analysis (`Family` through `Mix`).
  - `Ray/Residues` through `Ray/Uniform`: finite residue-ring Fourier transform, reflected Poisson formula with mean removed, complete residue norm preservation in the first difference, and centered uniform bounds.
  - `Radical` through `IdealCharacter`, `Seven`: `ℤ[√2]` arithmetic, principal generators, infinite-order character on norm-7 split ideals.
  - `Shape` through `Correction`, `Normal` through `Ideals`, `Ray/Normalize`, `Ray/Rows`: entire analytic continuation, pole cancellation via Mellin identities, ideal-series identification, and orthogonal-family assembly.

## Verification and Provenance

- **Lean / Mathlib**: `leanprover/lean4:v4.35.0` and Mathlib `v4.35.0` (`lake build Challenge Solution`).
- **Axioms and hygiene**: `SubWeyl.raySubWeyl` in `Solution.lean` depends strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` in `Solution.lean` and `SubWeylImpl/`, zero `native_decide`, and zero `_private` constants in `Challenge.lean`.
- **Provenance**: Adapted from [`tomato414941/truth-mines`](https://github.com/tomato414941/truth-mines/tree/f5a729dbdffe190d445d97eff659136476c3b9c4/TruthMines/Results/SubWeyl) (commit `f5a729dbdffe190d445d97eff659136476c3b9c4`, PR #1747).
- **AI disclosure and review status**: AI agent workflows materially contributed to proof development, Lean formalization, and standalone packaging under the sponsorship and supervision of Toru Tanaka. No independent human mathematical peer review has been performed; only mechanical Lean 4.35.0 kernel and Palomar Comparator verification have been run.

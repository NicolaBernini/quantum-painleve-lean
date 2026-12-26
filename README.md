# Quantum Painlevé I in Lean 4

An independent, algebraic formalization pilot for §1 of Bonelli, Shchechkin
and Tanzini, [arXiv:2512.25051v2](https://arxiv.org/abs/2512.25051v2)
(18 August 2026). It works in a unital associative algebra over a characteristic-zero
field, with a linear total derivation satisfying the Leibniz rule.
Time is central but has derivative one. The scalar parameters are central
by construction; nonzero assumptions are stated for cancellations.

- A1: commutators and Hamilton equations, independent Leibniz chain rule, and second/third-order form.
- A2: canonical commutator recovery, conserved residual, and normalization.
- A3: ordered Hirota expansions of orders 1, 3 and 4, with a forward implication and an end-to-end reverse theorem **up to a conserved shift**.
- A concrete Weyl representation on rational polynomials tests the canonical relation at nonzero ε and the local cubic discrepancy.

The conservation proof identifies the exact double-commutator obstruction before
imposing the canonical relation. For the residual C = F - H, shifting H by +C
restores the equation; shifting by -C produces residual 2C. In the reverse direction
the original tau pair determines H₀, while the normalized Hamiltonian is H₀+C.
The same tau pair need not represent the normalized Hamiltonian when C is nonzero.
See [CORRESPONDENCE.md](CORRESPONDENCE.md) for precise equation mapping, hypotheses,
and two apparent minor typographical slips that leave the intended result unchanged.
This is not a formalization of the analytic existence of solutions or the
gauge theory correspondence.

## Reproduce

Lean and Mathlib are pinned by `lean-toolchain`, `lakefile.toml`, and the committed
`lake-manifest.json`. From a clean clone, using Elan:

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

The GitHub workflow fetches only the Mathlib imports used by the project.
The check file reports the axioms of the principal theorems. Run `lake update`
only when intentionally refreshing the dependency graph, not for reproduction.

# Equation map and scope

Source: [arXiv:2512.25051v2, §1](https://arxiv.org/html/2512.25051v2#S1).
In the Lean code, a = DH, b = D²H, c = D³H; scalar action is written explicitly.

| Source | Lean |
|---|---|
| (1.1)–(1.2) | `hamiltonian`, `hamiltonian_comm_q`, `hamiltonian_comm_p` |
| (1.4), (1.7) | `hamilton_equations` (cleared equations on p,q) |
| (1.10) | `hamiltonian_chain_rule_canonical` (independent Leibniz derivation of H′); `hamiltonian_derivatives` (propagation through the higher derivatives) |
| (1.11) | `energy_from_generators`, `energy_zero_to_hamiltonian` |
| (1.12) | `precursor_from_generators` |
| (1.20), (1.23)–(1.25) | `reconstruct_commutators`, `recover_canonical` |
| (1.26) | `residual_identity`, `conserved_energy`, `normalize_plus`, `normalize_minus`, `residual_comm_a` |

Write P = κ²c + 6a² + t and C = κ²b²/2 + 2a³ + ta - H (called `energy` in the code).
The exact identity is 2 DC = {P,b} + 2 [a,[b,a]].
When κ[b,a] = ε·1 and κ is nonzero, the extra term vanishes.
The cubic derivative contributes 4(ba² + aba + a²b); the inner coefficients
in the intermediate line of (1.26) appear to be a minor typographical slip.
With the stated convention C=F-H, DC=0 gives the normalization H→H+C.
The opposite sign in the sentence following (1.26) likewise appears to
be a minor slip. The intended conservation law and main result are unaffected.
The exact algebraic differences are certified by `printed_cubic_difference`
and `normalize_minus`.

The statement `hamiltonian_derivatives` obtains H′ from the supplied
Heisenberg equation evaluated on H (its self-commutator vanishes) and
then propagates H′ through the higher derivatives. It does not derive
that input from canonical commutation alone. In contrast,
`hamiltonian_chain_rule_canonical` gives the independent derivation
from the generator equations and Leibniz, before cancellation of κ.
`constant_comm_derivative` propagates commutation with a conserved C.

| Source | Lean (Hirota.lean) |
|---|---|
| (1.14) | `jet`, `hirota1`, `hirota3`, `hirota4` (orders 1,3,4) |
| (1.19)–(1.22) | `TauRelation`, `hirota_one`, `hirota_three`, `hirota_four`, `hirota_three_scaled`, `hirota_four_reduced` |
| (1.13) / §1.3 | `hamiltonian_to_tau`, `reconstruct_tau_relation`, `tau_to_precursor`, `tau_to_normalized_hamiltonian` |

For A3, α=ε₁, β=ε₂, κ=β−α, ε=α+β, u=1/(2κ).
The tau relations are the cleared equations αDL=−uLH, βDR=uHR.
Full log-derivative interpretation as in (1.22) uses nonzero α, β, κ
and invertible tau factors. The algebraic reverse implication uses κ≠0
and the specified left/right inverses; it needs no assumption ε≠0.
Writing the original Heisenberg equation with 1/ε, as opposed to these
cleared identities, requires ε≠0. The ordered products are not commuted.

The end-to-end reverse theorem distinguishes H₀, the logarithmic Hamiltonian
determined by the original tau pair, from H=H₀+C, which satisfies the
Hamiltonian form after normalization by the conserved residual C. It does
not assert that the original tau factors also represent H after a nonzero
shift. Indeed, `same_left_tau_shift_forces_zero` shows that an invertible
left tau factor and nonzero u force such a shift to vanish.

`WeylExample.lean` illustrates the nonzero canonical commutation relation
on rational polynomials and a local jet with κ=ε=1, t=0, a=X (multiplication),
b=d/dX, c=−6X². The two cubic expressions differ by an operator sending
the constant polynomial 1 to 12X. This is a local algebraic witness, not a
construction of a time-dependent solution. No trajectory existence,
tau existence, analytic solution theory, or gauge-theory correspondence
is asserted.

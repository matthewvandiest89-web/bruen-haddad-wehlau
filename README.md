# A proof of the Bruen–Haddad–Wehlau conjecture on binary caps

Lean 4 formalisation and certificates for the paper *A proof of the Bruen–Haddad–Wehlau conjecture on binary caps* by
Matthew Leroy van Diest (ORCID [0009-0004-7741-2537](https://orcid.org/0009-0004-7741-2537)).

**Result.** A cap in F₂^k is a set S of nonzero vectors with x + y ∉ S for all distinct x, y ∈ S. Let t(S) be the smallest
number of points of S in a hyperplane, and τ(k) the largest value of t(S) over all caps in F₂^k. For every k ≥ 4,

- τ(k) = 2^(k−4), and
- t(S) = 2^(k−4) holds exactly for the images under GL(k,2) of C × F₂^(k−4), where C = {e₁, e₂, e₃, e₄, e₁+e₂+e₃+e₄}.

This was conjectured in 1997 by A. A. Bruen, L. Haddad and D. L. Wehlau, who proved it for 4 ≤ k ≤ 6.

**Paper and archive.** [doi:10.5281/zenodo.25528439](https://doi.org/10.5281/zenodo.25528439)

**Status.** The theorem is fully formalised in Lean 4 and also checked by the independent kernel `nanoda`. The paper has not yet been peer reviewed.

## Contents

- `lean/`: the formalisation, see [`lean/README.md`](lean/README.md).
- `certificate/certificate.json`: the list of the 539 classes of caps in F₂⁶ and the certificates for the 20 density intervals.
- `certificate/verify.py`: a separate check of both, in exact integer arithmetic, directly from the definitions in the paper.
  Run `python3 certificate/verify.py` (needs NumPy, takes a few seconds).
- `checks/partition_k4.c`: Theorem 15 of the paper (partitions of prescribed sizes) for k = 4, by trying all caps and all vertex
  sets. Run `gcc -O2 -o partition_k4 checks/partition_k4.c && ./partition_k4`.

The separate computations of τ(7) = 8 and τ(8) = 16 mentioned in the paper are in the files
`small-dimensions-1.tar.xz` and `small-dimensions-2.tar.xz` of the Zenodo archive. They are extra confirmation; the proof
does not use them.

Section 5 of the paper is not formalised, and its check for k = 4 is not part of the proof.

## Use of AI

The author initiated and directed the research and coordinated the work between AI systems. The research was conducted with
assistance from Claude (Anthropic) and ChatGPT (OpenAI). Claude contributed the semidefinite relaxation, the certificates,
the Lean formalisation, the checking program and the computations for dimensions 7 and 8. ChatGPT contributed the
fifth-moment, Clebsch-fibre and stability arguments, the closure argument for the list of caps and the application in
Section 5.

## Licence

Code and certificates: [Apache License 2.0](LICENSE). The paper, archived on Zenodo, is under CC BY 4.0.

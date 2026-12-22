# Lean 4 formalisation of the Bruen–Haddad–Wehlau conjecture

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`. No `sorry`, no `native_decide`; only the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (see `axioms.log`).

```lean
theorem bhw (k : ℕ) (hk : 4 ≤ k) : tau k = 2 ^ (k - 4) ∧
    ∀ S : Finset (V k), IsCap S →
      (t S = 2 ^ (k - 4) ↔ ∃ g : V k ≃ₗ[ZMod 2] V k, S = (clebschBlowup k).image g)
```

**To check:** `lake exe cache get && lake build && lake env lean Axioms.lean`.
Without Mathlib the build takes about 25 minutes on four cores; nearly all of it is the kernel evaluating the finite checks
in `BHW/Mid/Run/`.

**Second kernel.** The theorem, exported with everything it depends on, including the parts of Mathlib it uses, was also
checked by `nanoda` 0.4.31, an independent implementation of the Lean kernel in Rust (36,002 declarations, no errors, about
30 minutes on three threads). After the build, with the programs from the `bin` folder of the Lean toolchain:

```
lake env leanexport BHW -- BHW.bhw > bhw.export
nanoda_bin nanoda.json
```

**What a reader has to compare by eye with the paper:** the definitions `V`, `IsCap`, `sec`, `t`, `tau` (`BHW/Basic.lean`) and
`clebschCap`, `firstFour`, `clebschBlowup` (`BHW/Hand/Clebsch.lean`).

| File | Content |
|---|---|
| `BHW.lean` | the theorem |
| `BHW/Basic.lean` | definitions; characters of F₂^k; `Middle`, the statement for densities from 19/125 to 3/10 |
| `BHW/Hand/` | the theorem from `Middle`: third and fifth moments, Clebsch fibres, stability, the extremal set (Sections 2 and 4) |
| `BHW/Mid/Spectral.lean`, `Pattern.lean`, `Flags.lean`, `Expect.lean`, `Zero.lean`, `Moment.lean` | the relaxation: spectral inequality, patterns, flags, averages, moments (Section 3) |
| `BHW/Mid/Closure.lean` | every cap of F₂⁶ is equivalent to a listed one |
| `BHW/Mid/Bits.lean`, `Mask.lean`, `Walk.lean`, `Cover.lean` | bit operations that compute the flags; the walk through the 651 subspaces |
| `BHW/Mid/Check.lean`, `Tables.lean`, `Cert.lean` | the finite checks, as functions for the kernel |
| `BHW/Mid/Digits.lean`, `ZeroCheck.lean`, `Weights.lean`, `Poly.lean` | soundness of these checks |
| `BHW/Mid/Final.lean` | a certificate excludes all caps with density in its interval |
| `BHW/Mid/Caps.lean`, `Cells/`, `Run/`, `Lists.lean`, `Middle.lean` | generated: the data, the kernel checks and their assembly to `middle : Middle` |
| `gen/generate.py` | writes the generated files from `../certificate/certificate.json` |

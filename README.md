# Unbounded isometric Ramsey numbers for ℓ₁

[Zenodo DOI](https://doi.org/10.5281/zenodo.25740629)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Bartal–Linial–Mendel–Naor, p. 648, after Theorem 1.8](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p02.pdf#page=6). Every sufficiently large finite metric has an isometric ℓ₁ subset of any prescribed size. The paper gives a lower bound of order (log log log n)^(1/8); the sharp growth rate is not determined.

[原文第 648 页定理 1.8 后](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p02.pdf#page=6)的等距 Ramsey 界。任意有限度量均有随规模发散的 ℓ₁ 等距子集保证。纸面给出三重对数的 1/8 次幂下界；未确定最优阶。

## Verification

Lean 4.36.0: Atlas.isometric_ramsey proves the full unboundedness statement by a separate finite Ramsey argument. Five modules and six standard-axiom checks. The rate, dimension estimate and comparison upper bound are on paper only.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Annals of Mathematics 162 (2005), 643–709 · §1.1, p. 648, unnumbered question after Theorem 1.8](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p02.pdf#page=6)
- [Publication record · On metric Ramsey-type phenomena](https://doi.org/10.4007/annals.2005.162.643)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.

# Framing Dependence, Canonical Comparisons, and Multiplicative Obstructions in Integral q-de Rham Cohomology at p = 2

Preprint and reproducibility bundle. Author: **Benjamin Banker Kallman** (`0x888.art@gmail.com`). Version 1.1.0. Date: December 21, 2026 (v1.0.0: December 20, 2026).

## Permanent identifier (Zenodo)

| Item | Value |
|---|---|
| v1.1.0 DOI | [10.5281/zenodo.25513420](https://doi.org/10.5281/zenodo.25513420) |
| Zenodo record (v1.1.0) | https://zenodo.org/records/25513420 |
| Concept DOI (all versions) | [10.5281/zenodo.25451503](https://doi.org/10.5281/zenodo.25451503) |

## Version history

- **v1.1.0 (December 21, 2026):** Added a full AI Disclosure Statement prior to the bibliography and set `\address{Independent researcher}` in the author block (Zenodo DOI [10.5281/zenodo.25513420](https://doi.org/10.5281/zenodo.25513420)). All mathematical statements, proofs, theorem numbering, and verification scripts are unchanged from v1.0.0.
- **v1.0.0 (December 20, 2026):** Initial public release (Zenodo DOI [10.5281/zenodo.25451504](https://doi.org/10.5281/zenodo.25451504)).

## Abstract

Let t = q - 1. We study the dependence on the choice of framing (etale coordinates) of integral q-de Rham and q-Hodge complexes at the prime p = 2, in the setting of Wagner's comparison between q-de Rham cohomology and topological Hochschild homology over ku. Working with (2,t)-completed q-divided power envelopes in the sense of Bhatt-Scholze, and never inverting 2, we prove: the canonical q-crystalline comparison for the translation on A^1 and the shear on A^2 equals the integral q-Pochhammer map Phi_all in the (2,t)-complete derived category; the integral filtered 0-cell on coordinate A^n is unique up to filtered homotopy, for every n >= 1 and every prime p; an explicit all-orders rational filtered homotopy H between the rationalized comparison and Phi_all on A^1 and A^2, with uniform p-adic denominator bounds that make H extend continuously to S_p^[1/p][[t]]; an explicit chain-level ambiguity of such filtered rational homotopies on A^2; exact etale delta-lifts and an explicit 2-integral comparison modulo t^2 on a curved Artin-Schreier chart; and explicit filtered Cech framing obstructions t dx, t d(xy) and t d(x(1+y)z). We also audit the proofs of Wagner's Theorem 6.10, Lemma 6.13 and Remark 6.14 at p = 2. The printed statement of Lemma 6.13 is a module isomorphism; we supply the missing multiplicativity by a static-subring argument and deduce that Remark 6.14 identifies Wagner's filtered E_infinity-structure with the totalization of the cosimplicial filtered q-divided power envelopes at p = 2. Consequently, at p = 2 the unfiltered E_infinity-structure is framing-independent, the underlying filtered modules are framing-independent in the cases treated, while the filtered multiplicative (E_2) structure is framing-dependent already in dimension one.

## Contents

| File | Description |
|---|---|
| framing_dependence_q_derham_p2.tex | LaTeX source (amsart) |
| framing_dependence_q_derham_p2.pdf | Compiled paper, 23 pages |
| run_all_verifiers.sh | Runs all five verifiers and the negative control |
| verifiers/ | Five standalone pure-Python-3 verifiers (standard library only) |
| CITATION.cff | Citation metadata (CFF 1.2.0) |
| LICENSE | MIT (code) and CC-BY-4.0 (paper) notices |

## Main results

| Label | Result | Where |
|---|---|---|
| (A) | Integral shear/translation comparison at p = 2: c_12 = Phi_all in D_comp(Z_2[[t]]), without inverting 2; negative control Psi; no multiplicative q-Hodge filtration on D_12 at k = 2 | Section 2, Theorem 2.7 |
| (B) | Integral filtered 0-cell uniqueness on coordinate A^n: Hom_D(C,C)[t] = 0 and Hom_{D_comp}(C^,C^)[t] = 0, all n >= 1, every p; automatic rational (c)/(c_p) compatibility | Section 3, Theorem 3.1 |
| (C) | All-orders rational shear homotopy Theta_rat - Phi_all = d_{q,2} H + H d_{q,1}, t divides H; v_p(H^1_m) >= -m (attained); v_p(H^2_m) >= -m - 2 floor(log_p m) - 1; (c)/(c_p) overlap on A^1, A^2 | Section 4, Theorem 4.1 |
| (D) | Chain-level 1-cell ambiguity on A^2: H' = H + t(d_{q,2} L_1 - L_1 d_{q,1}); (H'-H)/t at q = 1 equals u - v on y dx and du - dv on dx wedge dy | Section 4, Theorem 4.9 |
| (E) | Curved chart: exact etale delta-lifts; naive Pochhammer has no integral chain-map extension mod t^2; explicit 2-integral comparison mod t^2 | Section 5, Theorem 5.1 |
| (F) | Filtered Cech framing obstructions t dx, t d(xy), t d(x(1+y)z); Wagner 6.10 at p = 2; static-subring multiplicativity of Lemma 6.13; Remark 6.14 = Tot at p = 2; unfiltered E_infinity independence and filtered E_2 dependence | Section 6, Theorems 6.1, 6.3, Proposition 6.4, Corollary 6.5, Theorem 6.6 |

Three-level hierarchy at p = 2: unfiltered E_infinity structure, framing-independent; filtered modules, framing-independent in the cases treated; filtered E_2 structure, framing-dependent already in dimension 1.

## Build the PDF

Requires a TeX Live installation with amsart, geometry, amsmath, amsthm, mathtools, booktabs, enumitem, hyperref.

    pdflatex framing_dependence_q_derham_p2.tex
    pdflatex framing_dependence_q_derham_p2.tex
    pdflatex framing_dependence_q_derham_p2.tex

## Run the verifiers

Requires Python 3 (standard library only; tested with Python 3.13).

    ./run_all_verifiers.sh

Each verifier is copied into a fresh empty temporary directory and run with "python3 -I". Expected: all five exit 0; "verify_run90f_wagner_p2_audit.py --perturb" exits 1. Individual runs:

    cd verifiers
    python3 -I verify_run90b_qpd_closure_and_neg_control.py
    python3 -I verify_run90c_erratum.py
    python3 -I verify_run90d_curved_chart_canonical.py
    python3 -I verify_run90e_rem614_tot.py
    python3 -I verify_run90f_wagner_p2_audit.py
    python3 -I verify_run90f_wagner_p2_audit.py --perturb   # negative control, expect exit 1

The verifiers certify finite instances with exact arithmetic. They do not replace the written proofs. The file names keep internal labels from the working notes; these labels have no mathematical meaning.

## SHA-256 manifest

| File | SHA-256 |
|---|---|
| framing_dependence_q_derham_p2.tex | 91b1f293bbb52ca8b368fe99651de8350e9c4be21443ff28cd79e743362f1e27 |
| framing_dependence_q_derham_p2.pdf | 5a8c46864b62f75ebc2496fc1a2f339c342d9c1836e959d13a6c2f4ab92a3911 |
| run_all_verifiers.sh | 4a2d4e92a14c135fe19d648e24572c476df416b48931f918e7f04941e7e7d6af |
| verifiers/verify_run90b_qpd_closure_and_neg_control.py | ca990ddf5c6e9954fcfe8177f629a7d64dee90cb6f2af56b59a43274c2a53fd0 |
| verifiers/verify_run90c_erratum.py | ab16e5633badfba6ff43ca1a1c1f493b9128857c6901bfdcdaca2c991cb6192f |
| verifiers/verify_run90d_curved_chart_canonical.py | 318ee358f83a69ffca05de3c93c264f96edaafcef06c14bdacfc1f8ec43245a1 |
| verifiers/verify_run90e_rem614_tot.py | f5915431ffc6a2ca42ae03cbadfabe1a4005316e25f0968bcd2f8896d9e59a8a |
| verifiers/verify_run90f_wagner_p2_audit.py | 4b9be081d176d5a52e23b4e63355fac9207a45925e38bf338fc8931cf2541a58 |

The SHA-256 of the release zip cannot be listed inside the zip itself; it is reported separately.

## Open problems

The following are not proved in this paper:

1. Full uniqueness in Wagner's q-Hodge category AniAlg^{q-Hdg}. Result (B) is a statement about modules in derived categories of Z_p[[t]]-modules.
2. The compatibilities (a)/(c_p) and (b)/(c_p), and the final 3-cell, in Definition 3.2 of Wagner, arXiv:2510.04782v2.
3. The (c)/(c_p) overlap on A^n for n >= 3.
4. End_D[t] for a general smooth algebra, including the curved chart.
5. Whether the chain-level ambiguity (D) descends to path components in AniAlg^{q-Hdg}.
6. Canonicality of the explicit curved comparison mod t^2 (the Ext^1 "phantom" components are not controlled); an explicit curved comparison mod t^3 beyond finite checks; an explicit all-orders curved comparison.
7. Whether Devalapurkar's equivalence THH(Z_2[zeta_2]/S_2[[q-1]])_2^ ~= tau_{>=0}(ku^{tC_2}) holds at p = 2, and global Habiro descent.

## License

Verification scripts and run_all_verifiers.sh: MIT License. Paper (.tex, .pdf): Creative Commons Attribution 4.0 International (CC-BY-4.0). See LICENSE.

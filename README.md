# Union-Closed Sets Conjecture Lower Bound: $C_6 \ge \frac{39}{100}$

Formal Lean 4 proof establishing an unconditional lower bound of $\frac{39}{100} = 0.39$ for Frankl's union-closed sets conjecture: for every finite union-closed family $\mathcal{F}$ of finite sets containing at least one nonempty set, some element $x$ belongs to at least $\frac{39}{100} |\mathcal{F}|$ sets in $\mathcal{F}$.

This improves on the published bounds $0.01$ (Gilmer 2022), $\frac{3-\sqrt{5}}{2} \approx 0.381966$ (Alweiss–Huang–Sellke / Chase–Lovett / Pebody / Sawin 2022), $0.38234$ (Yu 2023; Cambie 2022), $0.38271$ (Liu 2023), and $0.38880$ (Yang–Zhang, Dec 2026). This repository is the first presentation of this single-stage pure-kernel $39/100$ proof, adapting the single-stage resampling, refinement, variational dual, and directed-logarithm framework from the author's companion two-stage $C_6 > \frac{2}{5}$ work ([union-closed-two-fifths](https://github.com/Civitasmass/union-closed-two-fifths), `PROOF.md` §§1–4, 6, 8–9).

## Main Theorem (Lean 4)

Stated directly in [Challenge.lean](Challenge.lean) and [Verify.lean](Verify.lean) using only standard Mathlib types (`Finset`, `ℝ`, `Finset.card`, `Finset.filter`), and proved in [Solution.lean](Solution.lean) via [C6/Main.lean](C6/Main.lean):

```lean
theorem union_closed_39_100
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (39 : ℝ) / 100 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ)
```

Verified under Lean `4.36.0` + Mathlib `v4.36.0` (pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json)) with zero `sorry`, zero `native_decide`, zero `set_option`, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Proof Overview

For any distribution $\mu$ on $\{0, 1\}^n$ whose coordinate omission probabilities all satisfy $\mathbb{P}(X_i = 0) \ge \frac{61}{100}$, form the posterior-resampled quadruple $(X_1, Y_1, X_2, Y_2)$ consisting of two conditionally independent pairs $(X_1, Y_1)$ and $(X_2, Y_2)$ drawn from $(X, Y) \mid (X \vee Y = Z)$ (conditioning on the common union $Z = X_1 \vee Y_1$ can induce dependence within each pair, while the two pairs are independent conditional on $Z$), and let $U_{11} = X_1 \vee X_2$. Decomposing coordinatewise yields $\sum_{i=1}^n S_i \le H(U_{11}) + 2 H(Z) - 3 H(X)$ with $S_i = w_i - j_i + e_i + u_i$. We prove $S_i \ge \frac{1}{2000} e_i$ uniformly across all $e_i \in [0, h(0.61)] \subset [0, 0.670]$:

- **Low-entropy cutoff ($e_i \le 0.012$)**: proved in [C6/LowEntropy.lean](C6/LowEntropy.lean) by combining analytic supporting-line estimates for $h(q)/q$ and $W \ge \frac{3}{4} h$ with outward-rounded directed logarithm bounds (`hbLo`, `quicklogLo`, `LOG2_HI` from [C6/DirectedLog.lean](C6/DirectedLog.lean)) and three pure-kernel exact integer checks proved by `decide` (`low_check_q0`, `low_check_excess_clean`, `low_check_denom_pos`) to establish $q > 997/1000$ and the required $\frac{1}{2000}$ margin.
- **Six entropy bands ($[0.012, 0.670]$)**: proved via barycentric grid refinement ([C6/Refinement.lean](C6/Refinement.lean)), six-cell variational witnesses ([C6/SixCell.lean](C6/SixCell.lean)), directed 128-table integer logarithms ([C6/DirectedLog.lean](C6/DirectedLog.lean)), and six pure-kernel `decide` certificate modules ([C6/CertData0.lean](C6/CertData0.lean)–[C6/CertData5.lean](C6/CertData5.lean), totaling 437 base vertices, 19,413 vertex pairs, and 5,289 node pairs).

Summing over coordinates gives $(3 + \frac{1}{2000}) H(X) \le H(U_{11}) + 2 H(Z)$. If a union-closed family $\mathcal{F}$ with $|\mathcal{F}| \ge 2$ had every element occurring in strictly fewer than $\frac{39}{100} |\mathcal{F}|$ sets, then taking $\mu$ uniform on $\mathcal{F}$ gives $\mathbb{P}(X_i = 0) > \frac{61}{100}$ everywhere, $H(X) = \log |\mathcal{F}| > 0$, and $H(Z), H(U_{11}) \le \log |\mathcal{F}|$, yielding $(3 + \frac{1}{2000}) \log |\mathcal{F}| \le 3 \log |\mathcal{F}|$, a contradiction.

## Verification

```bash
lake exe cache get
./verify.sh
```

`verify.sh` performs three checks:
1. Scans `C6/`, `C6.lean`, `Solution.lean`, and `Verify.lean` for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`, `opaque`, `partial`, `set_option`). (`Challenge.lean` contains only the Comparator statement stub.)
2. Clears compiled artifacts and rebuilds `C6`, `Challenge`, and `Solution` cleanly via `lake build C6 Challenge Solution`.
3. Runs `lake env lean Verify.lean` to type-check the standalone Mathlib-only statement and confirm `#print axioms verified_union_closed_39_100` outputs `[propext, Classical.choice, Quot.sound]`.

Palomar / Comparator metadata is provided in [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json), [formalization.yaml](formalization.yaml), and [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml).

## Repository Layout

| Path | Lines | Contents |
|---|---:|---|
| [C6.lean](C6.lean) | 7 | Library root re-exporting `C6.Main` |
| [C6/DirectedLog.lean](C6/DirectedLog.lean) | 646 | Zero-loop 128-table directed integer logarithm `quicklogLo`, `hbLo`, `hbHi`, and soundness proofs |
| [C6/Entropy.lean](C6/Entropy.lean) | 789 | Finite distributions, entropy, conditional entropy, chain rule, grouped log-sum inequality |
| [C6/Resampling.lean](C6/Resampling.lean) | 1,091 | Posterior resampling law `resampDist`, marginals, coordinatewise score decomposition `resamp_sum_S_le` |
| [C6/LowEntropy.lean](C6/LowEntropy.lean) | 667 | Low-entropy cutoff `low_entropy_site_bound` for $e_i \le 12/1000$ (analytic supporting lines + directed-log `decide` checks) |
| [C6/Refinement.lean](C6/Refinement.lean) | 1,632 | Barycentric grid refinement, lifted label prior, and `refinement_site_bound` |
| [C6/SixCell.lean](C6/SixCell.lean) | 972 | Six-cell variational equivalence `PredBound ↔ TableBound`, shortcut and witness soundness, convex closure |
| [C6/BandVerify.lean](C6/BandVerify.lean) | 910 | Pure-kernel integer band checker (`checkVPair`, `checkNodePair`, `checkRange`) and `band_sound` |
| [C6/CertData0.lean](C6/CertData0.lean)–[C6/CertData5.lean](C6/CertData5.lean) | 11,788 | Six pure-kernel band certificates covering $[12/1000, 670/1000]$ |
| [C6/Main.lean](C6/Main.lean) | 232 | Global word entropy bound and direct proof of `union_closed_39_100` |
| [Challenge.lean](Challenge.lean) | 28 | Palomar / Comparator statement module (Mathlib types only, zero custom definitions) |
| [Solution.lean](Solution.lean) | 26 | Palomar / Comparator proved solution re-exporting `union_closed_39_100` |
| [Verify.lean](Verify.lean) | 22 | Standalone Mathlib-only statement and `#print axioms` check |
| [comparator.json](comparator.json), [formalization.yaml](formalization.yaml) | — | Palomar Comparator configuration and `formalization.yaml` v0.4 metadata |
| [data/cert_lean_39.json](data/cert_lean_39.json), [scripts/emit_lean_certs.py](scripts/emit_lean_certs.py) | — | 6-band integer certificate JSON and emitter for `C6/CertData0..5.lean` |
| [verify.sh](verify.sh) | 40 | End-to-end clean verification script |

## Author and AI Disclosure

Author: Jing Qian (`Civitasmass`).

Prepared with AI assistance (mathematical exploration, certificate construction, and Lean 4 formalization); all statements and verification outputs were directed and checked by the author.

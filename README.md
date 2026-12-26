# Quantum Tensor qLDPC (`QTEQLDPC`): Formalized CSS, Hypergraph-Product, and Bivariate-Bicycle qLDPC Codes with a Structural Interface to Stage I Tensor Networks and Stage IV Isometric Density-Matrix Encodings

**Author:** Edwin Jongsma  
**Stack:** 100% standalone Lean 4 (`v4.35.0-rc2`) + Mathlib (`0 sorry` in `Solution.lean`, zero external Lean imports beyond Mathlib, zero linter suppressions under `-DwarningAsError=true`, standard axioms `[propext, Quot.sound, Classical.choice]` only).

## Overview

This repository provides a self-contained Lean 4 + Mathlib formalization of **5 public theorems** under `namespace QTEQLDPC` unifying finite-dimensional binary CSS codes (`H_X * H_Zᵀ = 0` over `ZMod 2`), Tillich–Zémor Hypergraph-Product (HGP) qLDPC codes, general commuting-matrix two-block (generalized / Bivariate-Bicycle) CSS architectures, exact CSS erasure recovery and the Bravyi–Terhal CSS Cleaning Lemma, and a formal structural interface to Stage IV isometric density-matrix encodings (`IsIsometry`, `IsDensityMatrix`) and Stage I 4-boundary tensor-network min-cut geometry (`TensorNetwork`, `homologousCuts`, `tnCutEdges`, `rtMinCutArea`, carried forward verbatim from Stage I `quantum-tensor-entropy-palomar` / `PALOMAR-2026-12-22-000047`).

## Formalized Theorems (`namespace QTEQLDPC`)

All 5 public theorems in [Challenge.lean](Challenge.lean) are proved in [Solution.lean](Solution.lean) (BFS-pruned standalone module, 145 declarations) and listed in [comparator.json](comparator.json).

| Manuscript Ref | Lean 4 Identifier (`QTEQLDPC.*`) | Exact Hypotheses & Verified Conclusions |
|---|---|---|
| **Theorem 3.1** | `QTEQLDPC.css_algebra_and_logical_dim_symmetry` | For any finite types `n, mx, mz` and any `CSSCode n mx mz` (`C.HX * C.HZ.transpose = 0` over `ZMod 2`): `binRowSpace C.HX ≤ binKer C.HZ`, `binRowSpace C.HZ ≤ binKer C.HX`, `binRank C.HX + binRank C.HZ ≤ Fintype.card n`, `cssLogicalDimZ C = Fintype.card n - binRank C.HX - binRank C.HZ`, and `cssLogicalDimX C = cssLogicalDimZ C`. |
| **Theorem 3.2** | `QTEQLDPC.hgp_qldpc_ldpc_and_kunneth_dim` | For any finite binary matrices `H₁ : Matrix m₁ n₁ (ZMod 2)` and `H₂ : Matrix m₂ n₂ (ZMod 2)`: `hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0`; for all `r₁ c₁ r₂ c₂ : ℕ` with `maxRowWeight H₁ ≤ r₁`, `maxColWeight H₁ ≤ c₁`, `maxRowWeight H₂ ≤ r₂`, `maxColWeight H₂ ≤ c₂`, `IsLDPC C (max (r₂ + c₁) (r₁ + c₂)) (max (c₂ + r₁) (c₁ + r₂))`; and exact Künneth logical dimension `cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ + classicalDim H₁.transpose * classicalDim H₂.transpose`. |
| **Theorem 3.3** | `QTEQLDPC.bivariate_bicycle_and_hgp_benchmarks` | **(1)** General commuting-matrix Bivariate-Bicycle CSS construction: for any finite `N` and `A, B : Matrix N N (ZMod 2)` with `A * B = B * A`, `bbHX A B * (bbHZ A B).transpose = 0` and for all `wA wB : ℕ` with `maxRowWeight`/`maxColWeight` of `A ≤ wA` and of `B ≤ wB`, `IsLDPC C (wA + wB) (wA + wB)`. **(2)** Concrete `HGP(rep3H, rep3H)` surface-code benchmark: `13` physical qubits, `IsLDPC C3 4 4` (upper bound; exact weights `(4, 2)`), `cssLogicalDimZ C3 = 1`. **(3)** Concrete `HGP(hamming7H, hamming7H)` Hamming-product benchmark: `58` physical qubits, `IsLDPC C7 8 8` (upper bound; exact weights `(7, 4)`), `cssLogicalDimZ C7 = 16`. |
| **Theorem 3.4** | `QTEQLDPC.css_erasure_recovery_and_cleaning_lemma` | For any finite `CSSCode n mx mz`: **(1)** Exact CSS erasure recovery: for all `d : ℕ`, `E : Finset n` with `HasZDistanceAtLeast C d` and `E.card < d`, any `e₁, e₂ : n → ZMod 2` supported in `E` with `C.HZ.mulVec e₁ = C.HZ.mulVec e₂` satisfy `e₁ - e₂ ∈ binRowSpace C.HX`. **(2)** Bravyi–Terhal CSS Cleaning Lemma: for any `A : Finset n` supporting no nontrivial Z-logical operator (`∀ v ∈ binKer C.HZ, binSupport v ⊆ A → v ∈ binRowSpace C.HX`), every `u ∈ binKer C.HX` admits `s ∈ binRowSpace C.HZ` such that `∀ j ∈ A, (u + s) j = 0`. |
| **Theorem 3.5** | `QTEQLDPC.css_stage4_isometry_and_stage1_tanner_bridge` | **(1)** Stage IV bridge: for any finite `CSSCode n mx mz`, finite `k_idx`, and family `L : k_idx → (n → ZMod 2)` linearly independent modulo `binRowSpace C.HX` (`∀ ℓ, (∑ i, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0`), `IsIsometry (cssEncodeIsometry C L)` and `cssEncodeIsometry C L * ρ * (cssEncodeIsometry C L).conjTranspose` preserves `IsDensityMatrix`. **(2)** Stage I bridge: for any 4-qubit `CSSCode (Fin 4) mx mz` and boundary region `A : Finset (Fin 4)`, `Function.Injective (cssTannerNet C).bdry` and `∃ C_A ∈ homologousCuts (cssTannerNet C) A` with `rtMinCutArea (cssTannerNet C) A ≤ (tnCutEdges (cssTannerNet C) C_A).card` and every cut edge incident check in `boundaryXChecks C A`. |

## Honest Scope & Literature Attribution

- **Formalized foundational coding-theory baselines (Theorems 3.1–3.4):** Finite-dimensional binary CSS codes and logical dimension symmetry (Calderbank–Shor 1996, Steane 1996), Hypergraph-Product CSS orthogonality, bounded-weight LDPC degree preservation, and the Künneth dimension formula (Tillich–Zémor 2014), commuting-matrix generalized / Bivariate-Bicycle CSS orthogonality and LDPC degree bounds (MacKay–Mitchison–McFadden 2004; Kovalev–Pryadko 2013; Bravyi et al. 2024), exact CSS erasure recovery (Grassl–Beth–Pellizzari 1997), and the Bravyi–Terhal CSS Cleaning Lemma (Bravyi–Terhal 2009) are foundational results of quantum coding theory. This repository provides a self-contained, zero-sorry Lean 4 + Mathlib formalization unifying them over `ZMod 2`.
- **Structural interfaces & certified concrete benchmarks (Theorem 3.3(2)–(3), Theorem 3.5 & Paper Section 4):** Theorem 3.5 connects binary CSS coset-superposition encoding isometries to Stage IV density-matrix predicates (`IsIsometry`, `IsDensityMatrix`, requiring linear independence of `L` modulo `binRowSpace C.HX`; additional membership `L i ∈ binKer C.HZ` is needed if one restricts the encoded image to the `+1` eigenspace of `Z`-stabilizers) and maps 4-qubit (`Fin 4`) CSS X-check Tanner incidence graphs (combinatorial graphs with bond dimension 2 and dummy vertex tensor `1`) to verbatim Stage I tensor-network min-cut definitions (`PALOMAR-2026-12-22-000047`), yielding a valid homologous cut upper bound (not always minimal). Exact per-type (`X` or `Z`) degrees are `(4, 2)` for `HGP(rep3H, rep3H)` and `(7, 4)` for `HGP(hamming7H, hamming7H)`. Section 4 of `paper/main.tex` provides a companion Python $\mathbb{F}_2$-rank and encoding-rate comparison across HGP surface codes and Bivariate-Bicycle codes (including the `[[144, 12]]` Gross code), explicitly separated from the Lean-checked theorems. Wider literature priority beyond the cited references is unknown and not claimed.
- **Outside scope:** Asymptotic minimum-distance lower bounds ($\Omega(\sqrt{n})$ or $\Omega(n)$), fault-tolerant decoding algorithms, circuit-level noise thresholds, and infinite-dimensional operator algebras are outside the scope of this finite-dimensional formalization.

## Relation to Existing Lean Quantum-Information & QEC Libraries

Contemporaneous Lean 4 QEC frameworks—notably **Lean-QEC** (Ehatamm, Lee, Wu, and Tao, `arXiv:2605.16523`) and **QECLean**—formalize full Pauli-group stabilizer semantics, homological chain complexes, and SAT/LRAT kernel-verified minimum distances for industrial Bivariate-Bicycle codes (including the `[[144, 12, 12]]` Gross code), while libraries such as **Tau Ceti** cover finite-dimensional matrix entropy and trace inequalities. By contrast, `QTEQLDPC` is a compact, standalone, Mathlib-only artifact tailored to lightweight binary `ZMod 2` CSS/HGP/BB algebra, Bravyi–Terhal cleaning, and structural interface compatibility with Stage I `TensorNetwork` min-cut records (`PALOMAR-2026-12-22-000047`) and Stage IV `IsIsometry`/`IsDensityMatrix` predicates.

## Verification

Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` (release-candidate toolchain) with Mathlib `v4.35.0-rc2` (`065356127b1dc0016f66b7283ce0ce2c4055aa55`).

- `Challenge.lean` compiles cleanly (5 deliberate theorem-body `sorry` placeholders; `0` `sorry` in definitions).
- `Solution.lean` compiles with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, and **zero** linter suppressions).
- All 5 public theorems in `comparator.json` depend strictly on Lean's three core axioms (`[propext, Quot.sound, Classical.choice]`).

## License

MIT License — Copyright (c) 2026 Edwin Jongsma. See [LICENSE](LICENSE).

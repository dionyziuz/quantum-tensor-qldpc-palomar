module

public import Mathlib

/-!
# Quantum Tensor qLDPC (`QTEQLDPC`): Formalized CSS, Hypergraph-Product, and
# Bivariate-Bicycle qLDPC Codes with a Structural Interface to Stage I Tensor Networks
# and Stage IV Isometric Density-Matrix Encodings

Standalone Lean 4 + Mathlib formalization of 5 theorems under `namespace QTEQLDPC`:

- **Theorem 3.1 (`QTEQLDPC.css_algebra_and_logical_dim_symmetry`):**
  For any finite `CSSCode n mx mz` (`H_X * H_Zᵀ = 0` over `ZMod 2`):
  `binRowSpace C.HX ≤ binKer C.HZ`, `binRowSpace C.HZ ≤ binKer C.HX`,
  `binRank C.HX + binRank C.HZ ≤ Fintype.card n`,
  `cssLogicalDimZ C = Fintype.card n - binRank C.HX - binRank C.HZ`, and
  `cssLogicalDimX C = cssLogicalDimZ C`.
- **Theorem 3.2 (`QTEQLDPC.hgp_qldpc_ldpc_and_kunneth_dim`):**
  Tillich-Zemor Hypergraph Product (HGP) qLDPC theorem: for any finite binary matrices
  `H₁ : Matrix m₁ n₁ (ZMod 2)` and `H₂ : Matrix m₂ n₂ (ZMod 2)`, `hgpHX H₁ H₂` and
  `hgpHZ H₁ H₂` satisfy exact CSS orthogonality; for all `r₁ c₁ r₂ c₂ : ℕ` with
  `maxRowWeight H₁ ≤ r₁`, `maxColWeight H₁ ≤ c₁`, `maxRowWeight H₂ ≤ r₂`, and
  `maxColWeight H₂ ≤ c₂`, the resulting code preserves bounded-weight LDPC check and
  per-type qubit degrees `IsLDPC C (max (r₂ + c₁) (r₁ + c₂)) (max (c₂ + r₁) (c₁ + r₂))`;
  and satisfies the exact Kunneth logical dimension formula
  `cssLogicalDimZ C = classicalDim H₁ * classicalDim H₂ + classicalDim H₁ᵀ * classicalDim H₂ᵀ`.
- **Theorem 3.3 (`QTEQLDPC.bivariate_bicycle_and_hgp_benchmarks`):**
  (1) General commuting-matrix two-block (generalized / Bivariate-Bicycle) CSS construction:
      for any finite commuting binary matrices `A * B = B * A`, `bbHX A B = [A | B]` and
      `bbHZ A B = [Bᵀ | Aᵀ]` satisfy exact CSS orthogonality and `IsLDPC C (wA + wB) (wA + wB)`
      whenever `A, B` have row/column weights `≤ wA, wB`.
  (2) Certified `[[13, 1]]` surface-code HGP benchmark:
      `HGP(rep3H, rep3H)` gives `13` physical qubits, `IsLDPC C3 4 4` (upper bound; exact
      per-type weights `(4, 2)`), and `cssLogicalDimZ C3 = 1`.
  (3) Certified `[[58, 16]]` Hamming-product HGP benchmark:
      `HGP(hamming7H, hamming7H)` gives `58` physical qubits, `IsLDPC C7 8 8` (upper bound;
      exact per-type weights `(7, 4)`), and `cssLogicalDimZ C7 = 16`.
- **Theorem 3.4 (`QTEQLDPC.css_erasure_recovery_and_cleaning_lemma`):**
  For any finite `CSSCode n mx mz`:
  (1) Exact CSS erasure recovery (Grassl-Beth-Pellizzari 1997): if `HasZDistanceAtLeast C d`
      and `E.card < d`, then any two errors supported in `E` with identical `H_Z`-syndrome
      differ by an element of `binRowSpace C.HX`.
  (2) Bravyi-Terhal CSS Cleaning Lemma (Bravyi-Terhal 2009): for any subset `A : Finset n`
      supporting no nontrivial element of `binKer C.HZ \ binRowSpace C.HX`, every
      `u ∈ binKer C.HX` admits an `s ∈ binRowSpace C.HZ` such that `u + s` vanishes on `A`.
  (Convention note: `HasZDistanceAtLeast` and `cssLogicalDimZ` are named after the `C.HZ`
  parity-check kernel `binKer C.HZ / binRowSpace C.HX`; all statements hold symmetrically
  under `HX ↔ HZ` over `ZMod 2`.)
- **Theorem 3.5 (`QTEQLDPC.css_stage4_isometry_and_stage1_tanner_bridge`):**
  Structural interface connecting binary CSS codes (`CSSCode`) to Stage IV (`IsIsometry`,
  `IsDensityMatrix`) and Stage I (`TensorNetwork`, `homologousCuts`, `tnCutEdges`,
  `rtMinCutArea`, carried forward verbatim from `PALOMAR-2026-12-22-000047`):
  (1) For any finite `CSSCode n mx mz` and family `L : k_idx → (n → ZMod 2)` linearly
      independent modulo `binRowSpace C.HX`, `cssEncodeIsometry C L` satisfies `IsIsometry`
      and maps every logical `IsDensityMatrix ρ` to a physical `IsDensityMatrix` (additional
      membership `L i ∈ binKer C.HZ` is needed if one restricts the encoded image to the `+1`
      eigenspace of `Z`-stabilizers).
  (2) For any 4-qubit `CSSCode (Fin 4) mx mz` and boundary region `A : Finset (Fin 4)`,
      `(cssTannerNet C).bdry` is injective and there exists a homologous cut
      `C_A ∈ homologousCuts (cssTannerNet C) A` on the combinatorial `X`-check Tanner graph
      (bond dimension `2`, dummy vertex tensor `1`) with
      `rtMinCutArea (cssTannerNet C) A ≤ (tnCutEdges (cssTannerNet C) C_A).card` and every
      check incident to a cut edge of `C_A` belonging to `boundaryXChecks C A`.

Honest Attribution & Scope: Theorems 3.1-3.4 formalize foundational finite-dimensional
binary coding-theory results (Calderbank-Shor 1996, Steane 1996, Grassl-Beth-Pellizzari 1997,
Bravyi-Terhal 2009, Kovalev-Pryadko 2013, Tillich-Zemor 2014, Bravyi et al. 2024). Wider
literature priority beyond the cited references is unknown and not claimed.
-/

@[expose] public section

namespace QTEQLDPC

open scoped BigOperators ComplexOrder Matrix


structure TensorNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : Fin 4 → ℕ) where
  bdry : Fin 4 → V
  src : E → V
  dst : E → V
  bondDim : E → ℕ
  bondDim_pos : ∀ e, 0 < bondDim e
  vertex : (v : V) → ((e : E) → Fin (bondDim e)) → ((s : Fin 4) → Fin (d s)) → ℂ
  vertex_local : ∀ v α₁ α₂ x₁ x₂,
    (∀ e, src e = v ∨ dst e = v → α₁ e = α₂ e) →
    (∀ s, bdry s = v → x₁ s = x₂ s) →
    vertex v α₁ x₁ = vertex v α₂ x₂

def tnCutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (N.src e ∈ C ∧ N.dst e ∉ C) ∨ (N.src e ∉ C ∧ N.dst e ∈ C))

def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : ℕ :=
  ∏ e ∈ tnCutEdges N C, N.bondDim e

def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : Set (Finset V) :=
  { C : Finset V | ∀ s : Fin 4, N.bdry s ∈ C ↔ s ∈ L }

noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : ℝ :=
  sInf ((fun C => Real.log (rtCutBond N C : ℝ) / Real.log 2) '' homologousCuts N L)

def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧
  (∀ v : n → ℂ, 0 ≤ (dotProduct (star v) (ρ.mulVec v)).re) ∧
  Matrix.trace ρ = 1

def IsIsometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) : Prop :=
  V.conjTranspose * V = 1

def hammingWeight {n : Type*} [Fintype n] (v : n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def maxRowWeight {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) : ℕ :=
  Finset.univ.sup (fun i : m => hammingWeight (fun j : n => H i j))

def maxColWeight {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) : ℕ :=
  Finset.univ.sup (fun j : n => hammingWeight (fun i : m => H i j))

noncomputable def binRank {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : ℕ :=
  H.rank

def binKer {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.ker H.mulVecLin

def binRowSpace {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.range H.transpose.mulVecLin

noncomputable def classicalDim {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (binKer H)

structure CSSCode (n mx mz : Type*) [Fintype n] [Fintype mx] [Fintype mz] where
  HX : Matrix mx n (ZMod 2)
  HZ : Matrix mz n (ZMod 2)
  orth : HX * HZ.transpose = 0

def IsLDPC {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (w q : ℕ) : Prop :=
  maxRowWeight C.HX ≤ w ∧ maxRowWeight C.HZ ≤ w ∧
    maxColWeight C.HX ≤ q ∧ maxColWeight C.HZ ≤ q

noncomputable def cssLogicalDimZ {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HZ) - Module.finrank (ZMod 2) (binRowSpace C.HX)

noncomputable def cssLogicalDimX {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) : ℕ :=
  Module.finrank (ZMod 2) (binKer C.HX) - Module.finrank (ZMod 2) (binRowSpace C.HZ)

def HasZDistanceAtLeast {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  ∀ v : n → ZMod 2, v ∈ binKer C.HZ → v ∉ binRowSpace C.HX → d ≤ hammingWeight v

def binKron {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ (ZMod 2)) (B : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (m₁ × m₂) (n₁ × n₂) (ZMod 2) :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => A i₁ j₁ * B i₂ j₂

def binHoriz {m n₁ n₂ : Type*}
    (A : Matrix m n₁ (ZMod 2)) (B : Matrix m n₂ (ZMod 2)) :
    Matrix m (n₁ ⊕ n₂) (ZMod 2) :=
  Matrix.of fun i j => Sum.elim (fun j₁ => A i j₁) (fun j₂ => B i j₂) j

def hgpHX {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (ZMod 2) :=
  binHoriz (binKron (1 : Matrix n₁ n₁ (ZMod 2)) H₂)
           (binKron H₁.transpose (1 : Matrix m₂ m₂ (ZMod 2)))

def hgpHZ {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₂] [DecidableEq m₁]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (ZMod 2) :=
  binHoriz (binKron H₁ (1 : Matrix n₂ n₂ (ZMod 2)))
           (binKron (1 : Matrix m₁ m₁ (ZMod 2)) H₂.transpose)

def bbHX {N : Type*} (A B : Matrix N N (ZMod 2)) : Matrix N (N ⊕ N) (ZMod 2) :=
  binHoriz A B

def bbHZ {N : Type*} (A B : Matrix N N (ZMod 2)) : Matrix N (N ⊕ N) (ZMod 2) :=
  binHoriz B.transpose A.transpose

def rep3H : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  !![1, 1, 0;
     0, 1, 1]

def hamming7H : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

def binSupport {n : Type*} [Fintype n] (v : n → ZMod 2) : Finset n :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def boundaryXChecks {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n) : Finset mx :=
  open Classical in
  Finset.univ.filter (fun i =>
    (∃ j ∈ A, C.HX i j ≠ 0) ∧ (∃ j ∉ A, C.HX i j ≠ 0))

noncomputable def cssEncodeIsometry {n mx mz k_idx : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype k_idx] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)) :
    Matrix (n → ZMod 2) (k_idx → ZMod 2) ℂ :=
  open Classical in
  let SX : Finset (n → ZMod 2) := Finset.univ.filter (fun v => v ∈ binRowSpace C.HX)
  Matrix.of fun x ℓ =>
    if x - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX then
      ((Real.sqrt (SX.card : ℝ))⁻¹ : ℂ)
    else 0

def cssTannerNet {mx mz : Type*} [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode (Fin 4) mx mz) :
    TensorNetwork (Fin 4 ⊕ mx) {e : Fin 4 × mx // C.HX e.2 e.1 ≠ 0} (fun _ => 2) where
  bdry := Sum.inl
  src e := Sum.inl e.1.1
  dst e := Sum.inr e.1.2
  bondDim _ := 2
  bondDim_pos _ := by norm_num
  vertex _ _ _ := 1
  vertex_local _ _ _ _ _ _ _ := rfl

theorem css_algebra_and_logical_dim_symmetry :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      binRowSpace C.HX ≤ binKer C.HZ ∧
      binRowSpace C.HZ ≤ binKer C.HX ∧
      binRank C.HX + binRank C.HZ ≤ Fintype.card n ∧
      cssLogicalDimZ C = Fintype.card n - binRank C.HX - binRank C.HZ ∧
      cssLogicalDimX C = cssLogicalDimZ C := by
  sorry

theorem hgp_qldpc_ldpc_and_kunneth_dim :
    ∀ {m₁ n₁ m₂ n₂ : Type}
      [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
      [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
      (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)),
      ∃ (orth : hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0),
        let C : CSSCode ((n₁ × n₂) ⊕ (m₁ × m₂)) (n₁ × m₂) (m₁ × n₂) :=
          ⟨hgpHX H₁ H₂, hgpHZ H₁ H₂, orth⟩
        (∀ r₁ c₁ r₂ c₂ : ℕ,
          maxRowWeight H₁ ≤ r₁ → maxColWeight H₁ ≤ c₁ →
          maxRowWeight H₂ ≤ r₂ → maxColWeight H₂ ≤ c₂ →
          IsLDPC C (max (r₂ + c₁) (r₁ + c₂)) (max (c₂ + r₁) (c₁ + r₂))) ∧
        cssLogicalDimZ C =
          classicalDim H₁ * classicalDim H₂ +
            classicalDim H₁.transpose * classicalDim H₂.transpose := by
  sorry

theorem bivariate_bicycle_and_hgp_benchmarks :
    (∀ {N : Type} [Fintype N] [DecidableEq N] (A B : Matrix N N (ZMod 2)),
        A * B = B * A →
        ∃ (orth : bbHX A B * (bbHZ A B).transpose = 0),
          let C : CSSCode (N ⊕ N) N N := ⟨bbHX A B, bbHZ A B, orth⟩
          (∀ wA wB : ℕ,
            maxRowWeight A ≤ wA → maxRowWeight B ≤ wB →
            maxColWeight A ≤ wA → maxColWeight B ≤ wB →
            IsLDPC C (wA + wB) (wA + wB))) ∧
    (∃ (orth3 : hgpHX rep3H rep3H * (hgpHZ rep3H rep3H).transpose = 0),
        let C3 : CSSCode ((Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)) (Fin 3 × Fin 2) (Fin 2 × Fin 3) :=
          ⟨hgpHX rep3H rep3H, hgpHZ rep3H rep3H, orth3⟩
        Fintype.card ((Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)) = 13 ∧
        IsLDPC C3 4 4 ∧
        cssLogicalDimZ C3 = 1) ∧
    (∃ (orth7 : hgpHX hamming7H hamming7H * (hgpHZ hamming7H hamming7H).transpose = 0),
        let C7 : CSSCode ((Fin 7 × Fin 7) ⊕ (Fin 3 × Fin 3)) (Fin 7 × Fin 3) (Fin 3 × Fin 7) :=
          ⟨hgpHX hamming7H hamming7H, hgpHZ hamming7H hamming7H, orth7⟩
        Fintype.card ((Fin 7 × Fin 7) ⊕ (Fin 3 × Fin 3)) = 58 ∧
        IsLDPC C7 8 8 ∧
        cssLogicalDimZ C7 = 16) := by
  sorry

theorem css_erasure_recovery_and_cleaning_lemma :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      (∀ (d : ℕ) (E : Finset n),
        HasZDistanceAtLeast C d → E.card < d →
        ∀ e₁ e₂ : n → ZMod 2,
          binSupport e₁ ⊆ E → binSupport e₂ ⊆ E →
          C.HZ.mulVec e₁ = C.HZ.mulVec e₂ →
          e₁ - e₂ ∈ binRowSpace C.HX) ∧
      (∀ (A : Finset n),
        (∀ v : n → ZMod 2, v ∈ binKer C.HZ → binSupport v ⊆ A → v ∈ binRowSpace C.HX) →
        ∀ u : n → ZMod 2, u ∈ binKer C.HX →
          ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0) := by
  sorry

theorem css_stage4_isometry_and_stage1_tanner_bridge :
    (∀ {n mx mz k_idx : Type}
        [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        [Fintype k_idx] [DecidableEq k_idx]
        (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)),
        (∀ ℓ : k_idx → ZMod 2, (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0) →
        IsIsometry (cssEncodeIsometry C L) ∧
        ∀ ρ : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ,
          IsDensityMatrix ρ →
          IsDensityMatrix
            (cssEncodeIsometry C L * ρ * (cssEncodeIsometry C L).conjTranspose)) ∧
    (∀ {mx mz : Type} [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
        (C : CSSCode (Fin 4) mx mz) (A : Finset (Fin 4)),
        Function.Injective (cssTannerNet C).bdry ∧
        ∃ C_A : Finset (Fin 4 ⊕ mx),
          C_A ∈ homologousCuts (cssTannerNet C) A ∧
          rtMinCutArea (cssTannerNet C) A ≤ ((tnCutEdges (cssTannerNet C) C_A).card : ℝ) ∧
          ∀ e ∈ tnCutEdges (cssTannerNet C) C_A, e.1.2 ∈ boundaryXChecks C A) := by
  sorry


end QTEQLDPC

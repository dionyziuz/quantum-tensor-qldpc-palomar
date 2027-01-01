module

public import Mathlib

/-!
MIT License — Copyright (c) 2026 Edwin Jongsma.
Standalone Lean 4 + Mathlib proofs for `namespace QTEQLDPC`.
Carries forward verbatim Stage IV density-matrix/isometry predicates
(`IsDensityMatrix`, `IsIsometry`).
-/

@[expose] public section

namespace QTEQLDPC

open scoped BigOperators ComplexOrder Matrix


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

def HasXDistanceAtLeast {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  ∀ v : n → ZMod 2, v ∈ binKer C.HX → v ∉ binRowSpace C.HZ → d ≤ hammingWeight v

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

def pauliPhase {n : Type*} [Fintype n] (z x : n → ZMod 2) : ℂ :=
  if dotProduct z x = 0 then 1 else -1

def pauliOp {n : Type*} [Fintype n] [DecidableEq n]
    (eX eZ : n → ZMod 2) : Matrix (n → ZMod 2) (n → ZMod 2) ℂ :=
  Matrix.of fun x y =>
    if x = y + eX then pauliPhase eZ y else 0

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

private lemma aux_range_HX_transpose_le_ker_HZ
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (HX : Matrix m₁ n (ZMod 2)) (HZ : Matrix m₂ n (ZMod 2))
    (horth : HX * HZ.transpose = 0) :
    LinearMap.range HX.transpose.mulVecLin ≤ LinearMap.ker HZ.mulVecLin := by
  intro v hv
  rcases hv with ⟨y, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
  have h1 : HZ * HX.transpose = 0 := by
    have h2 := congrArg Matrix.transpose horth
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h2
    exact h2
  rw [h1, Matrix.zero_mulVec]

private lemma aux_rank_add_finrank_ker_field
    {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n K) :
    H.rank + Module.finrank K (LinearMap.ker H.mulVecLin) = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  exact h

private lemma aux_rank_add_finrank_ker
    {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) :
    H.rank + Module.finrank (ZMod 2) (LinearMap.ker H.mulVecLin) = Fintype.card n :=
  aux_rank_add_finrank_ker_field H

private lemma aux_finrank_range_transpose_eq_rank
    {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range H.transpose.mulVecLin) = H.rank := by
  exact Matrix.rank_transpose H

private lemma aux_rank_HX_add_rank_HZ_le
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (HX : Matrix m₁ n (ZMod 2)) (HZ : Matrix m₂ n (ZMod 2))
    (horth : HX * HZ.transpose = 0) :
    HX.rank + HZ.rank ≤ Fintype.card n := by
  have hle : LinearMap.range HX.transpose.mulVecLin ≤ LinearMap.ker HZ.mulVecLin :=
    aux_range_HX_transpose_le_ker_HZ HX HZ horth
  have hfin : Module.finrank (ZMod 2) (LinearMap.range HX.transpose.mulVecLin) ≤
      Module.finrank (ZMod 2) (LinearMap.ker HZ.mulVecLin) :=
    Submodule.finrank_mono hle
  rw [aux_finrank_range_transpose_eq_rank] at hfin
  have hker := aux_rank_add_finrank_ker HZ
  omega

private lemma aux_finrank_ker_sub_rowSpace
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (HX : Matrix m₁ n (ZMod 2)) (HZ : Matrix m₂ n (ZMod 2))
    (horth : HX * HZ.transpose = 0) :
    Module.finrank (ZMod 2) (LinearMap.ker HZ.mulVecLin) -
      Module.finrank (ZMod 2) (LinearMap.range HX.transpose.mulVecLin) =
    Fintype.card n - HX.rank - HZ.rank := by
  rw [aux_finrank_range_transpose_eq_rank]
  have hker := aux_rank_add_finrank_ker HZ
  have hle := aux_rank_HX_add_rank_HZ_le HX HZ horth
  omega

private lemma aux_finrank_range_add_ker_field {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m n K) :
    Module.finrank K (LinearMap.range (Matrix.mulVecLin H)) +
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin H)) = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin H)
  rw [Module.finrank_pi K] at h
  exact h

private lemma aux_finrank_range_add_ker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin H)) +
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin H)) = Fintype.card n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact aux_finrank_range_add_ker_field H

private lemma aux_dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (y : m → ZMod 2) (v : n → ZMod 2) :
    dotProduct (H.transpose.mulVec y) v = dotProduct y (H.mulVec v) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private def aux_orthSubmodule {n : Type*} [Fintype n]
    (S : Submodule (ZMod 2) (n → ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := {v | ∀ w ∈ S, dotProduct v w = 0}
  zero_mem' := fun w _ => zero_dotProduct w
  add_mem' := fun {u v} hu hv w hw => by
    rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  smul_mem' := fun c {v} hv w hw => by
    have h : dotProduct (c • v) w = c * dotProduct v w := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [h, hv w hw, mul_zero]

private lemma aux_orth_range_transpose_eq_ker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) :
    aux_orthSubmodule (LinearMap.range (Matrix.mulVecLin H.transpose)) =
      LinearMap.ker (Matrix.mulVecLin H) := by
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have h1 := hv (H.transpose.mulVec (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
    rw [dotProduct_comm, aux_dotProduct_mulVec_transpose] at h1
    simpa [dotProduct, Pi.single_apply, ite_mul] using h1
  · intro hv w hw
    rcases hw with ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [dotProduct_comm, Matrix.mulVecLin_apply, aux_dotProduct_mulVec_transpose, hv,
      dotProduct_zero]

private def aux_dotLin_field {K : Type*} [Field K] {n : Type*} [Fintype n] (v : n → K) :
    (n → K) →ₗ[K] K where
  toFun w := dotProduct v w
  map_add' w₁ w₂ := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by simp [dotProduct, Finset.mul_sum, mul_left_comm]

private def aux_orthSubmodule_field {K : Type*} [Field K] {n : Type*} [Fintype n]
    (S : Submodule K (n → K)) : Submodule K (n → K) where
  carrier := {v | ∀ w ∈ S, dotProduct v w = 0}
  zero_mem' := fun w _ => zero_dotProduct w
  add_mem' := fun {u v} hu hv w hw => by
    rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  smul_mem' := fun c {v} hv w hw => by
    have h : dotProduct (c • v) w = c * dotProduct v w := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [h, hv w hw, mul_zero]

private lemma aux_finrank_add_finrank_orth_field {K : Type*} [Field K] {n : Type*}
    [Fintype n] [DecidableEq n]
    (S : Submodule K (n → K)) :
    Module.finrank K S + Module.finrank K (aux_orthSubmodule_field S) = Fintype.card n := by
  let b := Module.finBasis K S
  let Φ : (n → K) →ₗ[K] (Fin (Module.finrank K S) → K) :=
    { toFun := fun v i => dotProduct v (b i).1
      map_add' := fun v₁ v₂ => by
        ext i
        simp [dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp [dotProduct, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker Φ = aux_orthSubmodule_field S := by
    ext v
    constructor
    · intro hv w hw
      rw [LinearMap.mem_ker] at hv
      let c := b.repr ⟨w, hw⟩
      have hw' : (⟨w, hw⟩ : S) = ∑ i, c i • b i := (b.sum_repr ⟨w, hw⟩).symm
      have hw_val : w = ∑ i, c i • (b i).1 := by
        have h := congrArg S.subtype hw'
        simpa only [Submodule.coe_subtype, map_sum, map_smul] using h
      calc
        dotProduct v w = aux_dotLin_field v w := rfl
        _ = aux_dotLin_field v (∑ i, c i • (b i).1) := congrArg (aux_dotLin_field v) hw_val
        _ = ∑ i, c i * aux_dotLin_field v (b i).1 := by
          simp [map_sum, map_smul]
        _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : aux_dotLin_field v (b i).1 = 0 := congrFun hv i
          rw [hi, mul_zero]
    · intro hv
      rw [LinearMap.mem_ker]
      ext i
      exact hv (b i).1 (b i).2
  have hsurj : Function.Surjective Φ := by
    intro f
    rcases Submodule.exists_isCompl S with ⟨T, hST⟩
    let g : (n → K) →ₗ[K] K :=
      (b.constr K f).comp (Submodule.projectionOnto S T hST)
    refine ⟨fun j => g (Pi.single j 1), ?_⟩
    ext i
    have hbi : (b i).1 = ∑ j : n, (b i).1 j • Pi.single j (1 : K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hdot : dotProduct (fun j => g (Pi.single j 1)) (b i).1 = g (b i).1 := by
      conv_rhs => rw [hbi]
      simp [dotProduct, map_sum, map_smul, mul_comm]
    change dotProduct (fun j => g (Pi.single j 1)) (b i).1 = f i
    rw [hdot]
    change (b.constr K f) (Submodule.projectionOnto S T hST (b i).1) = f i
    rw [Submodule.projectionOnto_apply_left hST (b i)]
    exact b.constr_basis K f i
  have hr : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hr, hker, finrank_top, Module.finrank_pi K, Module.finrank_pi K,
    Fintype.card_fin] at hdim
  exact hdim

private def aux_rowInSub (α : Type*) {β : Type*} (V₂ : Submodule (ZMod 2) (β → ZMod 2)) :
    Submodule (ZMod 2) (α × β → ZMod 2) where
  carrier := { X | ∀ a : α, (fun b => X (a, b)) ∈ V₂ }
  add_mem' hx hy a := V₂.add_mem (hx a) (hy a)
  zero_mem' _ := V₂.zero_mem
  smul_mem' c _ hx a := V₂.smul_mem c (hx a)

private def aux_colInSub {α : Type*} (β : Type*) (V₁ : Submodule (ZMod 2) (α → ZMod 2)) :
    Submodule (ZMod 2) (α × β → ZMod 2) where
  carrier := { X | ∀ b : β, (fun a => X (a, b)) ∈ V₁ }
  add_mem' hx hy b := V₁.add_mem (hx b) (hy b)
  zero_mem' _ := V₁.zero_mem
  smul_mem' c _ hx b := V₁.smul_mem c (hx b)

private def aux_rowInSub_field {K : Type*} [Field K] (α : Type*) {β : Type*}
    (V₂ : Submodule K (β → K)) : Submodule K (α × β → K) where
  carrier := { X | ∀ a : α, (fun b => X (a, b)) ∈ V₂ }
  add_mem' hx hy a := V₂.add_mem (hx a) (hy a)
  zero_mem' _ := V₂.zero_mem
  smul_mem' c _ hx a := V₂.smul_mem c (hx a)

private def aux_colInSub_field {K : Type*} [Field K] {α : Type*} (β : Type*)
    (V₁ : Submodule K (α → K)) : Submodule K (α × β → K) where
  carrier := { X | ∀ b : β, (fun a => X (a, b)) ∈ V₁ }
  add_mem' hx hy b := V₁.add_mem (hx b) (hy b)
  zero_mem' _ := V₁.zero_mem
  smul_mem' c _ hx b := V₁.smul_mem c (hx b)

private lemma aux_finrank_rowInSub_field {K : Type*} [Field K] (α : Type*) {β : Type*}
    [Fintype α] [Fintype β] (V₂ : Submodule K (β → K)) :
    Module.finrank K (aux_rowInSub_field α V₂) =
      Fintype.card α * Module.finrank K V₂ := by
  let e : aux_rowInSub_field α V₂ ≃ₗ[K] (α → V₂) :=
    { toFun := fun X a => ⟨fun b => X.1 (a, b), X.2 a⟩
      invFun := fun f => ⟨fun p => (f p.1).1 p.2, fun a => (f a).2⟩
      left_inv := fun X => by ext ⟨a, b⟩; rfl
      right_inv := fun f => by ext a b; rfl
      map_add' := fun X Y => by ext a b; rfl
      map_smul' := fun c X => by ext a b; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma aux_finrank_rowInSub (α : Type*) {β : Type*} [Fintype α] [Fintype β]
    (V₂ : Submodule (ZMod 2) (β → ZMod 2)) :
    Module.finrank (ZMod 2) (aux_rowInSub α V₂) =
      Fintype.card α * Module.finrank (ZMod 2) V₂ :=
  aux_finrank_rowInSub_field (K := ZMod 2) α V₂

private lemma aux_finrank_colInSub_field {K : Type*} [Field K] {α : Type*} (β : Type*)
    [Fintype α] [Fintype β] (V₁ : Submodule K (α → K)) :
    Module.finrank K (aux_colInSub_field β V₁) =
      Fintype.card β * Module.finrank K V₁ := by
  let e : aux_colInSub_field β V₁ ≃ₗ[K] (β → V₁) :=
    { toFun := fun X b => ⟨fun a => X.1 (a, b), X.2 b⟩
      invFun := fun f => ⟨fun p => (f p.2).1 p.1, fun b => (f b).2⟩
      left_inv := fun X => by ext ⟨a, b⟩; rfl
      right_inv := fun f => by ext b a; rfl
      map_add' := fun X Y => by ext b a; rfl
      map_smul' := fun c X => by ext b a; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma aux_finrank_colInSub {α : Type*} (β : Type*) [Fintype α] [Fintype β]
    (V₁ : Submodule (ZMod 2) (α → ZMod 2)) :
    Module.finrank (ZMod 2) (aux_colInSub β V₁) =
      Fintype.card β * Module.finrank (ZMod 2) V₁ :=
  aux_finrank_colInSub_field (K := ZMod 2) β V₁

private lemma aux_finrank_rowInSub_inf_colInSub_field {K : Type*} [Field K] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (V₁ : Submodule K (α → K)) (V₂ : Submodule K (β → K)) :
    Module.finrank K (aux_rowInSub_field α V₂ ⊓ aux_colInSub_field β V₁ : Submodule K (α × β → K)) =
      Module.finrank K V₁ * Module.finrank K V₂ := by
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  let Φ : (Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K) →ₗ[K]
      (α × β → K) :=
    { toFun := fun c p => ∑ i, ∑ j, c (i, j) * (b₁ i).1 p.1 * (b₂ j).1 p.2
      map_add' := fun c₁ c₂ => by
        ext ⟨a, b⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext ⟨a, b⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    suffices h0 : ∀ c, Φ c = 0 → c = 0 by
      intro c₁ c₂ h
      rw [← sub_eq_zero]
      exact h0 (c₁ - c₂) (by rw [map_sub, h]; exact sub_self _)
    intro c hc
    have h_inner : ∀ a j, ∑ i, c (i, j) * (b₁ i).1 a = 0 := by
      intro a
      have hlin : ∑ j, (∑ i, c (i, j) * (b₁ i).1 a) • b₂ j = 0 := by
        apply Subtype.ext
        ext b
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        have hcab : Φ c (a, b) = 0 := congrFun hc (a, b)
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hcab
        rw [Finset.sum_comm] at hcab
        simpa [Finset.sum_mul] using hcab
      exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hlin
    ext ⟨i, j⟩
    have hlin1 : ∑ i', c (i', j) • b₁ i' = 0 := by
      apply Subtype.ext
      ext a
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      exact h_inner a j
    exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hlin1 i
  have hΦ_range : LinearMap.range Φ = aux_rowInSub_field α V₂ ⊓ aux_colInSub_field β V₁ := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have : (fun b => Φ c (a, b)) = (∑ j, (∑ i, c (i, j) * (b₁ i).1 a) • b₂ j).1 := by
          ext b
          dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_comm
        rw [this]
        exact (∑ j, (∑ i, c (i, j) * (b₁ i).1 a) • b₂ j).2
      · have : (fun a => Φ c (a, b)) = (∑ i, (∑ j, c (i, j) * (b₂ j).1 b) • b₁ i).1 := by
          ext a
          dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [this]
        exact (∑ i, (∑ j, c (i, j) * (b₂ j).1 b) • b₁ i).2
    · intro X hX
      have hX1 : ∀ a, (fun b => X (a, b)) ∈ V₂ := (Submodule.mem_inf.mp hX).1
      have hX2 : ∀ b, (fun a => X (a, b)) ∈ V₁ := (Submodule.mem_inf.mp hX).2
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl V₂
      let P : (β → K) →ₗ[K] V₂ := V₂.projectionOnto W hW
      let L : Fin (Module.finrank K V₂) → (β → K) →ₗ[K] K :=
        fun j => (b₂.coord j).comp P
      have hL_eq : ∀ a j, L j (fun b => X (a, b)) = b₂.repr ⟨fun b => X (a, b), hX1 a⟩ j := by
        intro a j
        change b₂.coord j (V₂.projectionOnto W hW (↑(⟨fun b => X (a, b), hX1 a⟩ : V₂))) = _
        rw [Submodule.projectionOnto_apply_left, Module.Basis.coord_apply]
      have hg_mem : ∀ j, (fun a => b₂.repr ⟨fun b => X (a, b), hX1 a⟩ j) ∈ V₁ := by
        intro j
        have hdecomp : (fun a => b₂.repr ⟨fun b => X (a, b), hX1 a⟩ j) =
            ∑ b : β, L j (Pi.single b 1) • (fun a => X (a, b)) := by
          ext a
          rw [← hL_eq a j]
          have hrow : (fun b => X (a, b)) = ∑ b : β, X (a, b) • Pi.single b (1 : K) := by
            ext b'
            simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hrow]
          rw [map_sum]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
          refine Finset.sum_congr rfl fun b _ => mul_comm _ _
        rw [hdecomp]
        exact Submodule.sum_mem _ fun b _ => V₁.smul_mem _ (hX2 b)
      let c : Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K :=
        fun p => b₁.repr ⟨fun a => b₂.repr ⟨fun b => X (a, b), hX1 a⟩ p.2, hg_mem p.2⟩ p.1
      refine ⟨c, ?_⟩
      ext ⟨a, b⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∀ j, ∑ i, c (i, j) * (b₁ i).1 a = b₂.repr ⟨fun b' => X (a, b'), hX1 a⟩ j := by
        intro j
        have hs := b₁.sum_repr ⟨fun a' => b₂.repr ⟨fun b' => X (a', b'), hX1 a'⟩ j, hg_mem j⟩
        have ha := congrFun (congrArg Subtype.val hs) a
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at ha
        exact ha
      have h2 : ∑ j, (∑ i, c (i, j) * (b₁ i).1 a) * (b₂ j).1 b = X (a, b) := by
        have hs := b₂.sum_repr ⟨fun b' => X (a, b'), hX1 a⟩
        have hb := congrFun (congrArg Subtype.val hs) b
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hb
        simp only [h1]
        exact hb
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      exact h2
  rw [← hΦ_range, LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, smul_eq_mul, mul_one]

private lemma aux_finrank_rowInSub_inf_colInSub {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (V₁ : Submodule (ZMod 2) (α → ZMod 2)) (V₂ : Submodule (ZMod 2) (β → ZMod 2)) :
    Module.finrank (ZMod 2) (aux_rowInSub α V₂ ⊓ aux_colInSub β V₁ : Submodule (ZMod 2) (α × β → ZMod 2)) =
      Module.finrank (ZMod 2) V₁ * Module.finrank (ZMod 2) V₂ :=
  aux_finrank_rowInSub_inf_colInSub_field (K := ZMod 2) V₁ V₂

private lemma aux_binRank_le_cols {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) :
    binRank H ≤ Fintype.card n := by
  have h := Submodule.finrank_le (LinearMap.range H.transpose.mulVecLin)
  rw [aux_finrank_range_transpose_eq_rank] at h
  simpa [binRank, Matrix.rank, Module.finrank_pi_fintype, Module.finrank_self] using h

private lemma aux_hammingWeight_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α ⊕ β → ZMod 2) :
    hammingWeight f = hammingWeight (f ∘ Sum.inl) + hammingWeight (f ∘ Sum.inr) := by
  classical
  change (Finset.univ.filter (fun x : α ⊕ β => f x ≠ 0)).card =
    (Finset.univ.filter (fun a : α => f (Sum.inl a) ≠ 0)).card +
    (Finset.univ.filter (fun b : β => f (Sum.inr b) ≠ 0)).card
  rw [← Finset.card_disjSum]
  congr 1
  ext x
  cases x <;> simp

private lemma aux_hammingWeight_prod_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (g : β → ZMod 2) :
    hammingWeight (fun p : α × β => if a = p.1 then g p.2 else 0) = hammingWeight g := by
  classical
  change (Finset.univ.filter (fun p : α × β => (if a = p.1 then g p.2 else 0) ≠ 0)).card =
    (Finset.univ.filter (fun b : β => g b ≠ 0)).card
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases h : a = p.1
    · simpa [h] using hp
    · simp [h] at hp
  · intro p₁ hp₁ p₂ hp₂ h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h11 : a = p₁.1 := by by_contra h; simp [h] at hp₁
    have h12 : a = p₂.1 := by by_contra h; simp [h] at hp₂
    exact Prod.ext (h11.symm.trans h12) h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

private lemma aux_hammingWeight_prod_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (b : β) (g : α → ZMod 2) :
    hammingWeight (fun p : α × β => if b = p.2 then g p.1 else 0) = hammingWeight g := by
  classical
  change (Finset.univ.filter (fun p : α × β => (if b = p.2 then g p.1 else 0) ≠ 0)).card =
    (Finset.univ.filter (fun a : α => g a ≠ 0)).card
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_cases h : b = p.2
    · simpa [h] using hp
    · simp [h] at hp
  · intro p₁ hp₁ p₂ hp₂ h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h21 : b = p₁.2 := by by_contra h; simp [h] at hp₁
    have h22 : b = p₂.2 := by by_contra h; simp [h] at hp₂
    exact Prod.ext h1 (h21.symm.trans h22)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨(a, b), by simp [ha], rfl⟩

private lemma aux_finrank_add_finrank_orth {n : Type*} [Fintype n] [DecidableEq n]
    (S : Submodule (ZMod 2) (n → ZMod 2)) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) (aux_orthSubmodule S) =
      Fintype.card n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact aux_finrank_add_finrank_orth_field S

private lemma aux_finrank_range_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin H.transpose)) =
      Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin H)) := by
  have h1 := aux_finrank_add_finrank_orth (LinearMap.range (Matrix.mulVecLin H.transpose))
  rw [aux_orth_range_transpose_eq_ker H] at h1
  have h2 := aux_finrank_range_add_ker H
  omega

private lemma aux_rowWeight_le_maxRowWeight {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (i : m) :
    hammingWeight (fun j => H i j) ≤ maxRowWeight H := by
  exact Finset.le_sup (f := fun r => hammingWeight (fun j => H r j)) (Finset.mem_univ i)

private lemma aux_colWeight_le_maxColWeight {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (j : n) :
    hammingWeight (fun i => H i j) ≤ maxColWeight H := by
  exact Finset.le_sup (f := fun c => hammingWeight (fun i => H i c)) (Finset.mem_univ j)

private lemma aux_hgpHX_mulVec {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : n₁ × n₂ ⊕ m₁ × m₂ → ZMod 2) (p : n₁ × m₂) :
    (hgpHX H₁ H₂).mulVec v p =
      H₂.mulVec (fun b => v (Sum.inl (p.1, b))) p.2 +
      H₁.transpose.mulVec (fun a => v (Sum.inr (a, p.2))) p.1 := by
  rcases p with ⟨i₁, j₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.one_apply, Matrix.transpose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma aux_hgpHZ_mulVec {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2))
    (v : n₁ × n₂ ⊕ m₁ × m₂ → ZMod 2) (p : m₁ × n₂) :
    (hgpHZ H₁ H₂).mulVec v p =
      H₁.mulVec (fun a => v (Sum.inl (a, p.2))) p.1 +
      H₂.transpose.mulVec (fun b => v (Sum.inr (p.1, b))) p.2 := by
  rcases p with ⟨k₁, l₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.one_apply, Matrix.transpose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma aux_range_hgpHX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    LinearMap.range (hgpHX H₁ H₂).mulVecLin =
      aux_rowInSub n₁ (LinearMap.range H₂.mulVecLin) ⊔
        aux_colInSub m₂ (LinearMap.range H₁.transpose.mulVecLin) := by
  ext y
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun p => H₂.mulVec (fun b => v (Sum.inl (p.1, b))) p.2, ?_,
      fun p => H₁.transpose.mulVec (fun a => v (Sum.inr (a, p.2))) p.1, ?_, ?_⟩
    · intro i₁
      exact ⟨fun b => v (Sum.inl (i₁, b)), rfl⟩
    · intro j₂
      exact ⟨fun a => v (Sum.inr (a, j₂)), rfl⟩
    · ext p
      exact (aux_hgpHX_mulVec H₁ H₂ v p).symm
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    choose u hu using hy₁
    choose w hw using hy₂
    refine ⟨Sum.elim (fun p => u p.1 p.2) (fun p => w p.2 p.1), ?_⟩
    ext ⟨i₁, j₂⟩
    change (hgpHX H₁ H₂).mulVec (Sum.elim (fun p => u p.1 p.2) (fun p => w p.2 p.1)) (i₁, j₂) =
      y₁ (i₁, j₂) + y₂ (i₁, j₂)
    rw [aux_hgpHX_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : H₂.mulVec (u i₁) j₂ = y₁ (i₁, j₂) := congrFun (hu i₁) j₂
    have h2 : H₁.transpose.mulVec (w j₂) i₁ = y₂ (i₁, j₂) := congrFun (hw j₂) i₁
    rw [h1, h2]

private lemma aux_range_hgpHZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    LinearMap.range (hgpHZ H₁ H₂).mulVecLin =
      aux_rowInSub m₁ (LinearMap.range H₂.transpose.mulVecLin) ⊔
        aux_colInSub n₂ (LinearMap.range H₁.mulVecLin) := by
  ext y
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun p => H₂.transpose.mulVec (fun b => v (Sum.inr (p.1, b))) p.2, ?_,
      fun p => H₁.mulVec (fun a => v (Sum.inl (a, p.2))) p.1, ?_, ?_⟩
    · intro k₁
      exact ⟨fun b => v (Sum.inr (k₁, b)), rfl⟩
    · intro l₂
      exact ⟨fun a => v (Sum.inl (a, l₂)), rfl⟩
    · ext p
      change H₂.transpose.mulVec (fun b => v (Sum.inr (p.1, b))) p.2 +
        H₁.mulVec (fun a => v (Sum.inl (a, p.2))) p.1 = (hgpHZ H₁ H₂).mulVec v p
      rw [aux_hgpHZ_mulVec, add_comm]
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    choose w hw using hy₁
    choose u hu using hy₂
    refine ⟨Sum.elim (fun p => u p.2 p.1) (fun p => w p.1 p.2), ?_⟩
    ext ⟨k₁, l₂⟩
    change (hgpHZ H₁ H₂).mulVec (Sum.elim (fun p => u p.2 p.1) (fun p => w p.1 p.2)) (k₁, l₂) =
      y₁ (k₁, l₂) + y₂ (k₁, l₂)
    rw [aux_hgpHZ_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : H₁.mulVec (u l₂) k₁ = y₂ (k₁, l₂) := congrFun (hu l₂) k₁
    have h2 : H₂.transpose.mulVec (w k₁) l₂ = y₁ (k₁, l₂) := congrFun (hw k₁) l₂
    rw [h1, h2, add_comm]

private lemma aux_finrank_sup_add_inf {K : Type*} [Field K] {α : Type*} [Fintype α]
    (s t : Submodule K (α → K)) :
    Module.finrank K ↥(s ⊔ t) + Module.finrank K ↥(s ⊓ t) =
      Module.finrank K ↥s + Module.finrank K ↥t :=
  Submodule.finrank_sup_add_finrank_inf_eq s t

private lemma aux_binRank_hgpHX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    binRank (hgpHX H₁ H₂) + binRank H₁ * binRank H₂ =
      Fintype.card n₁ * binRank H₂ + Fintype.card m₂ * binRank H₁ := by
  have hsup := aux_finrank_sup_add_inf
    (aux_rowInSub n₁ (LinearMap.range H₂.mulVecLin))
    (aux_colInSub m₂ (LinearMap.range H₁.transpose.mulVecLin))
  rw [← aux_range_hgpHX H₁ H₂] at hsup
  rw [aux_finrank_rowInSub, aux_finrank_colInSub, aux_finrank_rowInSub_inf_colInSub] at hsup
  rw [aux_finrank_range_transpose H₁] at hsup
  simpa only [binRank, Matrix.rank] using hsup

private lemma aux_binRank_hgpHZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    binRank (hgpHZ H₁ H₂) + binRank H₁ * binRank H₂ =
      Fintype.card m₁ * binRank H₂ + Fintype.card n₂ * binRank H₁ := by
  have hsup := aux_finrank_sup_add_inf
    (aux_rowInSub m₁ (LinearMap.range H₂.transpose.mulVecLin))
    (aux_colInSub n₂ (LinearMap.range H₁.mulVecLin))
  rw [← aux_range_hgpHZ H₁ H₂] at hsup
  rw [aux_finrank_rowInSub, aux_finrank_colInSub, aux_finrank_rowInSub_inf_colInSub] at hsup
  rw [aux_finrank_range_transpose H₂] at hsup
  simpa only [binRank, Matrix.rank] using hsup

private lemma aux_classicalDim_eq {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) :
    classicalDim H = Fintype.card n - binRank H := by
  have h := aux_finrank_ker_sub_rowSpace (0 : Matrix Empty n (ZMod 2)) H (Matrix.zero_mul _)
  have hr0 : (0 : Matrix Empty n (ZMod 2)).rank = 0 := Matrix.rank_zero
  have hr0' : Module.finrank (ZMod 2)
      (LinearMap.range (0 : Matrix Empty n (ZMod 2)).transpose.mulVecLin) = 0 := by
    rw [Matrix.transpose_zero]
    exact Matrix.rank_zero
  rw [hr0, hr0', Nat.sub_zero, Nat.sub_zero] at h
  exact h

private lemma aux_binRank_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    binRank H.transpose = binRank H := by
  simpa only [binRank, Matrix.rank] using aux_finrank_range_transpose H

private lemma aux_maxRowWeight_hgpHX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxRowWeight (hgpHX H₁ H₂) ≤ maxRowWeight H₂ + maxColWeight H₁ := by
  refine Finset.sup_le fun ⟨i₁, j₂⟩ _ => ?_
  rw [aux_hammingWeight_sum]
  have hL : (fun p : n₁ × n₂ => hgpHX H₁ H₂ (i₁, j₂) (Sum.inl p)) =
      (fun p : n₁ × n₂ => if i₁ = p.1 then H₂ j₂ p.2 else 0) := by
    ext ⟨a, b⟩
    simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply]
    by_cases h : i₁ = a <;> simp [h]
  have hR : (fun p : m₁ × m₂ => hgpHX H₁ H₂ (i₁, j₂) (Sum.inr p)) =
      (fun p : m₁ × m₂ => if j₂ = p.2 then H₁ p.1 i₁ else 0) := by
    ext ⟨a, b⟩
    simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
      Matrix.transpose_apply]
    by_cases h : j₂ = b <;> simp [h]
  change hammingWeight (fun p : n₁ × n₂ => hgpHX H₁ H₂ (i₁, j₂) (Sum.inl p)) +
    hammingWeight (fun p : m₁ × m₂ => hgpHX H₁ H₂ (i₁, j₂) (Sum.inr p)) ≤ _
  rw [hL, hR, aux_hammingWeight_prod_left i₁ (fun b => H₂ j₂ b),
    aux_hammingWeight_prod_right j₂ (fun a => H₁ a i₁)]
  exact Nat.add_le_add (aux_rowWeight_le_maxRowWeight H₂ j₂) (aux_colWeight_le_maxColWeight H₁ i₁)

private lemma aux_maxRowWeight_hgpHZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxRowWeight (hgpHZ H₁ H₂) ≤ maxRowWeight H₁ + maxColWeight H₂ := by
  refine Finset.sup_le fun ⟨k₁, l₂⟩ _ => ?_
  rw [aux_hammingWeight_sum]
  have hL : (fun p : n₁ × n₂ => hgpHZ H₁ H₂ (k₁, l₂) (Sum.inl p)) =
      (fun p : n₁ × n₂ => if l₂ = p.2 then H₁ k₁ p.1 else 0) := by
    ext ⟨a, b⟩
    simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply]
    by_cases h : l₂ = b <;> simp [h]
  have hR : (fun p : m₁ × m₂ => hgpHZ H₁ H₂ (k₁, l₂) (Sum.inr p)) =
      (fun p : m₁ × m₂ => if k₁ = p.1 then H₂ p.2 l₂ else 0) := by
    ext ⟨a, b⟩
    simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
      Matrix.transpose_apply]
    by_cases h : k₁ = a <;> simp [h]
  change hammingWeight (fun p : n₁ × n₂ => hgpHZ H₁ H₂ (k₁, l₂) (Sum.inl p)) +
    hammingWeight (fun p : m₁ × m₂ => hgpHZ H₁ H₂ (k₁, l₂) (Sum.inr p)) ≤ _
  rw [hL, hR, aux_hammingWeight_prod_right l₂ (fun a => H₁ k₁ a),
    aux_hammingWeight_prod_left k₁ (fun b => H₂ b l₂)]
  exact Nat.add_le_add (aux_rowWeight_le_maxRowWeight H₁ k₁) (aux_colWeight_le_maxColWeight H₂ l₂)

private lemma aux_maxColWeight_hgpHX {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxColWeight (hgpHX H₁ H₂) ≤ maxColWeight H₂ + maxRowWeight H₁ := by
  refine Finset.sup_le fun q _ => ?_
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · have hfun : (fun p : n₁ × m₂ => hgpHX H₁ H₂ p (Sum.inl (a, b))) =
        (fun p : n₁ × m₂ => if a = p.1 then H₂ p.2 b else 0) := by
      ext ⟨i₁, j₂⟩
      simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply]
      by_cases h : a = i₁ <;> simp [h, eq_comm]
    rw [hfun, aux_hammingWeight_prod_left a (fun j₂ => H₂ j₂ b)]
    exact le_trans (aux_colWeight_le_maxColWeight H₂ b) (Nat.le_add_right _ _)
  · have hfun : (fun p : n₁ × m₂ => hgpHX H₁ H₂ p (Sum.inr (a, b))) =
        (fun p : n₁ × m₂ => if b = p.2 then H₁ a p.1 else 0) := by
      ext ⟨i₁, j₂⟩
      simp only [hgpHX, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
        Matrix.transpose_apply]
      by_cases h : b = j₂ <;> simp [h, eq_comm]
    rw [hfun, aux_hammingWeight_prod_right b (fun i₁ => H₁ a i₁)]
    exact le_trans (aux_rowWeight_le_maxRowWeight H₁ a) (Nat.le_add_left _ _)

private lemma aux_maxColWeight_hgpHZ {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    maxColWeight (hgpHZ H₁ H₂) ≤ maxColWeight H₁ + maxRowWeight H₂ := by
  refine Finset.sup_le fun q _ => ?_
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · have hfun : (fun p : m₁ × n₂ => hgpHZ H₁ H₂ p (Sum.inl (a, b))) =
        (fun p : m₁ × n₂ => if b = p.2 then H₁ p.1 a else 0) := by
      ext ⟨k₁, l₂⟩
      simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inl, Matrix.one_apply]
      by_cases h : b = l₂ <;> simp [h, eq_comm]
    rw [hfun, aux_hammingWeight_prod_right b (fun k₁ => H₁ k₁ a)]
    exact le_trans (aux_colWeight_le_maxColWeight H₁ a) (Nat.le_add_right _ _)
  · have hfun : (fun p : m₁ × n₂ => hgpHZ H₁ H₂ p (Sum.inr (a, b))) =
        (fun p : m₁ × n₂ => if a = p.1 then H₂ b p.2 else 0) := by
      ext ⟨k₁, l₂⟩
      simp only [hgpHZ, binHoriz, binKron, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply,
        Matrix.transpose_apply]
      by_cases h : a = k₁ <;> simp [h, eq_comm]
    rw [hfun, aux_hammingWeight_prod_left a (fun l₂ => H₂ b l₂)]
    exact le_trans (aux_rowWeight_le_maxRowWeight H₂ b) (Nat.le_add_left _ _)

private lemma aux_maxRowWeight_bbHX {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) :
    maxRowWeight (bbHX A B) ≤ maxRowWeight A + maxRowWeight B := by
  unfold maxRowWeight
  refine Finset.sup_le fun i _ => ?_
  rw [aux_hammingWeight_sum]
  exact Nat.add_le_add (aux_rowWeight_le_maxRowWeight A i) (aux_rowWeight_le_maxRowWeight B i)

private lemma aux_maxRowWeight_bbHZ {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) :
    maxRowWeight (bbHZ A B) ≤ maxColWeight B + maxColWeight A := by
  unfold maxRowWeight
  refine Finset.sup_le fun i _ => ?_
  rw [aux_hammingWeight_sum]
  exact Nat.add_le_add (aux_colWeight_le_maxColWeight B i) (aux_colWeight_le_maxColWeight A i)

private lemma aux_maxColWeight_bbHX {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) :
    maxColWeight (bbHX A B) ≤ max (maxColWeight A) (maxColWeight B) := by
  unfold maxColWeight
  refine Finset.sup_le fun j _ => ?_
  cases j with
  | inl j => exact le_trans (aux_colWeight_le_maxColWeight A j) (le_max_left _ _)
  | inr j => exact le_trans (aux_colWeight_le_maxColWeight B j) (le_max_right _ _)

private lemma aux_maxColWeight_bbHZ {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) :
    maxColWeight (bbHZ A B) ≤ max (maxRowWeight B) (maxRowWeight A) := by
  unfold maxColWeight
  refine Finset.sup_le fun j _ => ?_
  cases j with
  | inl j => exact le_trans (aux_rowWeight_le_maxRowWeight B j) (le_max_left _ _)
  | inr j => exact le_trans (aux_rowWeight_le_maxRowWeight A j) (le_max_right _ _)

private lemma aux_finrank_binKer_add_binRank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (binKer H) + binRank H = Fintype.card n := by
  have hcl : classicalDim H = Fintype.card n - binRank H := aux_classicalDim_eq H
  have hrow : Module.finrank (ZMod 2) (binRowSpace H) = binRank H := aux_binRank_transpose H
  have hle : Module.finrank (ZMod 2) (binRowSpace H) ≤ Module.finrank (ZMod 2) (n → ZMod 2) :=
    Submodule.finrank_le (binRowSpace H)
  have hpi : Module.finrank (ZMod 2) (n → ZMod 2) = Fintype.card n := by simp
  change classicalDim H + binRank H = Fintype.card n
  omega

private lemma aux_finrank_binRowSpace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (binRowSpace H) = binRank H := by
  exact aux_binRank_transpose H

private lemma aux_binRank_eq_card_of_surj {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2))
    (hsurj : ∀ y : m → ZMod 2, ∃ x : n → ZMod 2, H.mulVec x = y) :
    binRank H = Fintype.card m := by
  have htop : LinearMap.range (Matrix.mulVecLin H) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx⟩
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin H)) = Fintype.card m
  rw [htop]
  simp

private lemma aux_bb_weight_bounds {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) (wA wB : ℕ)
    (hAr : maxRowWeight A ≤ wA) (hAc : maxColWeight A ≤ wA)
    (hBr : maxRowWeight B ≤ wB) (hBc : maxColWeight B ≤ wB) :
    maxRowWeight (bbHX A B) ≤ wA + wB ∧
    maxRowWeight (bbHZ A B) ≤ wA + wB ∧
    maxColWeight (bbHX A B) ≤ wA + wB ∧
    maxColWeight (bbHZ A B) ≤ wA + wB := by
  have h1 := aux_maxRowWeight_bbHX A B
  have h2 := aux_maxRowWeight_bbHZ A B
  have h3 := aux_maxColWeight_bbHX A B
  have h4 := aux_maxColWeight_bbHZ A B
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma aux_hgp_logical_dim_identity {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    Fintype.card (n₁ × n₂ ⊕ m₁ × m₂) - binRank (hgpHX H₁ H₂) - binRank (hgpHZ H₁ H₂) =
      classicalDim H₁ * classicalDim H₂ +
      classicalDim H₁.transpose * classicalDim H₂.transpose := by
  have hx := aux_binRank_hgpHX H₁ H₂
  have hz := aux_binRank_hgpHZ H₁ H₂
  have hr1n : binRank H₁ ≤ Fintype.card n₁ := aux_binRank_le_cols H₁
  have hr2n : binRank H₂ ≤ Fintype.card n₂ := aux_binRank_le_cols H₂
  have hr1m : binRank H₁ ≤ Fintype.card m₁ := by
    rw [← aux_binRank_transpose H₁]
    exact aux_binRank_le_cols H₁.transpose
  have hr2m : binRank H₂ ≤ Fintype.card m₂ := by
    rw [← aux_binRank_transpose H₂]
    exact aux_binRank_le_cols H₂.transpose
  have hsum :
      binRank (hgpHX H₁ H₂) + binRank (hgpHZ H₁ H₂) +
        (classicalDim H₁ * classicalDim H₂ +
          classicalDim H₁.transpose * classicalDim H₂.transpose) =
        Fintype.card (n₁ × n₂ ⊕ m₁ × m₂) := by
    rw [aux_classicalDim_eq H₁, aux_classicalDim_eq H₂,
      aux_classicalDim_eq H₁.transpose, aux_classicalDim_eq H₂.transpose,
      aux_binRank_transpose H₁, aux_binRank_transpose H₂]
    simp only [Fintype.card_sum, Fintype.card_prod]
    zify [hr1n, hr2n, hr1m, hr2m] at hx hz ⊢
    nlinarith
  omega

private lemma aux_surj_of_unit_cols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2))
    (hcols : ∀ i : m, ∃ j : n, ∀ k : m, H k j = if k = i then 1 else 0) :
    ∀ y : m → ZMod 2, ∃ x : n → ZMod 2, H.mulVec x = y := by
  intro y
  choose f hf using hcols
  refine ⟨∑ i : m, y i • (Pi.single (f i) (1 : ZMod 2) : n → ZMod 2), ?_⟩
  funext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : m, ∑ j : n, H k j * (y i * (Pi.single (f i) (1 : ZMod 2) : n → ZMod 2) j) =
      (if k = i then 1 else 0) * y i := by
    intro i
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hf i k]
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma aux_binRank_rep3H : binRank rep3H = 2 := by
  have hcols : ∀ i : Fin 2, ∃ j : Fin 3, ∀ k : Fin 2, rep3H k j = if k = i then 1 else 0 := by
    decide
  simpa using aux_binRank_eq_card_of_surj rep3H (aux_surj_of_unit_cols rep3H hcols)

private lemma aux_binRank_hamming7H : binRank hamming7H = 3 := by
  have hcols : ∀ i : Fin 3, ∃ j : Fin 7, ∀ k : Fin 3, hamming7H k j = if k = i then 1 else 0 := by
    decide
  simpa using aux_binRank_eq_card_of_surj hamming7H (aux_surj_of_unit_cols hamming7H hcols)

private lemma aux_classicalDim_rep3H : classicalDim rep3H = 1 := by
  rw [aux_classicalDim_eq, aux_binRank_rep3H]
  simp only [Fintype.card_fin]

private lemma aux_classicalDim_rep3H_transpose : classicalDim rep3H.transpose = 0 := by
  rw [aux_classicalDim_eq, aux_binRank_transpose, aux_binRank_rep3H]
  simp only [Fintype.card_fin]

private lemma aux_classicalDim_hamming7H : classicalDim hamming7H = 4 := by
  rw [aux_classicalDim_eq, aux_binRank_hamming7H]
  simp only [Fintype.card_fin]

private lemma aux_classicalDim_hamming7H_transpose : classicalDim hamming7H.transpose = 0 := by
  rw [aux_classicalDim_eq, aux_binRank_transpose, aux_binRank_hamming7H]
  simp only [Fintype.card_fin]

private lemma aux_hgp_rep3_logical_dim :
    Fintype.card (Fin 3 × Fin 3 ⊕ Fin 2 × Fin 2) -
      binRank (hgpHX rep3H rep3H) - binRank (hgpHZ rep3H rep3H) = 1 := by
  rw [aux_hgp_logical_dim_identity, aux_classicalDim_rep3H, aux_classicalDim_rep3H_transpose]

private lemma aux_hgp_hamming7_logical_dim :
    Fintype.card (Fin 7 × Fin 7 ⊕ Fin 3 × Fin 3) -
      binRank (hgpHX hamming7H hamming7H) - binRank (hgpHZ hamming7H hamming7H) = 16 := by
  rw [aux_hgp_logical_dim_identity, aux_classicalDim_hamming7H, aux_classicalDim_hamming7H_transpose]

private lemma aux_bb_orth {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) (hcomm : A * B = B * A) :
    bbHX A B * (bbHZ A B).transpose = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fintype.sum_sum_type, bbHX, bbHZ, binHoriz, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ k : N, A i k * B k j) + (∑ k : N, B i k * A k j) =
      (A * B) i j + (B * A) i j := by
    simp only [Matrix.mul_apply]
  rw [h1, hcomm]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 ((B * A) i j)

private def aux_orth {n : Type*} [Fintype n]
    (W : Submodule (ZMod 2) (n → ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := { v | ∀ w ∈ W, ∑ i : n, v i * w i = 0 }
  zero_mem' := by
    intro w _
    simp
  add_mem' := by
    intro u v hu hv w hw
    have : (∑ i : n, (u + v) i * w i) = (∑ i : n, u i * w i) + (∑ i : n, v i * w i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [add_mul]
    rw [this, hu w hw, hv w hw, add_zero]
  smul_mem' := by
    intro c v hv w hw
    have : (∑ i : n, (c • v) i * w i) = c * (∑ i : n, v i * w i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_assoc]
    rw [this, hv w hw, mul_zero]

private lemma aux_orth_antitone {n : Type*} [Fintype n]
    {W₁ W₂ : Submodule (ZMod 2) (n → ZMod 2)} (h : W₁ ≤ W₂) :
    aux_orth W₂ ≤ aux_orth W₁ := by
  intro v hv w hw
  exact hv w (h hw)

private lemma aux_le_orth_orth {n : Type*} [Fintype n]
    (W : Submodule (ZMod 2) (n → ZMod 2)) :
    W ≤ aux_orth (aux_orth W) := by
  intro w hw v hv
  have hcomm : (∑ i : n, w i * v i) = ∑ i : n, v i * w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hcomm]
  exact hv w hw

private lemma aux_orth_sup {n : Type*} [Fintype n]
    (W₁ W₂ : Submodule (ZMod 2) (n → ZMod 2)) :
    aux_orth (W₁ ⊔ W₂) = aux_orth W₁ ⊓ aux_orth W₂ := by
  ext v
  simp only [aux_orth, Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hv
    exact ⟨fun w hw => hv w (Submodule.mem_sup_left hw),
           fun w hw => hv w (Submodule.mem_sup_right hw)⟩
  · intro ⟨h1, h2⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have : (∑ i : n, v i * (w₁ + w₂) i) =
        (∑ i : n, v i * w₁ i) + (∑ i : n, v i * w₂ i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_add]
    rw [this, h1 w₁ hw₁, h2 w₂ hw₂, add_zero]

private lemma aux_orth_binRowSpace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (H : Matrix m n (ZMod 2)) :
    aux_orth (binRowSpace H) = binKer H := by
  ext v
  simp only [aux_orth, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  constructor
  · intro hv
    change H.mulVec v = 0
    ext i
    have h1 := hv (H.transpose.mulVec (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h1 ⊢
    have hswap : (∑ j : n, v j * ∑ k : m, H k j * Pi.single (M := fun _ => ZMod 2) i 1 k) =
        ∑ j : n, H i j * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [← hswap]
    exact h1
  · intro hv w hw
    rcases hw with ⟨y, rfl⟩
    have hv' : H.mulVec v = 0 := hv
    change ∑ j : n, v j * (H.transpose.mulVec y) j = 0
    have hswap : (∑ j : n, v j * (H.transpose.mulVec y) j) =
        ∑ i : m, (H.mulVec v) i * y i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hswap, hv']
    simp

private lemma aux_finrank_orth {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule (ZMod 2) (n → ZMod 2)) :
    Module.finrank (ZMod 2) (aux_orth W) + Module.finrank (ZMod 2) W = Fintype.card n := by
  classical
  let H : Matrix W n (ZMod 2) := Matrix.of fun w j => w.1 j
  have hrow : binRowSpace H = W := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      have hsum : H.transpose.mulVec y = ∑ w : W, y w • w.1 := by
        ext j
        simp [H, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      change H.transpose.mulVec y ∈ W
      rw [hsum]
      exact Submodule.sum_mem W (fun w _ => W.smul_mem (y w) w.2)
    · intro hv
      refine ⟨Pi.single ⟨v, hv⟩ 1, ?_⟩
      ext j
      simp [H]
  have hker : aux_orth W = binKer H := by
    rw [← aux_orth_binRowSpace H, hrow]
  have hfrW : Module.finrank (ZMod 2) W = binRank H := by
    rw [← aux_finrank_binRowSpace H, hrow]
  rw [hker, hfrW]
  exact aux_finrank_binKer_add_binRank H

private lemma aux_orth_supportSub_vanish {n : Type*} [Fintype n] [DecidableEq n]
    (A : Finset n)
    (S_A : Submodule (ZMod 2) (n → ZMod 2))
    (hS : ∀ v : n → ZMod 2, v ∈ S_A ↔ ∀ j, j ∉ A → v j = 0)
    {w : n → ZMod 2} (hw : w ∈ aux_orth S_A) :
    ∀ j ∈ A, w j = 0 := by
  intro j hj
  let e : n → ZMod 2 := fun i => if i = j then 1 else 0
  have he : e ∈ S_A := (hS e).2 (fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp only [e, hij, ↓reduceIte])
  have hsum : ∑ i : n, w i * e i = 0 := hw e he
  have hsingle : ∑ i : n, w i * e i = w j := by
    rw [Finset.sum_eq_single j]
    · simp only [e, ↓reduceIte, mul_one]
    · intro i _ hij
      simp only [e, hij, ↓reduceIte, mul_zero]
    · intro hjn
      exact absurd (Finset.mem_univ j) hjn
  rw [← hsingle]
  exact hsum

private lemma aux_hgp_orth {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 := by
  ext ⟨i₁, j₂⟩ ⟨k₁, l₂⟩
  simp only [hgpHX, hgpHZ, binHoriz, binKron, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sum_type]
  have hL : (∑ a : n₁ × n₂,
      ((if i₁ = a.1 then (1 : ZMod 2) else 0) * H₂ j₂ a.2) *
      (H₁ k₁ a.1 * (if l₂ = a.2 then 1 else 0))) = H₂ j₂ l₂ * H₁ k₁ i₁ := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a₁ : n₁,
        (∑ a₂ : n₂, ((if i₁ = a₁ then (1 : ZMod 2) else 0) * H₂ j₂ a₂) *
          (H₁ k₁ a₁ * (if l₂ = a₂ then 1 else 0))) =
        if i₁ = a₁ then H₂ j₂ l₂ * H₁ k₁ a₁ else 0 := by
      intro a₁
      split_ifs <;>
        simp only [one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hR : (∑ b : m₁ × m₂,
      (H₁ b.1 i₁ * (if j₂ = b.2 then (1 : ZMod 2) else 0)) *
      ((if k₁ = b.1 then 1 else 0) * H₂ b.2 l₂)) = H₁ k₁ i₁ * H₂ j₂ l₂ := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b₁ : m₁,
        (∑ b₂ : m₂, (H₁ b₁ i₁ * (if j₂ = b₂ then (1 : ZMod 2) else 0)) *
          ((if k₁ = b₁ then 1 else 0) * H₂ b₂ l₂)) =
        if k₁ = b₁ then H₁ b₁ i₁ * H₂ j₂ l₂ else 0 := by
      intro b₁
      split_ifs <;>
        simp only [one_mul, zero_mul, ite_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hL, hR]
  have hmul : H₂ j₂ l₂ * H₁ k₁ i₁ + H₁ k₁ i₁ * H₂ j₂ l₂ =
      (2 : ZMod 2) * (H₁ k₁ i₁ * H₂ j₂ l₂) := by ring
  rw [hmul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

private lemma aux_css_rank_sum_le {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz)
    (h : binRowSpace C.HX ≤ binKer C.HZ) :
    binRank C.HX + binRank C.HZ ≤ Fintype.card n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Module.finrank (ZMod 2) (binRowSpace C.HX) ≤
      Module.finrank (ZMod 2) (binKer C.HZ) := Submodule.finrank_mono h
  have h2 := aux_finrank_binRowSpace C.HX
  have h3 := aux_finrank_binKer_add_binRank C.HZ
  omega

private lemma aux_hgp_ldpc_and_kunneth {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 ∧
    maxRowWeight (hgpHX H₁ H₂) ≤ maxRowWeight H₂ + maxColWeight H₁ ∧
    maxRowWeight (hgpHZ H₁ H₂) ≤ maxRowWeight H₁ + maxColWeight H₂ ∧
    maxColWeight (hgpHX H₁ H₂) ≤ maxColWeight H₂ + maxRowWeight H₁ ∧
    maxColWeight (hgpHZ H₁ H₂) ≤ maxColWeight H₁ + maxRowWeight H₂ ∧
    Fintype.card (n₁ × n₂ ⊕ m₁ × m₂) - binRank (hgpHX H₁ H₂) - binRank (hgpHZ H₁ H₂) =
      classicalDim H₁ * classicalDim H₂ +
      classicalDim H₁.transpose * classicalDim H₂.transpose :=
  ⟨aux_hgp_orth H₁ H₂,
   aux_maxRowWeight_hgpHX H₁ H₂,
   aux_maxRowWeight_hgpHZ H₁ H₂,
   aux_maxColWeight_hgpHX H₁ H₂,
   aux_maxColWeight_hgpHZ H₁ H₂,
   aux_hgp_logical_dim_identity H₁ H₂⟩

private lemma aux_bb_code_and_bounds {N : Type*} [Fintype N]
    (A B : Matrix N N (ZMod 2)) (wA wB : ℕ)
    (hcomm : A * B = B * A)
    (hAr : maxRowWeight A ≤ wA) (hAc : maxColWeight A ≤ wA)
    (hBr : maxRowWeight B ≤ wB) (hBc : maxColWeight B ≤ wB) :
    bbHX A B * (bbHZ A B).transpose = 0 ∧
    maxRowWeight (bbHX A B) ≤ wA + wB ∧
    maxRowWeight (bbHZ A B) ≤ wA + wB ∧
    maxColWeight (bbHX A B) ≤ wA + wB ∧
    maxColWeight (bbHZ A B) ≤ wA + wB :=
  ⟨aux_bb_orth A B hcomm, aux_bb_weight_bounds A B wA wB hAr hAc hBr hBc⟩

private lemma aux_css_rowSpace_le_ker {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HX ≤ binKer C.HZ ∧ binRowSpace C.HZ ≤ binKer C.HX := by
  constructor
  · intro v hv
    rcases hv with ⟨y, rfl⟩
    have hmul : C.HZ * C.HX.transpose = 0 := by
      have h := congrArg Matrix.transpose C.orth
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
    show C.HZ.mulVec (C.HX.transpose.mulVec y) = 0
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  · intro v hv
    rcases hv with ⟨z, rfl⟩
    show C.HX.mulVec (C.HZ.transpose.mulVec z) = 0
    rw [Matrix.mulVec_mulVec, C.orth, Matrix.zero_mulVec]

private lemma aux_pi_submodule_eq_of_le_of_finrank_eq {K n : Type*} [Field K] [Fintype n]
    {s t : Submodule K (n → K)}
    (h : s ≤ t) (hfr : Module.finrank K s = Module.finrank K t) : s = t :=
  Submodule.eq_of_le_of_finrank_eq h hfr

private lemma aux_orth_orth {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule (ZMod 2) (n → ZMod 2)) :
    aux_orth (aux_orth W) = W := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : W ≤ aux_orth (aux_orth W) := aux_le_orth_orth W
  have h1 := aux_finrank_orth W
  have h2 := aux_finrank_orth (aux_orth W)
  have hfr : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (aux_orth (aux_orth W)) := by
    omega
  exact (aux_pi_submodule_eq_of_le_of_finrank_eq hle hfr).symm

private lemma aux_orth_binKer {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    aux_orth (binKer H) = binRowSpace H := by
  rw [← aux_orth_binRowSpace H, aux_orth_orth]

private lemma aux_orth_inf {n : Type*} [Fintype n] [DecidableEq n]
    (W₁ W₂ : Submodule (ZMod 2) (n → ZMod 2)) :
    aux_orth (W₁ ⊓ W₂) = aux_orth W₁ ⊔ aux_orth W₂ := by
  have h := aux_orth_sup (aux_orth W₁) (aux_orth W₂)
  rw [aux_orth_orth W₁, aux_orth_orth W₂] at h
  have h' := congrArg aux_orth h
  rw [aux_orth_orth] at h'
  exact h'.symm

private def aux_supportSub {n : Type*} (A : Finset n) : Submodule (ZMod 2) (n → ZMod 2) where
  carrier := { v | ∀ j, j ∉ A → v j = 0 }
  add_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' _ {a} ha j hj := by simp [ha j hj]

private lemma aux_bravyi_terhal_cleaning {n mx mz : Type*}
    [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hclean : ∀ v ∈ binKer C.HZ, binSupport v ⊆ A → v ∈ binRowSpace C.HX) :
    ∀ u ∈ binKer C.HX, ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0 := by
  have hle : binKer C.HZ ⊓ aux_supportSub A ≤ binRowSpace C.HX := by
    intro v hv
    refine hclean v hv.1 ?_
    intro j hj
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    by_contra hjA
    exact hvj (hv.2 j hjA)
  have horth : aux_orth (binRowSpace C.HX) ≤ aux_orth (binKer C.HZ ⊓ aux_supportSub A) :=
    aux_orth_antitone hle
  rw [aux_orth_binRowSpace C.HX, aux_orth_inf, aux_orth_binKer C.HZ] at horth
  intro u hu
  have hu' : u ∈ binRowSpace C.HZ ⊔ aux_orth (aux_supportSub A) := horth hu
  rcases Submodule.mem_sup.mp hu' with ⟨s, hs, w, hw, hsw⟩
  refine ⟨s, hs, ?_⟩
  have hw0 : ∀ j ∈ A, w j = 0 :=
    aux_orth_supportSub_vanish A (aux_supportSub A) (fun _ => Iff.rfl) hw
  intro j hjA
  have hju : u j = s j + w j := by
    rw [← hsw]
    rfl
  calc (u + s) j = s j + w j + s j := by rw [Pi.add_apply, hju]
    _ = (s j + s j) + w j := by ring
    _ = 0 + w j := by rw [CharTwo.add_self_eq_zero]
    _ = 0 := by rw [zero_add, hw0 j hjA]

private lemma aux_inv_sqrt_mul_self (m : ℕ) :
    star (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) =
    (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]

private lemma aux_nat_mul_inv_sqrt_sq (m : ℕ) (hm : 0 < m) :
    (m : ℂ) * (star (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ)) = 1 := by
  rw [aux_inv_sqrt_mul_self m]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hm0, Complex.ofReal_one]

private lemma aux_css_basic_algebra {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HX ≤ binKer C.HZ ∧
    binRowSpace C.HZ ≤ binKer C.HX ∧
    binRank C.HX + binRank C.HZ ≤ Fintype.card n := by
  have hsub := aux_css_rowSpace_le_ker C
  exact ⟨hsub.1, hsub.2, aux_css_rank_sum_le C hsub.1⟩

private lemma aux_css_algebra_bridge {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HX ≤ binKer C.HZ ∧
    binRowSpace C.HZ ≤ binKer C.HX ∧
    binRank C.HX + binRank C.HZ ≤ Fintype.card n :=
  aux_css_basic_algebra C

private lemma aux_rep3H_weights : maxRowWeight rep3H ≤ 2 ∧ maxColWeight rep3H ≤ 2 := by
  constructor <;> decide

private lemma aux_hamming7H_weights : maxRowWeight hamming7H ≤ 4 ∧ maxColWeight hamming7H ≤ 4 := by
  constructor <;> decide

private lemma aux_isDensityMatrix_conj_isometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    (V : Matrix α β ℂ) (ρ : Matrix β β ℂ)
    (hIso : IsIsometry V) (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (V * ρ * V.conjTranspose) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.1.eq, Matrix.mul_assoc]
  · intro v
    have hw : Matrix.vecMul (star v) V = star (V.conjTranspose.mulVec v) := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hdot : star v ⬝ᵥ (V * ρ * V.conjTranspose).mulVec v =
        star (V.conjTranspose.mulVec v) ⬝ᵥ ρ.mulVec (V.conjTranspose.mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hw]
    rw [hdot]
    exact hρ.2.1 (V.conjTranspose.mulVec v)
  · rw [Matrix.trace_mul_cycle, hIso, Matrix.one_mul, hρ.2.2]

private lemma aux_coset_card {n mx mz : Type*} [Fintype n] [DecidableEq n]
    [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (a : n → ZMod 2) :
    (@Finset.filter (n → ZMod 2) (fun x => x - a ∈ binRowSpace C.HX)
      (Classical.decPred _) Finset.univ).card =
    (@Finset.filter (n → ZMod 2) (fun v => v ∈ binRowSpace C.HX)
      (Classical.decPred _) Finset.univ).card := by
  refine Finset.card_bij (fun x _ => x - a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v + a, ?_, add_sub_cancel_right v a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
    exact hv

private lemma aux_css_algebra_summary {n mx mz : Type*} [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    binRowSpace C.HX ≤ binKer C.HZ ∧
    binRowSpace C.HZ ≤ binKer C.HX ∧
    binRank C.HX + binRank C.HZ ≤ Fintype.card n :=
  aux_css_algebra_bridge C

private lemma aux_hgp_summary {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    (H₁ : Matrix m₁ n₁ (ZMod 2)) (H₂ : Matrix m₂ n₂ (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂).transpose = 0 ∧
    maxRowWeight (hgpHX H₁ H₂) ≤ maxRowWeight H₂ + maxColWeight H₁ ∧
    maxRowWeight (hgpHZ H₁ H₂) ≤ maxRowWeight H₁ + maxColWeight H₂ ∧
    maxColWeight (hgpHX H₁ H₂) ≤ maxColWeight H₂ + maxRowWeight H₁ ∧
    maxColWeight (hgpHZ H₁ H₂) ≤ maxColWeight H₁ + maxRowWeight H₂ ∧
    Fintype.card (n₁ × n₂ ⊕ m₁ × m₂) - binRank (hgpHX H₁ H₂) - binRank (hgpHZ H₁ H₂) =
      classicalDim H₁ * classicalDim H₂ +
      classicalDim H₁.transpose * classicalDim H₂.transpose :=
  aux_hgp_ldpc_and_kunneth H₁ H₂

private lemma aux_erasure_and_cleaning {n mx mz : Type*}
    [Fintype n] [Fintype mx] [Fintype mz]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz]
    (C : CSSCode n mx mz) (A : Finset n)
    (hclean : ∀ v ∈ binKer C.HZ, binSupport v ⊆ A → v ∈ binRowSpace C.HX) :
    ∀ u ∈ binKer C.HX, ∃ s ∈ binRowSpace C.HZ, ∀ j ∈ A, (u + s) j = 0 :=
  aux_bravyi_terhal_cleaning C A hclean

private noncomputable def aux_cssEncodeIsometry
    {n mx mz k_idx : Type*} [Fintype n] [Fintype mx] [Fintype mz] [Fintype k_idx]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)) :
    Matrix (n → ZMod 2) (k_idx → ZMod 2) ℂ :=
  let SX := @Finset.filter (n → ZMod 2) (fun v => v ∈ binRowSpace C.HX)
    (Classical.decPred _) Finset.univ
  Matrix.of fun x ℓ =>
    @ite ℂ (x - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX) (Classical.propDecidable _)
      (((Real.sqrt (SX.card : ℝ))⁻¹ : ℝ) : ℂ) 0

private lemma aux_cssEncode_offdiag_term_zero {n mx mz k_idx : Type*}
    [Fintype n] [Fintype mx] [Fintype mz] [Fintype k_idx]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    (hL : ∀ ℓ : k_idx → ZMod 2, (∑ i, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0)
    {ℓ₁ ℓ₂ : k_idx → ZMod 2} (hne : ℓ₁ ≠ ℓ₂) (x : n → ZMod 2) :
    star (aux_cssEncodeIsometry C L x ℓ₁) * aux_cssEncodeIsometry C L x ℓ₂ = 0 := by
  dsimp only [aux_cssEncodeIsometry, Matrix.of_apply]
  by_cases h1 : x - ∑ i, ℓ₁ i • L i ∈ binRowSpace C.HX
  · by_cases h2 : x - ∑ i, ℓ₂ i • L i ∈ binRowSpace C.HX
    · exfalso
      have hsub : (x - ∑ i, ℓ₂ i • L i) - (x - ∑ i, ℓ₁ i • L i) ∈ binRowSpace C.HX :=
        Submodule.sub_mem _ h2 h1
      have hlin : (x - ∑ i, ℓ₂ i • L i) - (x - ∑ i, ℓ₁ i • L i) = ∑ i, (ℓ₁ - ℓ₂) i • L i := by
        funext j
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsub_sum :
            ∑ i, (ℓ₁ i - ℓ₂ i) * L i j = (∑ i, ℓ₁ i * L i j) - (∑ i, ℓ₂ i * L i j) := by
          calc ∑ i, (ℓ₁ i - ℓ₂ i) * L i j
              = ∑ i, (ℓ₁ i * L i j - ℓ₂ i * L i j) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  ring
            _ = (∑ i, ℓ₁ i * L i j) - (∑ i, ℓ₂ i * L i j) :=
                  Finset.sum_sub_distrib (fun i => ℓ₁ i * L i j) (fun i => ℓ₂ i * L i j)
        rw [hsub_sum]
        ring
      rw [hlin] at hsub
      exact hne (sub_eq_zero.mp (hL (ℓ₁ - ℓ₂) hsub))
    · simp only [h1, h2, ite_true, ite_false, mul_zero]
  · simp only [h1, ite_false, star_zero, zero_mul]

private lemma aux_cssEncode_diag_eq_one_clean {n mx mz k_idx : Type*}
    [Fintype n] [Fintype mx] [Fintype mz] [Fintype k_idx]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)) (ℓ : k_idx → ZMod 2) :
    ∑ x : n → ZMod 2,
      star (aux_cssEncodeIsometry C L x ℓ) * aux_cssEncodeIsometry C L x ℓ = 1 := by
  classical
  let SX : Finset (n → ZMod 2) :=
    Finset.univ.filter (fun v => v ∈ binRowSpace C.HX)
  let a : n → ZMod 2 := ∑ i, ℓ i • L i
  let c : ℂ := (((Real.sqrt (SX.card : ℝ))⁻¹ : ℝ) : ℂ)
  have hsum :
      (∑ x : n → ZMod 2, star (aux_cssEncodeIsometry C L x ℓ) * aux_cssEncodeIsometry C L x ℓ) =
      ∑ x : n → ZMod 2, if x - a ∈ binRowSpace C.HX then star c * c else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [aux_cssEncodeIsometry, Matrix.of_apply]
    by_cases hx : x - a ∈ binRowSpace C.HX
    · simp only [hx, ite_true, a, c, SX]
    · simp only [hx, ite_false, star_zero, mul_zero, a]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq :
      (Finset.univ.filter (fun x : n → ZMod 2 => x - a ∈ binRowSpace C.HX)).card = SX.card := by
    have h1 := aux_coset_card C a
    convert h1 using 2
  rw [hcard_eq]
  have hpos : 0 < SX.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Submodule.zero_mem _⟩⟩
  exact aux_nat_mul_inv_sqrt_sq SX.card hpos

private lemma aux_cssEncodeIsometry_isIsometry {n mx mz k_idx : Type*}
    [Fintype n] [Fintype mx] [Fintype mz] [Fintype k_idx]
    [DecidableEq n] [DecidableEq mx] [DecidableEq mz] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    (hL : ∀ ℓ : k_idx → ZMod 2, (∑ i, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0) :
    IsIsometry (aux_cssEncodeIsometry C L) := by
  ext ℓ₁ ℓ₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases h : ℓ₁ = ℓ₂
  · subst h
    simp only [ite_true]
    exact aux_cssEncode_diag_eq_one_clean C L ℓ₁
  · simp only [h, ite_false]
    exact Finset.sum_eq_zero fun x _ => aux_cssEncode_offdiag_term_zero C L hL h x

private lemma aux_finrank_binRowSpace_eq_binRank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (binRowSpace H) = binRank H := by
  unfold binRowSpace binRank
  simpa [Matrix.rank] using Matrix.rank_transpose H

private lemma aux_finrank_binKer_add_binRank_2 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (binKer H) + binRank H = Fintype.card n := by
  have h := aux_rank_add_finrank_ker H
  unfold binKer binRank
  omega

private lemma aux_cssLogicalDimZ_eq {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    cssLogicalDimZ C = Fintype.card n - binRank C.HX - binRank C.HZ := by
  unfold cssLogicalDimZ
  rw [aux_finrank_binRowSpace_eq_binRank]
  have hZ := aux_finrank_binKer_add_binRank_2 C.HZ
  omega

private lemma aux_cssLogicalDimX_eq {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) :
    cssLogicalDimX C = Fintype.card n - binRank C.HX - binRank C.HZ := by
  unfold cssLogicalDimX
  rw [aux_finrank_binRowSpace_eq_binRank]
  have hX := aux_finrank_binKer_add_binRank_2 C.HX
  omega

theorem css_algebra_and_logical_dim_symmetry :
    ∀ {n mx mz : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      (C : CSSCode n mx mz),
      binRowSpace C.HX ≤ binKer C.HZ ∧
      binRowSpace C.HZ ≤ binKer C.HX ∧
      binRank C.HX + binRank C.HZ ≤ Fintype.card n ∧
      cssLogicalDimZ C = Fintype.card n - binRank C.HX - binRank C.HZ ∧
      cssLogicalDimX C = cssLogicalDimZ C := by
  intro n mx mz _ _ _ _ _ _ C
  rcases aux_css_algebra_summary C with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3, aux_cssLogicalDimZ_eq C, ?_⟩
  rw [aux_cssLogicalDimX_eq, aux_cssLogicalDimZ_eq]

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
  intro m₁ n₁ m₂ n₂ _ _ _ _ _ _ _ _ H₁ H₂
  rcases aux_hgp_summary H₁ H₂ with ⟨horth, hrX, hrZ, hcX, hcZ, hkun⟩
  refine ⟨horth, ?_, ?_⟩
  · intro r₁ c₁ r₂ c₂ hr₁ hc₁ hr₂ hc₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · rw [aux_cssLogicalDimZ_eq]
    exact hkun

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
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ A B hcomm
    have h0 := (aux_bb_code_and_bounds A B (max (maxRowWeight A) (maxColWeight A))
      (max (maxRowWeight B) (maxColWeight B)) hcomm
      (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)).1
    refine ⟨h0, ?_⟩
    dsimp only
    intro wA wB hrA hrB hcA hcB
    rcases aux_bb_code_and_bounds A B wA wB hcomm hrA hcA hrB hcB with ⟨_, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rcases aux_hgp_summary rep3H rep3H with ⟨horth3, hrX, hrZ, hcX, hcZ, _⟩
    rcases aux_rep3H_weights with ⟨hr3, hc3⟩
    refine ⟨horth3, by decide, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · rw [aux_cssLogicalDimZ_eq]
      exact aux_hgp_rep3_logical_dim
  · rcases aux_hgp_summary hamming7H hamming7H with ⟨horth7, hrX, hrZ, hcX, hcZ, _⟩
    rcases aux_hamming7H_weights with ⟨hr7, hc7⟩
    refine ⟨horth7, by decide, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · rw [aux_cssLogicalDimZ_eq]
      exact aux_hgp_hamming7_logical_dim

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
  intro n mx mz _ _ _ _ _ _ C
  refine ⟨?_, fun A hclean => aux_erasure_and_cleaning C A hclean⟩
  intro d E hd hE e₁ e₂ he₁ he₂ hsyn
  by_contra hnot
  have hker : e₁ - e₂ ∈ binKer C.HZ := by
    change C.HZ.mulVec (e₁ - e₂) = 0
    rw [Matrix.mulVec_sub, hsyn, sub_self]
  have hdist : d ≤ hammingWeight (e₁ - e₂) := hd (e₁ - e₂) hker hnot
  have hsub : binSupport (e₁ - e₂) ⊆ E := by
    intro i hi
    simp only [binSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hi
    by_cases h1 : e₁ i ≠ 0
    · exact he₁ (by simp [binSupport, h1])
    · push Not at h1
      have h2 : e₂ i ≠ 0 := by intro h2; exact hi (by simp [h1, h2])
      exact he₂ (by simp [binSupport, h2])
  have hcard : hammingWeight (e₁ - e₂) ≤ E.card := Finset.card_le_card hsub
  omega

private lemma aux_zmod2_add_self {n : Type*} (x : n → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> decide

private lemma aux_zmod2_eq_add_iff {n : Type*} (x y e : n → ZMod 2) :
    x = y + e ↔ y = x + e := by
  constructor <;> intro h <;> subst h <;>
    rw [add_assoc, aux_zmod2_add_self, add_zero]

private lemma aux_pauliPhase_zero_left {n : Type*} [Fintype n] (x : n → ZMod 2) :
    pauliPhase 0 x = 1 := by
  simp [pauliPhase]

private lemma aux_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma aux_pauliPhase_add_right {n : Type*} [Fintype n] (z x y : n → ZMod 2) :
    pauliPhase z (x + y) = pauliPhase z x * pauliPhase z y := by
  unfold pauliPhase
  rw [dotProduct_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases aux_zmod2_cases (dotProduct z x) with h1 | h1 <;>
  rcases aux_zmod2_cases (dotProduct z y) with h2 | h2 <;>
  simp [h1, h2, h11]

private lemma aux_pauliPhase_add_left {n : Type*} [Fintype n] (z₁ z₂ x : n → ZMod 2) :
    pauliPhase (z₁ + z₂) x = pauliPhase z₁ x * pauliPhase z₂ x := by
  unfold pauliPhase
  rw [add_dotProduct]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases aux_zmod2_cases (dotProduct z₁ x) with h1 | h1 <;>
  rcases aux_zmod2_cases (dotProduct z₂ x) with h2 | h2 <;>
  simp [h1, h2, h11]

private lemma aux_pauliPhase_star {n : Type*} [Fintype n] (z x : n → ZMod 2) :
    star (pauliPhase z x) = pauliPhase z x := by
  unfold pauliPhase
  split_ifs <;> simp

private lemma aux_dotProduct_eq_zero_of_rowSpace_ker {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) {z y : n → ZMod 2}
    (hz : z ∈ binRowSpace H) (hy : y ∈ binKer H) :
    dotProduct z y = 0 := by
  rcases hz with ⟨w, rfl⟩
  have hhy : H.mulVec y = 0 := hy
  change dotProduct (H.transpose.mulVec w) y = 0
  calc dotProduct (H.transpose.mulVec w) y
      = dotProduct y (H.transpose.mulVec w) := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul y H.transpose) w := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (H.mulVec y) w := by rw [Matrix.vecMul_transpose]
    _ = 0 := by rw [hhy, zero_dotProduct]

private lemma aux_pauliOp_mul_apply {n α : Type*} [Fintype n] [DecidableEq n]
    (eX eZ : n → ZMod 2) (M : Matrix (n → ZMod 2) α ℂ) (x : n → ZMod 2) (a : α) :
    (pauliOp eX eZ * M) x a = pauliPhase eZ (x + eX) * M (x + eX) a := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ y : n → ZMod 2, pauliOp eX eZ x y * M y a) =
      ∑ y : n → ZMod 2, if y = x + eX then pauliPhase eZ y * M y a else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [pauliOp, Matrix.of_apply, aux_zmod2_eq_add_iff x y eX]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma aux_pauliOp_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (eX₁ eZ₁ eX₂ eZ₂ : n → ZMod 2) :
    (pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂ =
      pauliPhase eZ₁ (eX₁ + eX₂) • pauliOp (eX₁ + eX₂) (eZ₁ + eZ₂) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum :
      (∑ w : n → ZMod 2, (pauliOp eX₁ eZ₁).conjTranspose x w * pauliOp eX₂ eZ₂ w y) =
      ∑ w : n → ZMod 2,
        if w = x + eX₁ then
          if w = y + eX₂ then pauliPhase eZ₁ x * pauliPhase eZ₂ y else 0
        else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.conjTranspose_apply, pauliOp, Matrix.of_apply]
    by_cases h1 : w = x + eX₁
    · subst h1
      by_cases h2 : x + eX₁ = y + eX₂
      · simp only [h2, ite_true, aux_pauliPhase_star]
      · simp only [h2, ite_true, ite_false, mul_zero]
    · simp only [h1, ite_false, star_zero, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, pauliOp, Matrix.of_apply]
  have hiff : x + eX₁ = y + eX₂ ↔ x = y + (eX₁ + eX₂) := by
    constructor <;> intro h
    · calc x = (x + eX₁) + eX₁ := by rw [add_assoc, aux_zmod2_add_self, add_zero]
        _ = (y + eX₂) + eX₁ := by rw [h]
        _ = y + (eX₁ + eX₂) := by rw [add_assoc, add_comm eX₂ eX₁]
    · subst h
      rw [add_assoc, add_comm eX₁ eX₂, add_assoc, aux_zmod2_add_self, add_zero]
  by_cases h : x + eX₁ = y + eX₂
  · have hx : x = y + (eX₁ + eX₂) := hiff.mp h
    simp only [h, ite_true]
    simp only [hx, ite_true]
    rw [aux_pauliPhase_add_right, aux_pauliPhase_add_left]
    ring
  · have hx : x ≠ y + (eX₁ + eX₂) := fun h' => h (hiff.mpr h')
    simp only [h, hx, ite_false, mul_zero]

private lemma aux_hammingWeight_add_le {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ZMod 2) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun i => (u + v) i ≠ 0)).card
      ≤ (Finset.univ.filter (fun i => u i ≠ 0) ∪
          Finset.univ.filter (fun i => v i ≠ 0)).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra h
        push Not at h
        exact hi (by simp [h.1, h.2])
    _ ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card +
        (Finset.univ.filter (fun i => v i ≠ 0)).card := Finset.card_union_le _ _

private lemma aux_cssEncodeIsometry_eq_aux {n mx mz k_idx : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype k_idx] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)) :
    cssEncodeIsometry C L = aux_cssEncodeIsometry C L := by
  ext x ℓ
  simp only [cssEncodeIsometry, aux_cssEncodeIsometry, Matrix.of_apply]
  split_ifs
  · exact (Complex.ofReal_inv _).symm
  · rfl

private lemma aux_sum_smul_mem_binKer {n mx mz k_idx : Type*}
    [Fintype n] [Fintype mx] [Fintype mz] [Fintype k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    (hL_ker : ∀ i : k_idx, L i ∈ binKer C.HZ) (ℓ : k_idx → ZMod 2) :
    (∑ i : k_idx, ℓ i • L i) ∈ binKer C.HZ :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hL_ker i)

private lemma aux_pauliOp_X_stab {n mx mz k_idx : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype k_idx] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    {x : n → ZMod 2} (hx : x ∈ binRowSpace C.HX) :
    pauliOp x 0 * cssEncodeIsometry C L = cssEncodeIsometry C L := by
  ext y ℓ
  rw [aux_pauliOp_mul_apply, aux_pauliPhase_zero_left, one_mul]
  simp only [cssEncodeIsometry, Matrix.of_apply]
  have hiff : (y + x) - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX ↔
      y - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX := by
    have hrew : (y + x) - (∑ i : k_idx, ℓ i • L i) = (y - (∑ i : k_idx, ℓ i • L i)) + x := by
      abel
    rw [hrew]
    constructor
    · intro h
      have hsub := Submodule.sub_mem _ h hx
      have heq : y - (∑ i : k_idx, ℓ i • L i) = (y - (∑ i : k_idx, ℓ i • L i)) + x - x := by abel
      rw [heq]
      exact hsub
    · intro h
      exact Submodule.add_mem _ h hx
  by_cases h : y - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma aux_pauliOp_Z_stab {n mx mz k_idx : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype k_idx] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    (hL_ker : ∀ i : k_idx, L i ∈ binKer C.HZ)
    {z : n → ZMod 2} (hz : z ∈ binRowSpace C.HZ) :
    pauliOp 0 z * cssEncodeIsometry C L = cssEncodeIsometry C L := by
  ext y ℓ
  rw [aux_pauliOp_mul_apply, add_zero]
  simp only [cssEncodeIsometry, Matrix.of_apply]
  by_cases h : y - (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX
  · simp only [h, ite_true]
    have hrow_le_ker : binRowSpace C.HX ≤ binKer C.HZ := (aux_css_algebra_summary C).1
    have hy_ker : y ∈ binKer C.HZ := by
      have h1 : y - (∑ i : k_idx, ℓ i • L i) ∈ binKer C.HZ := hrow_le_ker h
      have h2 : (∑ i : k_idx, ℓ i • L i) ∈ binKer C.HZ := aux_sum_smul_mem_binKer C L hL_ker ℓ
      have h3 := Submodule.add_mem _ h1 h2
      simpa using h3
    have hdot : dotProduct z y = 0 := aux_dotProduct_eq_zero_of_rowSpace_ker C.HZ hz hy_ker
    simp [pauliPhase, hdot]
  · simp [h]

private lemma aux_char_sum_eq_zero {n mx mz : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    (C : CSSCode n mx mz) (eZ : n → ZMod 2) (heZ : eZ ∉ binKer C.HX) :
    let SX : Finset (n → ZMod 2) :=
      @Finset.filter (n → ZMod 2) (fun v => v ∈ binRowSpace C.HX)
        (Classical.decPred _) Finset.univ
    ∑ u ∈ SX, pauliPhase eZ u = 0 := by
  intro SX
  have hne : C.HX.mulVec eZ ≠ 0 := heZ
  have hex : ∃ i : mx, C.HX.mulVec eZ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  let u₀ : n → ZMod 2 := fun j => C.HX i j
  have hu₀_mem : u₀ ∈ binRowSpace C.HX := by
    refine ⟨Pi.single i 1, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, u₀]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  have hdot_ne : dotProduct eZ u₀ ≠ 0 := by
    have hcomm : dotProduct eZ u₀ = C.HX.mulVec eZ i := by
      simp only [Matrix.mulVec, dotProduct, u₀]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    exact hi
  have hphase_neg : pauliPhase eZ u₀ = -1 := by
    simp [pauliPhase, hdot_ne]
  have hbij :
      (∑ u ∈ SX, pauliPhase eZ u) = ∑ u ∈ SX, pauliPhase eZ (u + u₀) := by
    symm
    refine Finset.sum_bij (fun u _ => u + u₀) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact Submodule.add_mem _ hu hu₀_mem
    · intro u₁ _ u₂ _ h
      exact add_right_cancel h
    · intro v hv
      simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v + u₀, ?_, ?_⟩
      · simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Submodule.add_mem _ hv hu₀_mem
      · rw [add_assoc, aux_zmod2_add_self, add_zero]
    · intro u _
      rfl
  have hneg : (∑ u ∈ SX, pauliPhase eZ u) = -(∑ u ∈ SX, pauliPhase eZ u) := by
    calc (∑ u ∈ SX, pauliPhase eZ u)
        = ∑ u ∈ SX, pauliPhase eZ (u + u₀) := hbij
      _ = ∑ u ∈ SX, pauliPhase eZ u * pauliPhase eZ u₀ :=
          Finset.sum_congr rfl fun u _ => aux_pauliPhase_add_right eZ u u₀
      _ = ∑ u ∈ SX, -(pauliPhase eZ u) :=
          Finset.sum_congr rfl fun u _ => by rw [hphase_neg]; ring
      _ = -(∑ u ∈ SX, pauliPhase eZ u) := Finset.sum_neg_distrib (f := fun u => pauliPhase eZ u)
  have h2 : (2 : ℂ) * (∑ u ∈ SX, pauliPhase eZ u) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma aux_kl_single {n mx mz k_idx : Type*}
    [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
    [Fintype k_idx] [DecidableEq k_idx]
    (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2))
    (hL_ker : ∀ i : k_idx, L i ∈ binKer C.HZ)
    (hL_indep : ∀ ℓ : k_idx → ZMod 2, (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0)
    (dX dZ : ℕ) (hdX : HasZDistanceAtLeast C dX) (hdZ : HasXDistanceAtLeast C dZ)
    (eX eZ : n → ZMod 2) (heX : hammingWeight eX < dX) (heZ : hammingWeight eZ < dZ) :
    open Classical in
    let V := cssEncodeIsometry C L
    let c : ℂ := if eX ∈ binRowSpace C.HX ∧ eZ ∈ binRowSpace C.HZ then 1 else 0
    V.conjTranspose * pauliOp eX eZ * V =
      c • (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ) := by
  classical
  intro V c
  let SX : Finset (n → ZMod 2) := Finset.univ.filter (fun v => v ∈ binRowSpace C.HX)
  have hrow_le_ker : binRowSpace C.HX ≤ binKer C.HZ := (aux_css_algebra_summary C).1
  ext ℓ₁ ℓ₂
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm :
      (∑ x : n → ZMod 2, V.conjTranspose ℓ₁ x * (pauliOp eX eZ * V) x ℓ₂) =
      ∑ x : n → ZMod 2,
        star (V x ℓ₁) * (pauliPhase eZ (x + eX) * V (x + eX) ℓ₂) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply, aux_pauliOp_mul_apply]
  rw [hterm]
  let r₁ : n → ZMod 2 := ∑ i : k_idx, ℓ₁ i • L i
  let r₂ : n → ZMod 2 := ∑ i : k_idx, ℓ₂ i • L i
  by_cases hcase : eX ∈ binRowSpace C.HX ∧ ℓ₁ = ℓ₂
  · rcases hcase with ⟨heX_mem, rfl⟩
    simp only [ite_true, mul_one]
    let amp : ℂ := ((Real.sqrt (SX.card : ℝ))⁻¹ : ℂ)
    have hsum_coset :
        (∑ x : n → ZMod 2, star (V x ℓ₁) * (pauliPhase eZ (x + eX) * V (x + eX) ℓ₁)) =
        (star amp * amp) * ∑ x ∈ Finset.univ.filter (fun x : n → ZMod 2 => x - r₁ ∈ binRowSpace C.HX),
          pauliPhase eZ (x + eX) := by
      rw [Finset.mul_sum]
      have h1 :
          (∑ x : n → ZMod 2, star (V x ℓ₁) * (pauliPhase eZ (x + eX) * V (x + eX) ℓ₁)) =
          ∑ x : n → ZMod 2,
            if x - r₁ ∈ binRowSpace C.HX then (star amp * amp) * pauliPhase eZ (x + eX) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (x + eX) - r₁ ∈ binRowSpace C.HX ↔ x - r₁ ∈ binRowSpace C.HX := by
          have hrew : (x + eX) - r₁ = (x - r₁) + eX := by abel
          rw [hrew]
          constructor
          · intro h
            have hsub := Submodule.sub_mem _ h heX_mem
            have heq : x - r₁ = (x - r₁) + eX - eX := by abel
            rw [heq]
            exact hsub
          · intro h; exact Submodule.add_mem _ h heX_mem
        simp only [V, cssEncodeIsometry, Matrix.of_apply, r₁, amp, SX]
        by_cases hx : x - ∑ i : k_idx, ℓ₁ i • L i ∈ binRowSpace C.HX
        · have hx' : (x + eX) - ∑ i : k_idx, ℓ₁ i • L i ∈ binRowSpace C.HX := hiff.mpr hx
          simp only [hx, hx', ite_true]
          ring
        · have hx' : (x + eX) - ∑ i : k_idx, ℓ₁ i • L i ∉ binRowSpace C.HX := mt hiff.mp hx
          simp only [hx, hx', ite_false, star_zero, zero_mul]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsum_coset]
    have hshift :
        (∑ x ∈ Finset.univ.filter (fun x : n → ZMod 2 => x - r₁ ∈ binRowSpace C.HX),
          pauliPhase eZ (x + eX)) =
        pauliPhase eZ (r₁ + eX) * ∑ u ∈ SX, pauliPhase eZ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x - r₁) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SX] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        exact sub_left_inj.mp h
      · intro u hu
        simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨u + r₁, ?_, add_sub_cancel_right u r₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
        exact hu
      · intro x _
        have hx_eq : x + eX = (r₁ + eX) + (x - r₁) := by abel
        rw [hx_eq, aux_pauliPhase_add_right]
    rw [hshift]
    by_cases heZ_mem : eZ ∈ binRowSpace C.HZ
    · simp only [c, heX_mem, heZ_mem, and_self, ite_true]
      have hr₁_ker : r₁ ∈ binKer C.HZ := aux_sum_smul_mem_binKer C L hL_ker ℓ₁
      have heX_ker : eX ∈ binKer C.HZ := hrow_le_ker heX_mem
      have hphase1 : pauliPhase eZ (r₁ + eX) = 1 := by
        have hdot := aux_dotProduct_eq_zero_of_rowSpace_ker C.HZ heZ_mem
          (Submodule.add_mem _ hr₁_ker heX_ker)
        simp [pauliPhase, hdot]
      have hsum_ones : (∑ u ∈ SX, pauliPhase eZ u) = (SX.card : ℂ) := by
        calc (∑ u ∈ SX, pauliPhase eZ u)
            = ∑ _u ∈ SX, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hdot := aux_dotProduct_eq_zero_of_rowSpace_ker C.HZ heZ_mem (hrow_le_ker hu)
              simp [pauliPhase, hdot]
          _ = (SX.card : ℂ) := by simp
      rw [hphase1, one_mul, hsum_ones]
      have hpos : 0 < SX.card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Submodule.zero_mem _⟩⟩
      have hnorm : (SX.card : ℂ) * (star amp * amp) = 1 := by
        have hamp : amp = (((Real.sqrt (SX.card : ℝ))⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
        rw [hamp]
        exact aux_nat_mul_inv_sqrt_sq SX.card hpos
      calc (star amp * amp) * (SX.card : ℂ) = (SX.card : ℂ) * (star amp * amp) := mul_comm _ _
        _ = 1 := hnorm
    · simp only [c, heZ_mem, and_false, ite_false]
      have heZ_not_ker : eZ ∉ binKer C.HX := by
        intro hker
        have hle := hdZ eZ hker heZ_mem
        omega
      have hzero : (∑ u ∈ SX, pauliPhase eZ u) = 0 := by
        simpa [SX] using aux_char_sum_eq_zero C eZ heZ_not_ker
      rw [hzero, mul_zero, mul_zero]
  · have hrhs : c * (if ℓ₁ = ℓ₂ then 1 else 0) = 0 := by
      by_cases h12 : ℓ₁ = ℓ₂
      · have heX_not : eX ∉ binRowSpace C.HX := fun h => hcase ⟨h, h12⟩
        simp [c, heX_not]
      · simp [h12]
    rw [hrhs]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [V, cssEncodeIsometry, Matrix.of_apply]
    by_cases h1 : x - r₁ ∈ binRowSpace C.HX
    · by_cases h2 : (x + eX) - r₂ ∈ binRowSpace C.HX
      · exfalso
        have hdiff : eX + (r₁ - r₂) ∈ binRowSpace C.HX := by
          have hsub := Submodule.sub_mem _ h2 h1
          have hrew : ((x + eX) - r₂) - (x - r₁) = eX + (r₁ - r₂) := by abel
          rw [← hrew]
          exact hsub
        have heX_ker : eX ∈ binKer C.HZ := by
          have hd_ker : eX + (r₁ - r₂) ∈ binKer C.HZ := hrow_le_ker hdiff
          have hr1_ker : r₁ ∈ binKer C.HZ := aux_sum_smul_mem_binKer C L hL_ker ℓ₁
          have hr2_ker : r₂ ∈ binKer C.HZ := aux_sum_smul_mem_binKer C L hL_ker ℓ₂
          have hsub_ker : r₁ - r₂ ∈ binKer C.HZ := Submodule.sub_mem _ hr1_ker hr2_ker
          have hres := Submodule.sub_mem _ hd_ker hsub_ker
          have heq : eX = eX + (r₁ - r₂) - (r₁ - r₂) := by abel
          rw [heq]
          exact hres
        have heX_mem : eX ∈ binRowSpace C.HX := by
          by_contra hnot
          have hle := hdX eX heX_ker hnot
          omega
        have hr_diff : r₁ - r₂ ∈ binRowSpace C.HX := by
          have hres := Submodule.sub_mem _ hdiff heX_mem
          have heq : r₁ - r₂ = eX + (r₁ - r₂) - eX := by abel
          rw [heq]
          exact hres
        have hlin : r₁ - r₂ = ∑ i : k_idx, (ℓ₁ - ℓ₂) i • L i := by
          funext j
          simp only [r₁, r₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc (∑ i : k_idx, ℓ₁ i * L i j) - (∑ i : k_idx, ℓ₂ i * L i j)
              = ∑ i : k_idx, (ℓ₁ i * L i j - ℓ₂ i * L i j) :=
                (Finset.sum_sub_distrib (fun i => ℓ₁ i * L i j) (fun i => ℓ₂ i * L i j)).symm
            _ = ∑ i : k_idx, (ℓ₁ i - ℓ₂ i) * L i j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
        rw [hlin] at hr_diff
        have h12 : ℓ₁ = ℓ₂ := sub_eq_zero.mp (hL_indep (ℓ₁ - ℓ₂) hr_diff)
        exact hcase ⟨heX_mem, h12⟩
      · simp only [r₂] at h2
        simp [h2]
    · simp only [r₁] at h1
      simp [h1]

theorem css_codespace_encoding_and_stabilizer_invariance :
    ∀ {n mx mz k_idx : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      [Fintype k_idx] [DecidableEq k_idx]
      (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)),
      (∀ i : k_idx, L i ∈ binKer C.HZ) →
      (∀ ℓ : k_idx → ZMod 2, (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0) →
      let V := cssEncodeIsometry C L
      IsIsometry V ∧
      (∀ ρ : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ,
        IsDensityMatrix ρ → IsDensityMatrix (V * ρ * V.conjTranspose)) ∧
      (∀ x ∈ binRowSpace C.HX, pauliOp x 0 * V = V) ∧
      (∀ z ∈ binRowSpace C.HZ, pauliOp 0 z * V = V) := by
  intro n mx mz k_idx _ _ _ _ _ _ _ _ C L hL_ker hL_indep
  have hIso : IsIsometry (cssEncodeIsometry C L) := by
    rw [aux_cssEncodeIsometry_eq_aux]
    exact aux_cssEncodeIsometry_isIsometry C L hL_indep
  refine ⟨hIso,
    fun ρ hρ => aux_isDensityMatrix_conj_isometry (cssEncodeIsometry C L) ρ hIso hρ,
    fun x hx => aux_pauliOp_X_stab C L hx,
    fun z hz => aux_pauliOp_Z_stab C L hL_ker hz⟩

theorem css_distance_implies_knill_laflamme :
    ∀ {n mx mz k_idx : Type}
      [Fintype n] [DecidableEq n] [Fintype mx] [DecidableEq mx] [Fintype mz] [DecidableEq mz]
      [Fintype k_idx] [DecidableEq k_idx]
      (C : CSSCode n mx mz) (L : k_idx → (n → ZMod 2)),
      (∀ i : k_idx, L i ∈ binKer C.HZ) →
      (∀ ℓ : k_idx → ZMod 2, (∑ i : k_idx, ℓ i • L i) ∈ binRowSpace C.HX → ℓ = 0) →
      ∀ (dX dZ : ℕ),
        HasZDistanceAtLeast C dX →
        HasXDistanceAtLeast C dZ →
        let V := cssEncodeIsometry C L
        let Pcode := V * V.conjTranspose
        (∀ eX eZ : n → ZMod 2,
          hammingWeight eX < dX → hammingWeight eZ < dZ →
          (open Classical in
            let c : ℂ := if eX ∈ binRowSpace C.HX ∧ eZ ∈ binRowSpace C.HZ then 1 else 0
            V.conjTranspose * pauliOp eX eZ * V =
              c • (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ) ∧
            Pcode * pauliOp eX eZ * Pcode = c • Pcode)) ∧
        (∀ eX₁ eZ₁ eX₂ eZ₂ : n → ZMod 2,
          hammingWeight eX₁ + hammingWeight eX₂ < dX →
          hammingWeight eZ₁ + hammingWeight eZ₂ < dZ →
          (open Classical in
            let c : ℂ :=
              if eX₁ + eX₂ ∈ binRowSpace C.HX ∧ eZ₁ + eZ₂ ∈ binRowSpace C.HZ then
                pauliPhase eZ₁ (eX₁ + eX₂)
              else 0
            V.conjTranspose * ((pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂) * V =
              c • (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ) ∧
            Pcode * ((pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂) * Pcode =
              c • Pcode)) := by
  classical
  intro n mx mz k_idx _ _ _ _ _ _ _ _ C L hL_ker hL_indep dX dZ hdX hdZ
  dsimp only
  let V := cssEncodeIsometry C L
  let Pcode := V * V.conjTranspose
  refine ⟨?_, ?_⟩
  · intro eX eZ heX heZ
    have hV : V.conjTranspose * pauliOp eX eZ * V =
        (if eX ∈ binRowSpace C.HX ∧ eZ ∈ binRowSpace C.HZ then (1 : ℂ) else 0) •
          (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ) :=
      aux_kl_single C L hL_ker hL_indep dX dZ hdX hdZ eX eZ heX heZ
    refine ⟨hV, ?_⟩
    calc Pcode * pauliOp eX eZ * Pcode
        = V * (V.conjTranspose * pauliOp eX eZ * V) * V.conjTranspose := by
          simp only [Pcode, Matrix.mul_assoc]
      _ = V * ((if eX ∈ binRowSpace C.HX ∧ eZ ∈ binRowSpace C.HZ then (1 : ℂ) else 0) •
            (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ)) * V.conjTranspose := by rw [hV]
      _ = (if eX ∈ binRowSpace C.HX ∧ eZ ∈ binRowSpace C.HZ then (1 : ℂ) else 0) • Pcode := by
          simp only [Pcode, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  · intro eX₁ eZ₁ eX₂ eZ₂ heX heZ
    have heX' : hammingWeight (eX₁ + eX₂) < dX :=
      lt_of_le_of_lt (aux_hammingWeight_add_le eX₁ eX₂) heX
    have heZ' : hammingWeight (eZ₁ + eZ₂) < dZ :=
      lt_of_le_of_lt (aux_hammingWeight_add_le eZ₁ eZ₂) heZ
    have hsingle := aux_kl_single C L hL_ker hL_indep dX dZ hdX hdZ
      (eX₁ + eX₂) (eZ₁ + eZ₂) heX' heZ'
    have hprod := aux_pauliOp_conjTranspose_mul eX₁ eZ₁ eX₂ eZ₂
    have hV :
        V.conjTranspose * ((pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂) * V =
          (if eX₁ + eX₂ ∈ binRowSpace C.HX ∧ eZ₁ + eZ₂ ∈ binRowSpace C.HZ then
            pauliPhase eZ₁ (eX₁ + eX₂)
          else 0) • (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ) := by
      rw [hprod, Matrix.mul_smul, Matrix.smul_mul, hsingle, smul_smul]
      congr 1
      split_ifs <;> simp
    refine ⟨hV, ?_⟩
    calc Pcode * ((pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂) * Pcode
        = V * (V.conjTranspose * ((pauliOp eX₁ eZ₁).conjTranspose * pauliOp eX₂ eZ₂) * V) *
            V.conjTranspose := by
          simp only [Pcode, Matrix.mul_assoc]
      _ = V * ((if eX₁ + eX₂ ∈ binRowSpace C.HX ∧ eZ₁ + eZ₂ ∈ binRowSpace C.HZ then
              pauliPhase eZ₁ (eX₁ + eX₂)
            else 0) • (1 : Matrix (k_idx → ZMod 2) (k_idx → ZMod 2) ℂ)) * V.conjTranspose := by
          rw [hV]
      _ = (if eX₁ + eX₂ ∈ binRowSpace C.HX ∧ eZ₁ + eZ₂ ∈ binRowSpace C.HZ then
            pauliPhase eZ₁ (eX₁ + eX₂)
          else 0) • Pcode := by
          simp only [Pcode, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]


end QTEQLDPC

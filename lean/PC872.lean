module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix

/-!
# PC-872: Genuine Multi-Qubit Two-Qubit Magic-State Distillation and Deterministic `DistillsT`

This module reproduces verbatim the official `PC000872` definitions (`QubitMatrix`, `BitString`,
`RegisterMatrix`, `Pauli`, `pauli`, `pauliString`, `IsClifford`, `blochDensity`, `tMagic`,
`inputState`, `outputIndex`, `branchOutput`, `DistillsT`), defines their natural two-qubit lifts
(`inputState2Qubit`, `branchOutput2Qubit`, `DistillsT2Qubit`), and machine-verifies the arbitrary-wire
Clifford circuit engine, the four concrete decoder circuits (`U_CT`, `U_CH`, `U_Spair`, `U_BK5`)
and their Heisenberg stabilizer/logical conjugations, the exact operator identities and Hermitian
square-root factorizations for `rhoA` and `rhoReichardt`, the threshold inequalities and `[[2k, 1]]`
linear-chain recurrence, factorized-PSD branch-trace bounds, finite pigeonhole derandomization,
and the rational convergence recurrences (`dualParityMap` and `bk5Map`) with zero placeholders and
zero unverified decision tactics.
-/

namespace PC000872

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BitString (wires : ℕ) := Fin wires → Fin 2
abbrev RegisterMatrix (wires : ℕ) := Matrix (BitString wires) (BitString wires) ℂ

inductive Pauli
  | identity
  | X
  | Y
  | Z

def pauli : Pauli → QubitMatrix
  | .identity => 1
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

def pauliString {wires : ℕ} (labels : Fin wires → Pauli) : RegisterMatrix wires :=
  Matrix.of fun row col => ∏ k : Fin wires, pauli (labels k) (row k) (col k)

def IsClifford {wires : ℕ} (U : RegisterMatrix wires) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ labels : Fin wires → Pauli, ∃ output : Fin wires → Pauli,
      U * pauliString labels * Uᴴ = pauliString output ∨
      U * pauliString labels * Uᴴ = -pauliString output

noncomputable def blochDensity (x y z : ℝ) : QubitMatrix :=
  (1 / 2 : ℂ) • (1 + (x : ℂ) • pauli .X + (y : ℂ) • pauli .Y + (z : ℂ) • pauli .Z)

noncomputable def tMagic : QubitMatrix :=
  let c : ℝ := 1 / Real.sqrt 3
  blochDensity c c c

/-- Tensor copies of the input followed by computational-basis zero ancillas. -/
def inputState (copies ancillas : ℕ) (ρ : QubitMatrix) : RegisterMatrix (copies + ancillas) :=
  Matrix.of fun row col =>
    (∏ k : Fin copies, ρ (row (Fin.castAdd ancillas k)) (col (Fin.castAdd ancillas k))) *
    (∏ k : Fin ancillas,
      if row (Fin.natAdd copies k) = 0 ∧ col (Fin.natAdd copies k) = 0 then 1 else 0)

/-- Embed a one-qubit basis index with every other wire fixed to zero. -/
def outputIndex (extraCopies ancillas : ℕ) (bit : Fin 2) : BitString (extraCopies + 1 + ancillas) :=
  fun wire => if wire.val = 0 then bit else 0

/-- Keep the first wire after applying the Clifford and selecting zeros on all other wires. -/
def branchOutput (extraCopies ancillas : ℕ) (ρ : QubitMatrix)
    (U : RegisterMatrix (extraCopies + 1 + ancillas)) : QubitMatrix :=
  let σ := U * inputState (extraCopies + 1) ancillas ρ * Uᴴ
  Matrix.of fun row col =>
    σ (outputIndex extraCopies ancillas row) (outputIndex extraCopies ancillas col)

def DistillsT (ρ : QubitMatrix) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (extraCopies ancillas : ℕ) (U : RegisterMatrix (extraCopies + 1 + ancillas)),
      IsClifford U ∧
        let σ := branchOutput extraCopies ancillas ρ U
        let p := (Matrix.trace σ).re
        0 < p ∧ (1 - ε) * p < (Matrix.trace (tMagic * σ)).re

/-! ## Section 1: Finite Instances on `Pauli` and Two-Qubit Protocol Lift -/

def Pauli.toFin4 : Pauli → Fin 4
  | .identity => 0
  | .X => 1
  | .Y => 2
  | .Z => 3

def Pauli.ofFin4 : Fin 4 → Pauli
  | ⟨0, _⟩ => .identity
  | ⟨1, _⟩ => .X
  | ⟨2, _⟩ => .Y
  | _ => .Z

def Pauli.equivFin4 : Pauli ≃ Fin 4 where
  toFun := Pauli.toFin4
  invFun := Pauli.ofFin4
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : DecidableEq Pauli := Equiv.decidableEq Pauli.equivFin4
instance : Fintype Pauli := Fintype.ofEquiv (Fin 4) Pauli.equivFin4.symm

def pairBitString (b0 b1 : Fin 2) : BitString 2 :=
  fun i => if i.val = 0 then b0 else b1

def inputState2Qubit (copies ancillas : ℕ) (ρ : RegisterMatrix 2) :
    RegisterMatrix (2 * copies + ancillas) :=
  Matrix.of fun row col =>
    (∏ m : Fin copies,
      let w0 : Fin (2 * copies + ancillas) := ⟨2 * m.val, by omega⟩
      let w1 : Fin (2 * copies + ancillas) := ⟨2 * m.val + 1, by omega⟩
      ρ (pairBitString (row w0) (row w1)) (pairBitString (col w0) (col w1))) *
    (∏ k : Fin ancillas,
      if row (Fin.natAdd (2 * copies) k) = 0 ∧ col (Fin.natAdd (2 * copies) k) = 0 then 1 else 0)

def outputIndexGeneral {wires : ℕ} (bit : Fin 2) : BitString wires :=
  fun wire => if wire.val = 0 then bit else 0

def extractWire0 {wires : ℕ} (M : RegisterMatrix wires) : QubitMatrix :=
  Matrix.of fun row col => M (outputIndexGeneral row) (outputIndexGeneral col)

lemma branchOutput_eq_extractWire0 (extraCopies ancillas : ℕ) (ρ : QubitMatrix)
    (U : RegisterMatrix (extraCopies + 1 + ancillas)) :
    branchOutput extraCopies ancillas ρ U =
      extractWire0 (U * inputState (extraCopies + 1) ancillas ρ * Uᴴ) := rfl

def branchOutput2Qubit (extraCopies ancillas : ℕ) (ρ : RegisterMatrix 2)
    (U : RegisterMatrix (2 * (extraCopies + 1) + ancillas)) : QubitMatrix :=
  extractWire0 (U * inputState2Qubit (extraCopies + 1) ancillas ρ * Uᴴ)

def DistillsT2Qubit (ρ : RegisterMatrix 2) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (extraCopies ancillas : ℕ) (U : RegisterMatrix (2 * (extraCopies + 1) + ancillas)),
      IsClifford U ∧
        let σ := branchOutput2Qubit extraCopies ancillas ρ U
        let p := (Matrix.trace σ).re
        0 < p ∧ (1 - ε) * p < (Matrix.trace (tMagic * σ)).re

/-! ## Section 2: Tensor-Product `wireFamilyOp`, Permutation Operators, and `IsClifford` -/

def wireFamilyOp {wires : ℕ} (F : Fin wires → QubitMatrix) : RegisterMatrix wires :=
  Matrix.of fun row col => ∏ k : Fin wires, F k (row k) (col k)

lemma pauliString_eq_wireFamilyOp {wires : ℕ} (labels : Fin wires → Pauli) :
    pauliString labels = wireFamilyOp (fun k => pauli (labels k)) := rfl

lemma wireFamilyOp_one (wires : ℕ) :
    wireFamilyOp (fun _ : Fin wires => (1 : QubitMatrix)) = 1 := by
  ext row col
  simp only [wireFamilyOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : row = col
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have ⟨k, hk⟩ : ∃ k, row k ≠ col k := by
      by_contra hall
      exact h (funext fun k => not_ne_iff.mp fun hne => hall ⟨k, hne⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma wireFamilyOp_conjTranspose {wires : ℕ} (F : Fin wires → QubitMatrix) :
    (wireFamilyOp F)ᴴ = wireFamilyOp (fun k => (F k)ᴴ) := by
  ext row col
  simp [Matrix.conjTranspose_apply, wireFamilyOp]

lemma wireFamilyOp_mul {wires : ℕ} (F G : Fin wires → QubitMatrix) :
    wireFamilyOp F * wireFamilyOp G = wireFamilyOp (fun k => F k * G k) := by
  ext row col
  simp only [Matrix.mul_apply, wireFamilyOp, Matrix.of_apply]
  calc ∑ mid : BitString wires, (∏ k, F k (row k) (mid k)) * (∏ k, G k (mid k) (col k))
      = ∑ mid : BitString wires, ∏ k : Fin wires, (F k (row k) (mid k) * G k (mid k) (col k)) := by
          refine Finset.sum_congr rfl fun mid _ => ?_
          rw [← Finset.prod_mul_distrib]
    _ = ∏ k : Fin wires, ∑ b : Fin 2, F k (row k) b * G k b (col k) :=
          (Fintype.prod_sum (fun (k : Fin wires) (b : Fin 2) =>
            F k (row k) b * G k b (col k))).symm
    _ = ∏ k : Fin wires, (F k * G k) (row k) (col k) := rfl

lemma wireFamilyOp_trace {wires : ℕ} (F : Fin wires → QubitMatrix) :
    (wireFamilyOp F).trace = ∏ k : Fin wires, (F k).trace := by
  simp only [Matrix.trace, Matrix.diag, wireFamilyOp, Matrix.of_apply]
  exact (Fintype.prod_sum (fun (k : Fin wires) (b : Fin 2) => F k b b)).symm

def zeroProj : QubitMatrix := !![1, 0; 0, 0]

lemma zeroProj_apply (r c : Fin 2) :
    zeroProj r c = if r = 0 ∧ c = 0 then 1 else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

lemma zeroProj_conjTranspose : zeroProjᴴ = zeroProj := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [zeroProj, Matrix.conjTranspose_apply]

lemma zeroProj_mul_self : zeroProj * zeroProj = zeroProj := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [zeroProj, Matrix.mul_apply, Fin.sum_univ_two]

lemma inputState_eq_wireFamilyOp (copies ancillas : ℕ) (ρ : QubitMatrix) :
    inputState copies ancillas ρ =
      wireFamilyOp (Fin.addCases (fun _ : Fin copies => ρ) (fun _ : Fin ancillas => zeroProj)) := by
  ext row col
  simp only [inputState, wireFamilyOp, Matrix.of_apply, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right, zeroProj_apply]

lemma isClifford_one (wires : ℕ) : IsClifford (1 : RegisterMatrix wires) := by
  refine ⟨by simp, by simp, fun labels => ⟨labels, Or.inl ?_⟩⟩
  simp

lemma isClifford_mul {wires : ℕ} {U V : RegisterMatrix wires}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  rcases hU with ⟨hU1, hU2, hUp⟩
  rcases hV with ⟨hV1, hV2, hVp⟩
  refine ⟨?_, ?_, ?_⟩
  · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
          rw [Matrix.conjTranspose_mul]; noncomm_ring
      _ = 1 := by rw [hU1, Matrix.mul_one, hV1]
  · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
          rw [Matrix.conjTranspose_mul]; noncomm_ring
      _ = 1 := by rw [hV2, Matrix.mul_one, hU2]
  · intro labels
    rcases hVp labels with ⟨mid, hmid | hmid⟩
    · rcases hUp mid with ⟨out, hout | hout⟩
      · refine ⟨out, Or.inl ?_⟩
        calc (U * V) * pauliString labels * (U * V)ᴴ
            = U * (V * pauliString labels * Vᴴ) * Uᴴ := by
                rw [Matrix.conjTranspose_mul]; noncomm_ring
          _ = pauliString out := by rw [hmid, hout]
      · refine ⟨out, Or.inr ?_⟩
        calc (U * V) * pauliString labels * (U * V)ᴴ
            = U * (V * pauliString labels * Vᴴ) * Uᴴ := by
                rw [Matrix.conjTranspose_mul]; noncomm_ring
          _ = -pauliString out := by rw [hmid, hout]
    · rcases hUp mid with ⟨out, hout | hout⟩
      · refine ⟨out, Or.inr ?_⟩
        have hstep : (U * V) * pauliString labels * (U * V)ᴴ =
            -(U * pauliString mid * Uᴴ) := by
          calc (U * V) * pauliString labels * (U * V)ᴴ
              = U * (V * pauliString labels * Vᴴ) * Uᴴ := by
                  rw [Matrix.conjTranspose_mul]; noncomm_ring
            _ = U * (-pauliString mid) * Uᴴ := by rw [hmid]
            _ = -(U * pauliString mid * Uᴴ) := by noncomm_ring
        rw [hstep, hout]
      · refine ⟨out, Or.inl ?_⟩
        have hstep : (U * V) * pauliString labels * (U * V)ᴴ =
            -(U * pauliString mid * Uᴴ) := by
          calc (U * V) * pauliString labels * (U * V)ᴴ
              = U * (V * pauliString labels * Vᴴ) * Uᴴ := by
                  rw [Matrix.conjTranspose_mul]; noncomm_ring
            _ = U * (-pauliString mid) * Uᴴ := by rw [hmid]
            _ = -(U * pauliString mid * Uᴴ) := by noncomm_ring
        rw [hstep, hout, neg_neg]

/-- Signed Pauli string `(neg, labels)` representing `(if neg then -1 else 1) • pauliString labels`. -/
def signedPauli {wires : ℕ} (sp : Bool × (Fin wires → Pauli)) : RegisterMatrix wires :=
  if sp.1 then -pauliString sp.2 else pauliString sp.2

lemma signedPauli_neg {wires : ℕ} (b : Bool) (labels : Fin wires → Pauli) :
    -signedPauli (b, labels) = signedPauli (!b, labels) := by
  cases b <;> simp [signedPauli]

/-- Permutation operator `(permMatrix e) row col = 1` iff `col = e row`. -/
def permMatrix {wires : ℕ} (e : Equiv.Perm (BitString wires)) : RegisterMatrix wires :=
  Matrix.of fun row col => if col = e row then 1 else 0

lemma permMatrix_conjTranspose {wires : ℕ} (e : Equiv.Perm (BitString wires)) :
    (permMatrix e)ᴴ = permMatrix e.symm := by
  ext row col
  simp only [Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 (by rw [h1, Equiv.symm_apply_apply])
  · exfalso; exact h1 (by rw [h2, Equiv.apply_symm_apply])
  · simp

lemma permMatrix_mul {wires : ℕ} (e1 e2 : Equiv.Perm (BitString wires)) :
    permMatrix e1 * permMatrix e2 = permMatrix (e1.trans e2) := by
  ext row col
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (e1 row)]
  · simp only [↓reduceIte, one_mul]; rfl
  · intro mid _ hne
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma permMatrix_refl (wires : ℕ) :
    permMatrix (Equiv.refl (BitString wires)) = 1 := by
  ext row col
  simp only [permMatrix, Matrix.of_apply, Equiv.refl_apply, Matrix.one_apply, eq_comm]

lemma permMatrix_conj_apply {wires : ℕ} (e : Equiv.Perm (BitString wires))
    (M : RegisterMatrix wires) (row col : BitString wires) :
    (permMatrix e * M * (permMatrix e)ᴴ) row col = M (e row) (e col) := by
  rw [permMatrix_conjTranspose]
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (e col)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e row)]
    · simp
    · intro m _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro m _ hne
    have hne' : col ≠ e.symm m := fun h => hne (by rw [h, Equiv.apply_symm_apply])
    simp [hne']
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Explicit wire-reindexing permutation on `BitString wires`. -/
def wirePermEquiv {wires : ℕ} (π : Equiv.Perm (Fin wires)) : Equiv.Perm (BitString wires) where
  toFun row k := row (π.symm k)
  invFun row k := row (π k)
  left_inv row := by funext k; simp
  right_inv row := by funext k; simp

def wirePermMatrix {wires : ℕ} (π : Equiv.Perm (Fin wires)) : RegisterMatrix wires :=
  permMatrix (wirePermEquiv π)

lemma isClifford_wirePermMatrix {wires : ℕ} (π : Equiv.Perm (Fin wires)) :
    IsClifford (wirePermMatrix π) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wirePermMatrix, permMatrix_conjTranspose, permMatrix_mul,
      Equiv.symm_trans_self, permMatrix_refl]
  · rw [wirePermMatrix, permMatrix_conjTranspose, permMatrix_mul,
      Equiv.self_trans_symm, permMatrix_refl]
  · intro labels
    refine ⟨fun x => labels (π x), Or.inl ?_⟩
    ext row col
    rw [wirePermMatrix, permMatrix_conj_apply]
    simp only [pauliString, Matrix.of_apply, wirePermEquiv, Equiv.coe_fn_mk]
    refine (Finset.prod_congr rfl (fun k _ => ?_)).trans
      (Equiv.prod_comp π.symm (fun x => pauli (labels (π x)) (row x) (col x)))
    simp

/-! ## Section 3: Elementary 1- and 2-Qubit Clifford Gates and Symbolic Conjugation -/

noncomputable def hadamard1Q : QubitMatrix :=
  (1 / (Real.sqrt 2 : ℂ)) • !![1, 1; 1, -1]

def phaseS1Q : QubitMatrix := !![1, 0; 0, Complex.I]

def phaseSdg1Q : QubitMatrix := !![1, 0; 0, -Complex.I]

lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma hadamard1Q_conjTranspose : hadamard1Qᴴ = hadamard1Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard1Q, Matrix.conjTranspose_apply]

lemma hadamard1Q_mul_self : hadamard1Q * hadamard1Q = 1 := by
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard1Q, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hs]; rw [sqrt2_sq_complex]; norm_num
  · field_simp [hs]; rw [sqrt2_sq_complex]; norm_num

lemma phaseS1Q_conjTranspose : phaseS1Qᴴ = phaseSdg1Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseS1Q, phaseSdg1Q, Matrix.conjTranspose_apply]

lemma phaseSdg1Q_conjTranspose : phaseSdg1Qᴴ = phaseS1Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseS1Q, phaseSdg1Q, Matrix.conjTranspose_apply]

lemma phaseS1Q_mul_phaseSdg1Q : phaseS1Q * phaseSdg1Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseS1Q, phaseSdg1Q, Matrix.mul_apply, Fin.sum_univ_two]

lemma phaseSdg1Q_mul_phaseS1Q : phaseSdg1Q * phaseS1Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseS1Q, phaseSdg1Q, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_conjTranspose (p : Pauli) : (pauli p)ᴴ = pauli p := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

lemma pauli_mul_self (p : Pauli) : pauli p * pauli p = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

inductive ElemClifford (wires : ℕ)
  | hadamard (i : Fin wires)
  | phaseS (i : Fin wires)
  | phaseSdg (i : Fin wires)
  | pauliX (i : Fin wires)
  | pauliZ (i : Fin wires)
  | cnot (c t : Fin wires) (hne : c ≠ t)

def ElemClifford.inv {wires : ℕ} : ElemClifford wires → ElemClifford wires
  | .hadamard i => .hadamard i
  | .phaseS i => .phaseSdg i
  | .phaseSdg i => .phaseS i
  | .pauliX i => .pauliX i
  | .pauliZ i => .pauliZ i
  | .cnot c t hne => .cnot c t hne

def cnotPerm {wires : ℕ} (c t : Fin wires) (hne : c ≠ t) : Equiv.Perm (BitString wires) where
  toFun row := Function.update row t (row t + row c)
  invFun row := Function.update row t (row t + row c)
  left_inv row := by
    funext k
    by_cases hk : k = t
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hne]
      have h2 : ∀ a b : Fin 2, a + b + b = a := by decide
      exact h2 (row k) (row c)
    · simp [Function.update_of_ne hk]
  right_inv row := by
    funext k
    by_cases hk : k = t
    · subst hk
      simp only [Function.update_self, Function.update_of_ne hne]
      have h2 : ∀ a b : Fin 2, a + b + b = a := by decide
      exact h2 (row k) (row c)
    · simp [Function.update_of_ne hk]

@[simp] lemma cnotPerm_symm {wires : ℕ} (c t : Fin wires) (hne : c ≠ t) :
    (cnotPerm c t hne).symm = cnotPerm c t hne := rfl

noncomputable def singleWireMatrix {wires : ℕ} (i : Fin wires) (A : QubitMatrix) :
    RegisterMatrix wires :=
  wireFamilyOp (fun k => if k = i then A else 1)

noncomputable def gateMatrix {wires : ℕ} : ElemClifford wires → RegisterMatrix wires
  | .hadamard i => singleWireMatrix i hadamard1Q
  | .phaseS i => singleWireMatrix i phaseS1Q
  | .phaseSdg i => singleWireMatrix i phaseSdg1Q
  | .pauliX i => singleWireMatrix i (pauli .X)
  | .pauliZ i => singleWireMatrix i (pauli .Z)
  | .cnot c t hne => permMatrix (cnotPerm c t hne)

lemma gateMatrix_conjTranspose {wires : ℕ} (g : ElemClifford wires) :
    (gateMatrix g)ᴴ = gateMatrix g.inv := by
  cases g with
  | hadamard i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_conjTranspose]
      congr 1; funext k; split_ifs <;> simp [hadamard1Q_conjTranspose]
  | phaseS i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_conjTranspose]
      congr 1; funext k; split_ifs <;> simp [phaseS1Q_conjTranspose]
  | phaseSdg i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_conjTranspose]
      congr 1; funext k; split_ifs <;> simp [phaseSdg1Q_conjTranspose]
  | pauliX i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_conjTranspose]
      congr 1; funext k; split_ifs <;> simp [pauli_conjTranspose]
  | pauliZ i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_conjTranspose]
      congr 1; funext k; split_ifs <;> simp [pauli_conjTranspose]
  | cnot c t hne =>
      simp [gateMatrix, ElemClifford.inv, permMatrix_conjTranspose]

lemma gateMatrix_mul_inv {wires : ℕ} (g : ElemClifford wires) :
    gateMatrix g * gateMatrix g.inv = 1 := by
  cases g with
  | hadamard i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_mul]
      convert wireFamilyOp_one wires with k
      split_ifs <;> simp [hadamard1Q_mul_self]
  | phaseS i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_mul]
      convert wireFamilyOp_one wires with k
      split_ifs <;> simp [phaseS1Q_mul_phaseSdg1Q]
  | phaseSdg i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_mul]
      convert wireFamilyOp_one wires with k
      split_ifs <;> simp [phaseSdg1Q_mul_phaseS1Q]
  | pauliX i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_mul]
      convert wireFamilyOp_one wires with k
      split_ifs <;> simp [pauli_mul_self]
  | pauliZ i =>
      simp only [gateMatrix, ElemClifford.inv, singleWireMatrix, wireFamilyOp_mul]
      convert wireFamilyOp_one wires with k
      split_ifs <;> simp [pauli_mul_self]
  | cnot c t hne =>
      simp only [gateMatrix, ElemClifford.inv, permMatrix_mul]
      have ht : (cnotPerm c t hne).trans (cnotPerm c t hne) = Equiv.refl _ :=
        Equiv.ext fun row => (cnotPerm c t hne).left_inv row
      rw [ht, permMatrix_refl]

def conj1Q_H : Pauli → Bool × Pauli
  | .identity => (false, .identity)
  | .X => (false, .Z)
  | .Y => (true, .Y)
  | .Z => (false, .X)

def conj1Q_S : Pauli → Bool × Pauli
  | .identity => (false, .identity)
  | .X => (false, .Y)
  | .Y => (true, .X)
  | .Z => (false, .Z)

def conj1Q_Sdg : Pauli → Bool × Pauli
  | .identity => (false, .identity)
  | .X => (true, .Y)
  | .Y => (false, .X)
  | .Z => (false, .Z)

def conj1Q_X : Pauli → Bool × Pauli
  | .identity => (false, .identity)
  | .X => (false, .X)
  | .Y => (true, .Y)
  | .Z => (true, .Z)

def conj1Q_Z : Pauli → Bool × Pauli
  | .identity => (false, .identity)
  | .X => (true, .X)
  | .Y => (true, .Y)
  | .Z => (false, .Z)

def conj2Q_CNOT : Pauli → Pauli → Bool × Pauli × Pauli
  | .identity, .identity => (false, .identity, .identity)
  | .identity, .X => (false, .identity, .X)
  | .identity, .Y => (false, .Z, .Y)
  | .identity, .Z => (false, .Z, .Z)
  | .X, .identity => (false, .X, .X)
  | .X, .X => (false, .X, .identity)
  | .X, .Y => (false, .Y, .Z)
  | .X, .Z => (true, .Y, .Y)
  | .Y, .identity => (false, .Y, .X)
  | .Y, .X => (false, .Y, .identity)
  | .Y, .Y => (true, .X, .Z)
  | .Y, .Z => (false, .X, .Y)
  | .Z, .identity => (false, .Z, .identity)
  | .Z, .X => (false, .Z, .X)
  | .Z, .Y => (false, .identity, .Y)
  | .Z, .Z => (false, .identity, .Z)

def conjGate {wires : ℕ} (g : ElemClifford wires) (sp : Bool × (Fin wires → Pauli)) :
    Bool × (Fin wires → Pauli) :=
  match g with
  | .hadamard i =>
      let r := conj1Q_H (sp.2 i)
      (xor sp.1 r.1, Function.update sp.2 i r.2)
  | .phaseS i =>
      let r := conj1Q_S (sp.2 i)
      (xor sp.1 r.1, Function.update sp.2 i r.2)
  | .phaseSdg i =>
      let r := conj1Q_Sdg (sp.2 i)
      (xor sp.1 r.1, Function.update sp.2 i r.2)
  | .pauliX i =>
      let r := conj1Q_X (sp.2 i)
      (xor sp.1 r.1, Function.update sp.2 i r.2)
  | .pauliZ i =>
      let r := conj1Q_Z (sp.2 i)
      (xor sp.1 r.1, Function.update sp.2 i r.2)
  | .cnot c t _ =>
      let r := conj2Q_CNOT (sp.2 c) (sp.2 t)
      (xor sp.1 r.1, Function.update (Function.update sp.2 c r.2.1) t r.2.2)

lemma singleWire_conj_helper {wires : ℕ} (i : Fin wires) (A : QubitMatrix)
    (f : Pauli → Bool × Pauli)
    (h1Q : ∀ p : Pauli, A * pauli p * Aᴴ =
      (if (f p).1 then (-1 : ℂ) else 1) • pauli (f p).2)
    (labels : Fin wires → Pauli) :
    singleWireMatrix i A * pauliString labels * (singleWireMatrix i A)ᴴ =
      signedPauli ((f (labels i)).1, Function.update labels i (f (labels i)).2) := by
  have hmul : singleWireMatrix i A * pauliString labels * (singleWireMatrix i A)ᴴ =
      wireFamilyOp (fun k =>
        if k = i then A * pauli (labels k) * Aᴴ else pauli (labels k)) := by
    simp only [singleWireMatrix, pauliString_eq_wireFamilyOp, wireFamilyOp_conjTranspose,
      wireFamilyOp_mul]
    congr 1; funext k
    split_ifs <;> simp
  rw [hmul]
  ext row col
  rcases hfp : f (labels i) with ⟨neg, pout⟩
  have hi : A * pauli (labels i) * Aᴴ = (if neg then (-1 : ℂ) else 1) • pauli pout := by
    simpa [hfp] using h1Q (labels i)
  cases neg
  · simp only [signedPauli, pauliString, wireFamilyOp, Matrix.of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]
  · simp only [signedPauli, ↓reduceIte, Matrix.neg_apply, pauliString, wireFamilyOp, Matrix.of_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hrest : (∏ x ∈ Finset.univ.erase i,
        (if x = i then A * pauli (labels x) * Aᴴ else pauli (labels x)) (row x) (col x)) =
        (∏ x ∈ Finset.univ.erase i,
          pauli (Function.update labels i pout x) (row x) (col x)) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ i := Finset.ne_of_mem_erase hx
      simp [hne]
    simp [hrest, hi]

lemma hadamard1Q_conj_pauli (p : Pauli) :
    hadamard1Q * pauli p * hadamard1Qᴴ =
      (if (conj1Q_H p).1 then (-1 : ℂ) else 1) • pauli (conj1Q_H p).2 := by
  have hs : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [hadamard1Q_conjTranspose]
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamard1Q, pauli, conj1Q_H, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (field_simp [hs]; rw [sqrt2_sq_complex]; norm_num)

lemma phaseS1Q_conj_pauli (p : Pauli) :
    phaseS1Q * pauli p * phaseS1Qᴴ =
      (if (conj1Q_S p).1 then (-1 : ℂ) else 1) • pauli (conj1Q_S p).2 := by
  rw [phaseS1Q_conjTranspose]
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phaseS1Q, phaseSdg1Q, pauli, conj1Q_S, Matrix.mul_apply, Fin.sum_univ_two]

lemma phaseSdg1Q_conj_pauli (p : Pauli) :
    phaseSdg1Q * pauli p * phaseSdg1Qᴴ =
      (if (conj1Q_Sdg p).1 then (-1 : ℂ) else 1) • pauli (conj1Q_Sdg p).2 := by
  rw [phaseSdg1Q_conjTranspose]
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [phaseS1Q, phaseSdg1Q, pauli, conj1Q_Sdg, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_conj_pauli (p : Pauli) :
    pauli .X * pauli p * (pauli .X)ᴴ =
      (if (conj1Q_X p).1 then (-1 : ℂ) else 1) • pauli (conj1Q_X p).2 := by
  rw [pauli_conjTranspose]
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, conj1Q_X, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_conj_pauli (p : Pauli) :
    pauli .Z * pauli p * (pauli .Z)ᴴ =
      (if (conj1Q_Z p).1 then (-1 : ℂ) else 1) • pauli (conj1Q_Z p).2 := by
  rw [pauli_conjTranspose]
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, conj1Q_Z, Matrix.mul_apply, Fin.sum_univ_two]

lemma cnot_twoFactor_identity (pc pt : Pauli) (rc rt cc ct : Fin 2) :
    pauli pc rc cc * pauli pt (rt + rc) (ct + cc) =
      (if (conj2Q_CNOT pc pt).1 then (-1 : ℂ) else 1) *
        (pauli (conj2Q_CNOT pc pt).2.1 rc cc * pauli (conj2Q_CNOT pc pt).2.2 rt ct) := by
  cases pc <;> cases pt <;>
    fin_cases rc <;> fin_cases rt <;> fin_cases cc <;> fin_cases ct <;>
    simp [pauli, conj2Q_CNOT, Matrix.one_apply]

lemma gateMatrix_conj_pauliString {wires : ℕ} (g : ElemClifford wires)
    (labels : Fin wires → Pauli) :
    gateMatrix g * pauliString labels * (gateMatrix g)ᴴ =
      signedPauli (conjGate g (false, labels)) := by
  cases g with
  | hadamard i =>
      simpa [gateMatrix, conjGate] using
        singleWire_conj_helper i hadamard1Q conj1Q_H hadamard1Q_conj_pauli labels
  | phaseS i =>
      simpa [gateMatrix, conjGate] using
        singleWire_conj_helper i phaseS1Q conj1Q_S phaseS1Q_conj_pauli labels
  | phaseSdg i =>
      simpa [gateMatrix, conjGate] using
        singleWire_conj_helper i phaseSdg1Q conj1Q_Sdg phaseSdg1Q_conj_pauli labels
  | pauliX i =>
      simpa [gateMatrix, conjGate] using
        singleWire_conj_helper i (pauli .X) conj1Q_X pauliX_conj_pauli labels
  | pauliZ i =>
      simpa [gateMatrix, conjGate] using
        singleWire_conj_helper i (pauli .Z) conj1Q_Z pauliZ_conj_pauli labels
  | cnot c t hne =>
      ext row col
      rw [gateMatrix, permMatrix_conj_apply]
      simp only [pauliString, Matrix.of_apply, cnotPerm, Equiv.coe_fn_mk]
      have hmem_t : t ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩
      have hsplit_L : (∏ k : Fin wires,
          pauli (labels k) (Function.update row t (row t + row c) k)
            (Function.update col t (col t + col c) k)) =
          (pauli (labels c) (row c) (col c) *
            pauli (labels t) (row t + row c) (col t + col c)) *
          ∏ k ∈ (Finset.univ.erase c).erase t, pauli (labels k) (row k) (col k) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
            ← Finset.mul_prod_erase _ _ hmem_t, ← mul_assoc]
        congr 1
        · simp [Function.update_of_ne hne]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
          simp [Function.update_of_ne hkt]
      rw [hsplit_L, cnot_twoFactor_identity]
      simp only [conjGate, Bool.false_xor]
      rcases hcn : conj2Q_CNOT (labels c) (labels t) with ⟨neg, pc', pt'⟩
      let outLabels := Function.update (Function.update labels c pc') t pt'
      have hsplit_R : (∏ k : Fin wires, pauli (outLabels k) (row k) (col k)) =
          (pauli pc' (row c) (col c) * pauli pt' (row t) (col t)) *
          ∏ k ∈ (Finset.univ.erase c).erase t, pauli (labels k) (row k) (col k) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
            ← Finset.mul_prod_erase _ _ hmem_t, ← mul_assoc]
        congr 1
        · simp [outLabels, Function.update_of_ne hne]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
          have hkc : k ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          simp [outLabels, Function.update_of_ne hkt, Function.update_of_ne hkc]
      cases neg
      · change (1 : ℂ) * (pauli pc' (row c) (col c) * pauli pt' (row t) (col t)) *
            (∏ k ∈ (Finset.univ.erase c).erase t, pauli (labels k) (row k) (col k)) =
            (∏ k : Fin wires, pauli (outLabels k) (row k) (col k))
        rw [hsplit_R, one_mul]
      · change (-1 : ℂ) * (pauli pc' (row c) (col c) * pauli pt' (row t) (col t)) *
            (∏ k ∈ (Finset.univ.erase c).erase t, pauli (labels k) (row k) (col k)) =
            -(∏ k : Fin wires, pauli (outLabels k) (row k) (col k))
        rw [hsplit_R]; ring

lemma gateMatrix_conj_signedPauli {wires : ℕ} (g : ElemClifford wires)
    (sp : Bool × (Fin wires → Pauli)) :
    gateMatrix g * signedPauli sp * (gateMatrix g)ᴴ = signedPauli (conjGate g sp) := by
  rcases sp with ⟨b, labels⟩
  cases b
  · simpa [signedPauli] using gateMatrix_conj_pauliString g labels
  · have h := gateMatrix_conj_pauliString g labels
    have hneg : gateMatrix g * (-pauliString labels) * (gateMatrix g)ᴴ =
        -(gateMatrix g * pauliString labels * (gateMatrix g)ᴴ) := by noncomm_ring
    simp only [signedPauli, ↓reduceIte]
    rw [hneg, h, signedPauli_neg]
    cases g <;> simp [conjGate, signedPauli]

lemma isClifford_gateMatrix {wires : ℕ} (g : ElemClifford wires) :
    IsClifford (gateMatrix g) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gateMatrix_conjTranspose]
    have hinv : g.inv.inv = g := by cases g <;> rfl
    simpa [hinv] using gateMatrix_mul_inv g.inv
  · rw [gateMatrix_conjTranspose]
    exact gateMatrix_mul_inv g
  · intro labels
    have h := gateMatrix_conj_pauliString g labels
    rcases hr : conjGate g (false, labels) with ⟨b, out⟩
    rw [hr] at h
    refine ⟨out, ?_⟩
    cases b
    · exact Or.inl (by simpa [signedPauli] using h)
    · exact Or.inr (by simpa [signedPauli] using h)

noncomputable def circuitMatrix {wires : ℕ} (L : List (ElemClifford wires)) :
    RegisterMatrix wires :=
  L.foldl (fun U g => gateMatrix g * U) 1

lemma isClifford_circuitMatrix {wires : ℕ} (L : List (ElemClifford wires)) :
    IsClifford (circuitMatrix L) := by
  unfold circuitMatrix
  suffices ∀ (U : RegisterMatrix wires), IsClifford U →
      IsClifford (L.foldl (fun V g => gateMatrix g * V) U) by
    exact this 1 (isClifford_one wires)
  induction L with
  | nil => intro U hU; exact hU
  | cons g rest ih =>
      intro U hU
      exact ih (gateMatrix g * U) (isClifford_mul (isClifford_gateMatrix g) hU)

/-- Symbolic forward conjugation `U * signedPauli sp * Uᴴ` for `U = circuitMatrix L`. -/
def conjCircuit {wires : ℕ} (L : List (ElemClifford wires))
    (sp : Bool × (Fin wires → Pauli)) : Bool × (Fin wires → Pauli) :=
  L.foldl (fun acc g => conjGate g acc) sp

lemma conjCircuit_spec {wires : ℕ} (L : List (ElemClifford wires))
    (sp : Bool × (Fin wires → Pauli)) :
    (circuitMatrix L) * signedPauli sp * (circuitMatrix L)ᴴ =
      signedPauli (conjCircuit L sp) := by
  unfold circuitMatrix conjCircuit
  suffices ∀ (U : RegisterMatrix wires) (acc : Bool × (Fin wires → Pauli)),
      U * signedPauli sp * Uᴴ = signedPauli acc →
      (L.foldl (fun V g => gateMatrix g * V) U) * signedPauli sp *
        (L.foldl (fun V g => gateMatrix g * V) U)ᴴ =
      signedPauli (L.foldl (fun a g => conjGate g a) acc) by
    exact this 1 sp (by simp)
  induction L with
  | nil => intro U acc hU; exact hU
  | cons g rest ih =>
      intro U acc hU
      simp only [List.foldl_cons]
      apply ih (gateMatrix g * U) (conjGate g acc)
      calc (gateMatrix g * U) * signedPauli sp * (gateMatrix g * U)ᴴ
          = gateMatrix g * (U * signedPauli sp * Uᴴ) * (gateMatrix g)ᴴ := by
              rw [Matrix.conjTranspose_mul]; noncomm_ring
        _ = gateMatrix g * signedPauli acc * (gateMatrix g)ᴴ := by rw [hU]
        _ = signedPauli (conjGate g acc) := gateMatrix_conj_signedPauli g acc

/-- Symbolic backward conjugation `Uᴴ * signedPauli sp * U` for `U = circuitMatrix L`. -/
def conjCircuitInv {wires : ℕ} (L : List (ElemClifford wires))
    (sp : Bool × (Fin wires → Pauli)) : Bool × (Fin wires → Pauli) :=
  L.foldr (fun g acc => conjGate g.inv acc) sp

lemma conjCircuitInv_spec {wires : ℕ} (L : List (ElemClifford wires))
    (sp : Bool × (Fin wires → Pauli)) :
    (circuitMatrix L)ᴴ * signedPauli sp * (circuitMatrix L) =
      signedPauli (conjCircuitInv L sp) := by
  unfold circuitMatrix conjCircuitInv
  suffices ∀ (U : RegisterMatrix wires) (sp0 : Bool × (Fin wires → Pauli)),
      (L.foldl (fun V g => gateMatrix g * V) U)ᴴ * signedPauli sp0 *
        (L.foldl (fun V g => gateMatrix g * V) U) =
      Uᴴ * signedPauli (L.foldr (fun g acc => conjGate g.inv acc) sp0) * U by
    simpa using this 1 sp
  induction L with
  | nil => intro U sp0; simp
  | cons g rest ih =>
      intro U sp0
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (gateMatrix g * U) sp0]
      set sp1 := rest.foldr (fun g acc => conjGate g.inv acc) sp0
      calc (gateMatrix g * U)ᴴ * signedPauli sp1 * (gateMatrix g * U)
          = Uᴴ * ((gateMatrix g)ᴴ * signedPauli sp1 * gateMatrix g) * U := by
              rw [Matrix.conjTranspose_mul]; noncomm_ring
        _ = Uᴴ * (gateMatrix g.inv * signedPauli sp1 * (gateMatrix g.inv)ᴴ) * U := by
              have hinv : g.inv.inv = g := by cases g <;> rfl
              rw [gateMatrix_conjTranspose g, gateMatrix_conjTranspose g.inv, hinv]
        _ = Uᴴ * signedPauli (conjGate g.inv sp1) * U := by
              rw [gateMatrix_conj_signedPauli]

/-! ## Section 4: Explicit Machine-Verified Clifford Decoders (`U_CT`, `U_CH`, `U_Spair`, `U_BK5`) -/

def gates_CT : List (ElemClifford 4) :=
  [ .cnot 0 1 (by decide), .cnot 1 0 (by decide), .cnot 0 1 (by decide), .cnot 2 1 (by decide),
    .pauliX 1, .cnot 0 2 (by decide), .cnot 2 0 (by decide), .cnot 0 2 (by decide),
    .cnot 3 2 (by decide), .cnot 0 3 (by decide), .cnot 3 0 (by decide), .cnot 0 3 (by decide),
    .hadamard 3, .pauliX 3, .cnot 2 0 (by decide) ]

noncomputable def U_CT : RegisterMatrix 4 := circuitMatrix gates_CT

theorem isClifford_U_CT : IsClifford U_CT := isClifford_circuitMatrix gates_CT

def gates_CH : List (ElemClifford 4) :=
  [ .cnot 0 1 (by decide), .cnot 1 0 (by decide), .cnot 0 1 (by decide), .cnot 2 1 (by decide),
    .pauliX 1, .hadamard 2, .cnot 0 2 (by decide), .cnot 3 2 (by decide), .pauliX 2,
    .phaseS 3, .hadamard 3, .phaseS 0, .hadamard 0, .cnot 0 3 (by decide), .pauliX 3,
    .phaseS 0, .hadamard 0, .cnot 1 0 (by decide), .pauliX 0, .hadamard 1,
    .cnot 0 1 (by decide), .hadamard 1 ]

noncomputable def U_CH : RegisterMatrix 4 := circuitMatrix gates_CH

theorem isClifford_U_CH : IsClifford U_CH := isClifford_circuitMatrix gates_CH

def gates_Spair : List (ElemClifford 4) :=
  [ .cnot 0 1 (by decide), .cnot 1 0 (by decide), .cnot 0 1 (by decide), .cnot 2 1 (by decide),
    .pauliX 1, .hadamard 2, .hadamard 0, .cnot 0 2 (by decide), .cnot 1 2 (by decide),
    .hadamard 3, .cnot 3 2 (by decide), .pauliX 2, .hadamard 3, .hadamard 0,
    .cnot 0 3 (by decide), .cnot 2 3 (by decide), .pauliX 3, .hadamard 0,
    .cnot 1 0 (by decide), .cnot 2 0 (by decide), .pauliX 0, .hadamard 1,
    .cnot 0 1 (by decide), .hadamard 1, .pauliZ 0 ]

noncomputable def U_Spair : RegisterMatrix 4 := circuitMatrix gates_Spair

theorem isClifford_U_Spair : IsClifford U_Spair := isClifford_circuitMatrix gates_Spair

def gates_BK5 : List (ElemClifford 5) :=
  [ .hadamard 0, .cnot 0 1 (by decide), .cnot 2 1 (by decide), .hadamard 3,
    .cnot 3 1 (by decide), .hadamard 3, .cnot 3 2 (by decide), .hadamard 4,
    .cnot 4 2 (by decide), .cnot 0 3 (by decide), .hadamard 4, .cnot 4 3 (by decide),
    .hadamard 0, .cnot 0 4 (by decide), .hadamard 0, .pauliX 0, .hadamard 1,
    .cnot 0 1 (by decide), .hadamard 1, .hadamard 3, .cnot 0 3 (by decide), .hadamard 3 ]

noncomputable def U_BK5 : RegisterMatrix 5 := circuitMatrix gates_BK5

theorem isClifford_U_BK5 : IsClifford U_BK5 := isClifford_circuitMatrix gates_BK5

private lemma check_conj4 {L : List (ElemClifford 4)} {sp out : Bool × (Fin 4 → Pauli)}
    (h1 : (conjCircuit L sp).1 = out.1)
    (h2 : ∀ k : Fin 4, (conjCircuit L sp).2 k = out.2 k) :
    circuitMatrix L * signedPauli sp * (circuitMatrix L)ᴴ = signedPauli out := by
  rw [conjCircuit_spec]
  congr 1
  exact Prod.ext h1 (funext h2)

private lemma check_conj5 {L : List (ElemClifford 5)} {sp out : Bool × (Fin 5 → Pauli)}
    (h1 : (conjCircuit L sp).1 = out.1)
    (h2 : ∀ k : Fin 5, (conjCircuit L sp).2 k = out.2 k) :
    circuitMatrix L * signedPauli sp * (circuitMatrix L)ᴴ = signedPauli out := by
  rw [conjCircuit_spec]
  congr 1
  exact Prod.ext h1 (funext h2)

/-- Full Heisenberg stabilizer and logical conjugation spec for `U_CT` (`[[4, 1, 2]]`). -/
theorem U_CT_stabilizer_and_logical_spec :
    U_CT * signedPauli (true, ![.Z, .identity, .Z, .identity]) * U_CTᴴ =
      pauliString ![.identity, .Z, .identity, .identity] ∧
    U_CT * signedPauli (false, ![.identity, .Z, .identity, .Z]) * U_CTᴴ =
      pauliString ![.identity, .identity, .Z, .identity] ∧
    U_CT * signedPauli (true, ![.X, .identity, .X, .identity]) * U_CTᴴ =
      pauliString ![.identity, .identity, .identity, .Z] ∧
    U_CT * signedPauli (false, ![.identity, .X, .identity, .X]) * U_CTᴴ =
      pauliString ![.X, .identity, .identity, .identity] ∧
    U_CT * signedPauli (false, ![.identity, .Z, .identity, .identity]) * U_CTᴴ =
      pauliString ![.Z, .identity, .identity, .identity] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact check_conj4 rfl (fun k => by fin_cases k <;> rfl)

/-- Full Heisenberg stabilizer and logical conjugation spec for `U_CH` (`[[4, 1, 2]]`). -/
theorem U_CH_stabilizer_and_logical_spec :
    U_CH * signedPauli (true, ![.Z, .identity, .Z, .identity]) * U_CHᴴ =
      pauliString ![.identity, .Z, .identity, .identity] ∧
    U_CH * signedPauli (true, ![.X, .Z, .X, .Z]) * U_CHᴴ =
      pauliString ![.identity, .identity, .Z, .identity] ∧
    U_CH * signedPauli (true, ![.identity, .Y, .identity, .Y]) * U_CHᴴ =
      pauliString ![.identity, .identity, .identity, .Z] ∧
    U_CH * signedPauli (false, ![.Z, .Y, .identity, .identity]) * U_CHᴴ =
      pauliString ![.X, .identity, .identity, .identity] ∧
    U_CH * signedPauli (false, ![.Z, .X, .identity, .Z]) * U_CHᴴ =
      pauliString ![.Z, .identity, .identity, .identity] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact check_conj4 rfl (fun k => by fin_cases k <;> rfl)

/-- Full Heisenberg stabilizer and logical conjugation spec for `U_Spair` (`[[4, 1, 2]]`). -/
theorem U_Spair_stabilizer_and_logical_spec :
    U_Spair * signedPauli (true, ![.Z, .identity, .Z, .identity]) * U_Spairᴴ =
      pauliString ![.identity, .Z, .identity, .identity] ∧
    U_Spair * signedPauli (true, ![.Y, .X, .Y, .X]) * U_Spairᴴ =
      pauliString ![.identity, .identity, .Z, .identity] ∧
    U_Spair * signedPauli (true, ![.Y, .Y, .Y, .Y]) * U_Spairᴴ =
      pauliString ![.identity, .identity, .identity, .Z] ∧
    U_Spair * signedPauli (false, ![.Z, .Z, .identity, .identity]) * U_Spairᴴ =
      pauliString ![.X, .identity, .identity, .identity] ∧
    U_Spair * signedPauli (false, ![.X, .identity, .X, .identity]) * U_Spairᴴ =
      pauliString ![.Z, .identity, .identity, .identity] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact check_conj4 rfl (fun k => by fin_cases k <;> rfl)

/-- Full Heisenberg stabilizer and logical conjugation spec for `U_BK5` (`[[5, 1, 3]]`). -/
theorem U_BK5_stabilizer_and_logical_spec :
    U_BK5 * signedPauli (false, ![.X, .Z, .Z, .X, .identity]) * U_BK5ᴴ =
      pauliString ![.identity, .Z, .identity, .identity, .identity] ∧
    U_BK5 * signedPauli (false, ![.identity, .X, .Z, .Z, .X]) * U_BK5ᴴ =
      pauliString ![.identity, .identity, .Z, .identity, .identity] ∧
    U_BK5 * signedPauli (false, ![.X, .identity, .X, .Z, .Z]) * U_BK5ᴴ =
      pauliString ![.identity, .identity, .identity, .Z, .identity] ∧
    U_BK5 * signedPauli (false, ![.Z, .X, .identity, .X, .Z]) * U_BK5ᴴ =
      pauliString ![.identity, .identity, .identity, .identity, .Z] ∧
    U_BK5 * signedPauli (true, ![.Z, .Z, .Z, .Z, .Z]) * U_BK5ᴴ =
      pauliString ![.X, .identity, .identity, .identity, .identity] ∧
    U_BK5 * signedPauli (true, ![.X, .X, .X, .X, .X]) * U_BK5ᴴ =
      pauliString ![.Z, .identity, .identity, .identity, .identity] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact check_conj5 rfl (fun k => by fin_cases k <;> rfl)

/-! ## Section 5: Theorem 1 & Theorem 2 Exact Operator Identities, PSD Factorizations, and Thresholds -/

def bit2 (b0 b1 : Fin 2) : BitString 2 := fun i => if i.val = 0 then b0 else b1

@[simp] lemma bit2_zero (b0 b1 : Fin 2) : bit2 b0 b1 0 = b0 := rfl
@[simp] lemma bit2_one (b0 b1 : Fin 2) : bit2 b0 b1 1 = b1 := rfl

lemma bitString2_eq_bit2 (x : BitString 2) : x = bit2 (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

@[simp] lemma bit2_eq_iff (a0 a1 b0 b1 : Fin 2) :
    bit2 a0 a1 = bit2 b0 b1 ↔ a0 = b0 ∧ a1 = b1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

def bitString2Equiv : (Fin 2 × Fin 2) ≃ BitString 2 where
  toFun p := bit2 p.1 p.2
  invFun x := (x 0, x 1)
  left_inv p := by cases p; rfl
  right_inv x := (bitString2_eq_bit2 x).symm

lemma sum_bitString2 {α : Type*} [AddCommMonoid α] (f : BitString 2 → α) :
    (∑ x : BitString 2, f x) =
      f (bit2 0 0) + f (bit2 0 1) + f (bit2 1 0) + f (bit2 1 1) := by
  rw [← Equiv.sum_comp bitString2Equiv]
  simp [bitString2Equiv, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

lemma reg2_ext {A B : RegisterMatrix 2}
    (h : ∀ r0 r1 c0 c1 : Fin 2, A (bit2 r0 r1) (bit2 c0 c1) = B (bit2 r0 r1) (bit2 c0 c1)) :
    A = B := by
  ext row col
  rw [bitString2_eq_bit2 row, bitString2_eq_bit2 col]
  exact h (row 0) (row 1) (col 0) (col 1)

def twoQPauli (p0 p1 : Pauli) : RegisterMatrix 2 :=
  pauliString (fun i => if i.val = 0 then p0 else p1)

@[simp] lemma twoQPauli_apply (p0 p1 : Pauli) (r0 r1 c0 c1 : Fin 2) :
    twoQPauli p0 p1 (bit2 r0 r1) (bit2 c0 c1) = pauli p0 r0 c0 * pauli p1 r1 c1 := by
  simp [twoQPauli, pauliString, Fin.prod_univ_two]

lemma twoQPauli_conjTranspose (p0 p1 : Pauli) :
    (twoQPauli p0 p1)ᴴ = twoQPauli p0 p1 := by
  simp only [twoQPauli, pauliString_eq_wireFamilyOp, wireFamilyOp_conjTranspose]
  congr 1; funext k; split_ifs <;> simp [pauli_conjTranspose]

noncomputable def deltaA : RegisterMatrix 2 :=
  (1 / 2 : ℂ) • twoQPauli .Z .Y +
  (1 / 4 : ℂ) • (twoQPauli .identity .Z + twoQPauli .Z .Z + twoQPauli .X .identity -
    twoQPauli .Y .identity - twoQPauli .identity .X + twoQPauli .Z .X -
    twoQPauli .X .Y - twoQPauli .Y .Y)

noncomputable def rhoA (s : ℝ) : RegisterMatrix 2 :=
  (1 / 4 : ℂ) • (1 + (s : ℂ) • deltaA)

theorem deltaA_conjTranspose : deltaAᴴ = deltaA := by
  simp [deltaA, twoQPauli_conjTranspose]

/-- Theorem 1(a): Exact 4x4 operator identity `Δ_A² = (3 / 4) I_4`. -/
theorem deltaA_sq : deltaA * deltaA = (3 / 4 : ℂ) • (1 : RegisterMatrix 2) := by
  apply reg2_ext
  intro r0 r1 c0 c1
  fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;>
    (simp [Matrix.mul_apply, sum_bitString2, deltaA, pauli]
     try ring_nf
     try simp [Complex.I_sq]
     try ring)

def IsFactorizedPSD {wires : ℕ} (M : RegisterMatrix wires) : Prop :=
  ∃ B : RegisterMatrix wires, M = Bᴴ * B

def IsFactorizedPSD1Q (ρ : QubitMatrix) : Prop :=
  ∃ B : QubitMatrix, ρ = Bᴴ * B

/-- Theorem 1(a): Explicit Hermitian square-root factorization `ρ_A(s) = B_A(s)ᴴ * B_A(s)` on `[0, 1]`. -/
theorem isFactorizedPSD_rhoA {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsFactorizedPSD (rhoA s) := by
  have hr_le : (Real.sqrt 3 / 2) * s ≤ 1 := by
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have _hr_nonneg : 0 ≤ (Real.sqrt 3 / 2) * s := by positivity
  set r : ℝ := (Real.sqrt 3 / 2) * s
  set u : ℝ := Real.sqrt (1 + r)
  set v : ℝ := Real.sqrt (1 - r)
  have hu2 : u ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  set α : ℝ := (u + v) / 4
  set γ : ℝ := (u - v) / (2 * Real.sqrt 3)
  let B : RegisterMatrix 2 := (α : ℂ) • (1 : RegisterMatrix 2) + (γ : ℂ) • deltaA
  have hB_herm : Bᴴ = B := by
    simp [B, deltaA_conjTranspose]
  refine ⟨B, ?_⟩
  rw [hB_herm]
  have hB2 : B * B = ((α ^ 2 + (3 / 4) * γ ^ 2 : ℝ) : ℂ) • (1 : RegisterMatrix 2) +
      ((2 * α * γ : ℝ) : ℂ) • deltaA := by
    calc B * B
        = ((α : ℂ) * (α : ℂ)) • (1 : RegisterMatrix 2) +
          (((α : ℂ) * (γ : ℂ) + (γ : ℂ) * (α : ℂ)) • deltaA +
            ((γ : ℂ) * (γ : ℂ)) • (deltaA * deltaA)) := by
            simp only [B, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              one_mul, mul_one, smul_add, smul_smul, add_smul]
            abel
      _ = ((α ^ 2 + (3 / 4) * γ ^ 2 : ℝ) : ℂ) • (1 : RegisterMatrix 2) +
          ((2 * α * γ : ℝ) : ℂ) • deltaA := by
            rw [deltaA_sq, smul_smul,
              add_comm (((α : ℂ) * (γ : ℂ) + (γ : ℂ) * (α : ℂ)) • deltaA),
              ← add_assoc, ← add_smul]
            push_cast
            congr 2 <;> ring
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h_diag : α ^ 2 + (3 / 4) * γ ^ 2 = 1 / 4 := by
    dsimp [α, γ]
    field_simp [hs3_ne]
    rw [hsq3]
    nlinarith [hu2, hv2]
  have h_cross : 2 * α * γ = s / 4 := by
    have u_minus_v : (u + v) * (u - v) = 2 * r := by nlinarith [hu2, hv2]
    have hr_def : 2 * r = Real.sqrt 3 * s := by dsimp [r]; ring
    dsimp [α, γ]
    field_simp [hs3_ne]
    rw [u_minus_v, hr_def]
  rw [hB2, h_diag, h_cross]
  ext row col
  simp [rhoA]
  ring

/-- Theorem 1(d): Planar `[[4, 1, 2]]` `U_CH` threshold `|b_X| + |b_Z| > 1` for `s ∈ (2√2 - 2, 1]`. -/
theorem rhoA_CH_planar_gt_one {s : ℝ} (hs0 : 2 * Real.sqrt 2 - 2 < s) :
    1 < (4 * s + 2 * s ^ 2) / (4 + s ^ 2) := by
  have hden : 0 < 4 + s ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < s + 2 + 2 * Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hprod : (s + 2 - 2 * Real.sqrt 2) * (s + 2 + 2 * Real.sqrt 2) = s ^ 2 + 4 * s - 4 := by
    nlinarith [hsq2]
  have hgt : 0 < s ^ 2 + 4 * s - 4 := by
    rw [← hprod]; exact mul_pos (by linarith) hpos
  linarith

/-- Theorem 1(d): Single-step `U_CT` output at `s = 19/20` strictly exceeds Bravyi–Kitaev `3 / √7`. -/
theorem rhoA_CT_exceeds_BK_at_19_20 :
    3 / Real.sqrt 7 < (4 * (19 / 20 : ℝ) + 5 * (19 / 20 : ℝ) ^ 2) / (8 - (19 / 20 : ℝ) ^ 2) := by
  have hval : (4 * (19 / 20 : ℝ) + 5 * (19 / 20 : ℝ) ^ 2) / (8 - (19 / 20 : ℝ) ^ 2) =
      3325 / 2839 := by norm_num
  rw [hval, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  -- Wait: `3 / √7 < 3325 / 2839` iff `3 < (3325 / 2839) * √7`
  -- Let's prove by squaring via `lt_of_pow_lt_pow_left₀`!
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def cl5Sum : RegisterMatrix 2 :=
  twoQPauli .X .identity + twoQPauli .Y .identity +
  twoQPauli .Z .X + twoQPauli .Z .Y + twoQPauli .Z .Z

noncomputable def rhoReichardt (t : ℝ) : RegisterMatrix 2 :=
  (1 / 4 : ℂ) • (1 + ((t / 5 : ℝ) : ℂ) • cl5Sum)

/-- Theorem 2: Exact `Cl_5` sum identity `(P_1 + P_2 + P_3 + P_4 + P_5)² = 5 I_4`. -/
theorem cl5Sum_sq : cl5Sum * cl5Sum = (5 : ℂ) • (1 : RegisterMatrix 2) := by
  apply reg2_ext
  intro r0 r1 c0 c1
  fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;>
    (simp [Matrix.mul_apply, sum_bitString2, cl5Sum, pauli]
     try ring_nf
     try simp [Complex.I_sq]
     try ring)

/-- Theorem 2(a): Planar Clifford-pairing `S_pair` gap `(3u - 1)(u + 1)/(1 + u²) > 0` for `t > 5/3`. -/
theorem spair_planar_gap {t : ℝ} (ht : 5 / 3 < t) :
    let u := t / 5
    (2 * u) / (1 + u ^ 2) + (4 * u ^ 2) / (1 + u ^ 2) - 1 =
      (3 * u - 1) * (u + 1) / (1 + u ^ 2) ∧
    1 < (2 * u) / (1 + u ^ 2) + (4 * u ^ 2) / (1 + u ^ 2) := by
  intro u
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hid : (2 * u) / (1 + u ^ 2) + (4 * u ^ 2) / (1 + u ^ 2) - 1 =
      (3 * u - 1) * (u + 1) / (1 + u ^ 2) := by
    field_simp [hden.ne']
    ring
  refine ⟨hid, ?_⟩
  have hu : 1 / 3 < u := by dsimp [u]; linarith
  have hpos : 0 < (3 * u - 1) * (u + 1) / (1 + u ^ 2) :=
    div_pos (mul_pos (by linarith) (by linarith)) hden
  linarith

/-- Theorem 2(b): `[[2k, 1]]` linear-chain recurrence `z_{m+1}(u) = 2 u² + u z_m(u)` (index `m = k - 1`). -/
def linearChainZ (u : ℝ) : ℕ → ℝ
  | 0 => u
  | m + 1 => 2 * u ^ 2 + u * linearChainZ u m

theorem linearChainZ_closed_form (u : ℝ) (m : ℕ) :
    (1 - u) * linearChainZ u m = 2 * u ^ 2 * (1 - u ^ m) + (1 - u) * u ^ (m + 1) := by
  induction m with
  | zero => simp [linearChainZ]
  | succ m ih =>
      simp only [linearChainZ]
      calc (1 - u) * (2 * u ^ 2 + u * linearChainZ u m)
          = (1 - u) * (2 * u ^ 2) + u * ((1 - u) * linearChainZ u m) := by ring
        _ = (1 - u) * (2 * u ^ 2) + u * (2 * u ^ 2 * (1 - u ^ m) + (1 - u) * u ^ (m + 1)) := by
              rw [ih]
        _ = 2 * u ^ 2 * (1 - u ^ (m + 1)) + (1 - u) * u ^ (m + 2) := by ring

theorem linearChainZ_fixed_at_third (m : ℕ) :
    linearChainZ (1 / 3 : ℝ) m = 1 / 3 := by
  induction m with
  | zero => norm_num [linearChainZ]
  | succ m ih => simp only [linearChainZ, ih]; norm_num

/-! ## Section 6: Theorem 3 Factorized-PSD Trace Bounds, Derandomization, and Rational Convergence -/

lemma conj_mul_self_re_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp [Complex.mul_re]
  nlinarith

lemma tMagic_perp_idem :
    let Q : QubitMatrix := 1 - tMagic
    Qᴴ = Q ∧ Q * Q = Q := by
  intro Q
  have hs3 : ((Real.sqrt 3 : ℂ)) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, tMagic, blochDensity, pauli, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Q, tMagic, blochDensity, pauli, Matrix.mul_apply, Fin.sum_univ_two]
       field_simp [hs3]
       try ring_nf
       try simp [hsq3, Complex.I_sq]
       try ring)

lemma extractWire0_bounds_of_factorized {wires : ℕ} {M : RegisterMatrix wires}
    (hM : IsFactorizedPSD M) (U : RegisterMatrix wires) :
    let σ := extractWire0 (U * M * Uᴴ)
    0 ≤ (Matrix.trace σ).re ∧ (Matrix.trace (tMagic * σ)).re ≤ (Matrix.trace σ).re := by
  rcases hM with ⟨B, rfl⟩
  intro σ
  let C : RegisterMatrix wires := B * Uᴴ
  have hUMU : U * (Bᴴ * B) * Uᴴ = Cᴴ * C := by
    simp [C, Matrix.conjTranspose_mul, mul_assoc]
  let K : Matrix (BitString wires) (Fin 2) ℂ :=
    Matrix.of fun α b => C α (outputIndexGeneral b)
  have hσ : σ = Kᴴ * K := by
    dsimp only [σ]
    rw [hUMU]
    ext r c
    simp only [extractWire0, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have htr_nonneg : ∀ (S : Matrix (BitString wires) (Fin 2) ℂ),
      0 ≤ (Matrix.trace (Sᴴ * S)).re := by
    intro S
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.re_sum]
    exact add_nonneg
      (Finset.sum_nonneg fun α _ => conj_mul_self_re_nonneg _)
      (Finset.sum_nonneg fun α _ => conj_mul_self_re_nonneg _)
  refine ⟨by rw [hσ]; exact htr_nonneg K, ?_⟩
  obtain ⟨hQ_herm, hQ_idem⟩ := tMagic_perp_idem
  set Q : QubitMatrix := 1 - tMagic
  have hdiff : (Matrix.trace σ).re - (Matrix.trace (tMagic * σ)).re =
      (Matrix.trace ((K * Q)ᴴ * (K * Q))).re := by
    have h1 : σ - tMagic * σ = Q * σ := by simp [Q, sub_mul]
    have h2 : Matrix.trace ((K * Q)ᴴ * (K * Q)) = Matrix.trace (Q * σ) := by
      rw [Matrix.conjTranspose_mul, hQ_herm, hσ]
      calc Matrix.trace ((Q * Kᴴ) * (K * Q))
          = Matrix.trace ((K * Q) * (Q * Kᴴ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((K * Q) * Q) * Kᴴ) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((K * (Q * Q)) * Kᴴ) := by rw [Matrix.mul_assoc K Q Q]
        _ = Matrix.trace ((K * Q) * Kᴴ) := by rw [hQ_idem]
        _ = Matrix.trace (Kᴴ * (K * Q)) := Matrix.trace_mul_comm (K * Q) Kᴴ
        _ = Matrix.trace ((Kᴴ * K) * Q) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (Q * (Kᴴ * K)) := Matrix.trace_mul_comm (Kᴴ * K) Q
    rw [← Complex.sub_re, ← Matrix.trace_sub, h1, h2]
  linarith [htr_nonneg (K * Q)]

lemma isFactorizedPSD_inputState {ρ : QubitMatrix} (hρ : IsFactorizedPSD1Q ρ)
    (copies ancillas : ℕ) : IsFactorizedPSD (inputState copies ancillas ρ) := by
  rcases hρ with ⟨B, rfl⟩
  refine ⟨wireFamilyOp (Fin.addCases (fun _ : Fin copies => B) (fun _ : Fin ancillas => zeroProj)), ?_⟩
  rw [inputState_eq_wireFamilyOp, wireFamilyOp_conjTranspose, wireFamilyOp_mul]
  congr 1; funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp
  · simp [zeroProj_conjTranspose, zeroProj_mul_self]

/-- Theorem 3(a): Positivity and `|T⟩`-overlap upper bound on every deterministic `branchOutput`. -/
theorem branchOutput_trace_bounds {ρ : QubitMatrix} (hρ : IsFactorizedPSD1Q ρ)
    (extraCopies ancillas : ℕ) (U : RegisterMatrix (extraCopies + 1 + ancillas)) :
    let σ := branchOutput extraCopies ancillas ρ U
    0 ≤ (Matrix.trace σ).re ∧ (Matrix.trace (tMagic * σ)).re ≤ (Matrix.trace σ).re := by
  rw [branchOutput_eq_extractWire0]
  exact extractWire0_bounds_of_factorized (isFactorizedPSD_inputState hρ (extraCopies + 1) ancillas) U

/-- Theorem 3(a): Finite multilinear pigeonhole derandomization lemma. -/
theorem exists_deterministic_assignment_of_avg {ι : Type*} (S : Finset ι)
    (σ_fam : ι → QubitMatrix) {ε ε' : ℝ}
    (hε'0 : 0 < ε') (hε'le : ε' ≤ ε)
    (hle : ∀ g ∈ S, (Matrix.trace (tMagic * σ_fam g)).re ≤ (Matrix.trace (σ_fam g)).re)
    (havg : (1 - ε') * (∑ g ∈ S, (Matrix.trace (σ_fam g)).re) <
      ∑ g ∈ S, (Matrix.trace (tMagic * σ_fam g)).re) :
    ∃ g ∈ S, 0 < (Matrix.trace (σ_fam g)).re ∧
      (1 - ε) * (Matrix.trace (σ_fam g)).re < (Matrix.trace (tMagic * σ_fam g)).re := by
  have hsum_pos : 0 < ∑ g ∈ S,
      ((Matrix.trace (tMagic * σ_fam g)).re - (1 - ε') * (Matrix.trace (σ_fam g)).re) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  obtain ⟨g, hgS, hg_pos⟩ : ∃ g ∈ S,
      0 < (Matrix.trace (tMagic * σ_fam g)).re - (1 - ε') * (Matrix.trace (σ_fam g)).re := by
    by_contra hall
    have hnonpos : ∑ g ∈ S,
        ((Matrix.trace (tMagic * σ_fam g)).re - (1 - ε') * (Matrix.trace (σ_fam g)).re) ≤ 0 :=
      Finset.sum_nonpos fun g hg => le_of_not_gt fun hgt => hall ⟨g, hg, hgt⟩
    linarith
  have hp_pos : 0 < (Matrix.trace (σ_fam g)).re := by
    have hub := hle g hgS
    have hεp : 0 < ε' * (Matrix.trace (σ_fam g)).re := by linarith
    exact pos_of_mul_pos_right hεp hε'0.le
  refine ⟨g, hgS, hp_pos, ?_⟩
  have hmono : (1 - ε) * (Matrix.trace (σ_fam g)).re ≤
      (1 - ε') * (Matrix.trace (σ_fam g)).re := by
    nlinarith
  linarith

/-- Theorem 3(b): Four-qubit dual-parity map `g(x) = x²(3 + x²) / (1 + 2x² + 2x⁴)`. -/
noncomputable def dualParityMap (x : ℝ) : ℝ :=
  x ^ 2 * (3 + x ^ 2) / (1 + 2 * x ^ 2 + 2 * x ^ 4)

lemma dualParityMap_le_one {x : ℝ} : dualParityMap x ≤ 1 := by
  unfold dualParityMap
  have hden : 0 < 1 + 2 * x ^ 2 + 2 * x ^ 4 := by positivity
  rw [div_le_one hden]
  have hsq : 0 ≤ (1 - x ^ 2) ^ 2 := sq_nonneg _
  nlinarith

lemma dualParityMap_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    dualParityMap x ≤ dualParityMap y := by
  unfold dualParityMap
  have hdx : 0 < 1 + 2 * x ^ 2 + 2 * x ^ 4 := by positivity
  have hdy : 0 < 1 + 2 * y ^ 2 + 2 * y ^ 4 := by positivity
  rw [div_le_div_iff₀ hdx hdy]
  have hu : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hxy
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hfactor : y ^ 2 * (3 + y ^ 2) * (1 + 2 * x ^ 2 + 2 * x ^ 4) -
      x ^ 2 * (3 + x ^ 2) * (1 + 2 * y ^ 2 + 2 * y ^ 4) =
      (y ^ 2 - x ^ 2) * (1 + (1 - x ^ 2) * (1 + 2 * y ^ 2) + (1 - y ^ 2) * (1 + 2 * x ^ 2)) := by
    ring
  have hpos2 : 0 ≤ 1 + (1 - x ^ 2) * (1 + 2 * y ^ 2) + (1 - y ^ 2) * (1 + 2 * x ^ 2) := by
    have h1 : 0 ≤ (1 - x ^ 2) * (1 + 2 * y ^ 2) := mul_nonneg (by linarith [hx2]) (by positivity)
    have h2 : 0 ≤ (1 - y ^ 2) * (1 + 2 * x ^ 2) := mul_nonneg (by linarith [hy2]) (by positivity)
    linarith
  have hdiff : 0 ≤ y ^ 2 * (3 + y ^ 2) * (1 + 2 * x ^ 2 + 2 * x ^ 4) -
      x ^ 2 * (3 + x ^ 2) * (1 + 2 * y ^ 2 + 2 * y ^ 4) := by
    rw [hfactor]; exact mul_nonneg (by linarith [hu]) hpos2
  linarith

lemma dualParityMap_step_lower_bound {x₀ x : ℝ}
    (hx₀ : 1 / 2 < x₀) (hlo : x₀ ≤ x) (hhi : x ≤ 3 / 5) :
    (23 / 500 : ℝ) * (2 * x₀ - 1) ≤ dualParityMap x - x := by
  unfold dualParityMap
  have hden : 0 < 1 + 2 * x ^ 2 + 2 * x ^ 4 := by positivity
  have hden_lt2 : 1 + 2 * x ^ 2 + 2 * x ^ 4 ≤ 2 := by
    have hx2 : x ^ 2 ≤ (3 / 5) ^ 2 := sq_le_sq' (by linarith) hhi
    nlinarith
  have hid : x ^ 2 * (3 + x ^ 2) / (1 + 2 * x ^ 2 + 2 * x ^ 4) - x =
      (x * (2 * x - 1) * (1 - x - x ^ 3)) / (1 + 2 * x ^ 2 + 2 * x ^ 4) := by
    field_simp [hden.ne']; ring
  rw [hid, le_div_iff₀ hden]
  have hcubic : 23 / 125 ≤ 1 - x - x ^ 3 := by
    have hx_nonneg : 0 ≤ x := by linarith
    have hdiff_c : (1 - x - x ^ 3) - 23 / 125 =
        (3 / 5 - x) * (1 + (3 / 5) ^ 2 + (3 / 5) * x + x ^ 2) := by ring
    have hq_pos : 0 ≤ 1 + (3 / 5) ^ 2 + (3 / 5) * x + x ^ 2 := by
      have : 0 ≤ (3 / 5) * x := mul_nonneg (by norm_num) hx_nonneg
      positivity
    nlinarith
  have hnum_lb : (1 / 2 : ℝ) * (2 * x₀ - 1) * (23 / 125) ≤
      x * (2 * x - 1) * (1 - x - x ^ 3) := by
    have h1 : (1 / 2 : ℝ) * (2 * x₀ - 1) ≤ x * (2 * x - 1) := by nlinarith
    exact mul_le_mul h1 hcubic (by norm_num) (by nlinarith)
  nlinarith

/-- Theorem 3(b): Iterating `dualParityMap` from any `x₀ ∈ (1/2, 1]` crosses `3/5` (so `2 x_r > 3/√7`). -/
theorem dualParityMap_crosses_three_fifths {x₀ : ℝ} (hx₀ : 1 / 2 < x₀) (hx₁ : x₀ ≤ 1) :
    ∃ r : ℕ, 3 / 5 < (dualParityMap^[r]) x₀ ∧
      (dualParityMap^[r]) x₀ ≤ 1 ∧
      3 / Real.sqrt 7 < 2 * (dualParityMap^[r]) x₀ := by
  have hle1 : ∀ r : ℕ, (dualParityMap^[r]) x₀ ≤ 1 := by
    intro r
    induction r with
    | zero => simpa using hx₁
    | succ r _ =>
        rw [Function.iterate_succ_apply']
        exact dualParityMap_le_one
  have hbk_of_gt : ∀ y : ℝ, 3 / 5 < y → 3 / Real.sqrt 7 < 2 * y := by
    intro y hy
    have h65 : 3 / Real.sqrt 7 < 6 / 5 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  by_contra hnone
  have hall_le : ∀ r : ℕ, (dualParityMap^[r]) x₀ ≤ 3 / 5 := by
    intro r
    by_contra hgt
    have hr_gt : 3 / 5 < (dualParityMap^[r]) x₀ := lt_of_not_ge hgt
    exact hnone ⟨r, hr_gt, hle1 r, hbk_of_gt _ hr_gt⟩
  set δ : ℝ := (23 / 500 : ℝ) * (2 * x₀ - 1)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlin : ∀ r : ℕ, x₀ + (r : ℝ) * δ ≤ (dualParityMap^[r]) x₀ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        have hlo_r : x₀ ≤ (dualParityMap^[r]) x₀ := by
          have hrδ : 0 ≤ (r : ℝ) * δ := by positivity
          linarith
        have hstep : δ ≤ dualParityMap ((dualParityMap^[r]) x₀) - (dualParityMap^[r]) x₀ :=
          dualParityMap_step_lower_bound hx₀ hlo_r (hall_le r)
        have hcast : ((r + 1 : ℕ) : ℝ) * δ = (r : ℝ) * δ + δ := by push_cast; ring
        rw [hcast]
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 5 - x₀) / δ)
  have hgtN : 3 / 5 < x₀ + (N : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  linarith [hlin N, hall_le N]

/-- Theorem 3(b): Five-qubit Bravyi–Kitaev map `f_BK(μ) = (10 μ³ - 6 μ⁵) / (1 + 15 μ⁴)`. -/
noncomputable def bk5Map (μ : ℝ) : ℝ :=
  (10 * μ ^ 3 - 6 * μ ^ 5) / (1 + 15 * μ ^ 4)

theorem bk5Map_factorizations (μ : ℝ) :
    bk5Map μ - μ = μ * (7 * μ ^ 2 - 1) * (1 - 3 * μ ^ 2) / (1 + 15 * μ ^ 4) ∧
    1 / Real.sqrt 3 - bk5Map μ =
      (1 - Real.sqrt 3 * μ) ^ 2 *
        (3 + 6 * Real.sqrt 3 * μ + 27 * μ ^ 2 + 6 * Real.sqrt 3 * μ ^ 3) /
        (3 * Real.sqrt 3 * (1 + 15 * μ ^ 4)) := by
  have hden : 1 + 15 * μ ^ 4 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold bk5Map; field_simp [hden]; ring
  · unfold bk5Map
    field_simp [hden, hs3]
    have hpow3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      calc (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq3]
    ring_nf
    rw [hsq3, hpow3]
    ring

/-- Theorem 3(b): Monotone convergence `(bk5Map^[r]) μ₀ → 1 / √3` for all `μ₀ ∈ (1/√7, 1/√3]`. -/
theorem bk5Map_tendsto_inv_sqrt3 {μ₀ : ℝ}
    (hlo : 1 / Real.sqrt 7 < μ₀) (hhi : μ₀ ≤ 1 / Real.sqrt 3) :
    Filter.Tendsto (fun r : ℕ => (bk5Map^[r]) μ₀) Filter.atTop (nhds (1 / Real.sqrt 3)) := by
  have h7_pos : (0 : ℝ) < 1 / Real.sqrt 7 := by positivity
  have hμ₀_pos : 0 < μ₀ := lt_trans h7_pos hlo
  have h7_μ₀ : 1 < 7 * μ₀ ^ 2 := by
    have h1 : (1 / Real.sqrt 7) ^ 2 < μ₀ ^ 2 := sq_lt_sq' (by linarith [h7_pos]) hlo
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hinv_bounds : ∀ r : ℕ, μ₀ ≤ (bk5Map^[r]) μ₀ ∧ (bk5Map^[r]) μ₀ ≤ 1 / Real.sqrt 3 ∧
      (bk5Map^[r]) μ₀ ≤ (bk5Map^[r + 1]) μ₀ := by
    intro r
    induction r with
    | zero =>
        refine ⟨le_rfl, hhi, ?_⟩
        rw [Function.iterate_zero_apply, Function.iterate_one]
        obtain ⟨hf1, _⟩ := bk5Map_factorizations μ₀
        have h3_le : 3 * μ₀ ^ 2 ≤ 1 := by
          have h1 : μ₀ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hhi
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
          linarith
        have hdiff_nonneg : 0 ≤ bk5Map μ₀ - μ₀ := by
          rw [hf1]
          exact div_nonneg (mul_nonneg (mul_nonneg hμ₀_pos.le (by linarith)) (by linarith))
            (by positivity)
        linarith
    | succ r ih =>
        rcases ih with ⟨hr_lo, _, hr_step⟩
        have hr1_lo : μ₀ ≤ (bk5Map^[r + 1]) μ₀ := le_trans hr_lo hr_step
        have hr1_pos : 0 < (bk5Map^[r + 1]) μ₀ := lt_of_lt_of_le hμ₀_pos hr1_lo
        have hr1_hi : (bk5Map^[r + 1]) μ₀ ≤ 1 / Real.sqrt 3 := by
          rw [Function.iterate_succ_apply']
          obtain ⟨_, hf2⟩ := bk5Map_factorizations ((bk5Map^[r]) μ₀)
          have hr_pos : 0 < (bk5Map^[r]) μ₀ := lt_of_lt_of_le hμ₀_pos hr_lo
          have hpoly_pos : 0 ≤ 3 + 6 * Real.sqrt 3 * (bk5Map^[r]) μ₀ +
              27 * ((bk5Map^[r]) μ₀) ^ 2 + 6 * Real.sqrt 3 * ((bk5Map^[r]) μ₀) ^ 3 := by
            have := hr_pos.le
            positivity
          have hdiff2 : 0 ≤ 1 / Real.sqrt 3 - bk5Map ((bk5Map^[r]) μ₀) := by
            rw [hf2]
            exact div_nonneg (mul_nonneg (sq_nonneg _) hpoly_pos) (by positivity)
          linarith
        refine ⟨hr1_lo, hr1_hi, ?_⟩
        rw [Function.iterate_succ_apply' bk5Map (r + 1)]
        obtain ⟨hf1, _⟩ := bk5Map_factorizations ((bk5Map^[r + 1]) μ₀)
        have h7_r1 : 1 < 7 * ((bk5Map^[r + 1]) μ₀) ^ 2 := by
          have : μ₀ ^ 2 ≤ ((bk5Map^[r + 1]) μ₀) ^ 2 := sq_le_sq' (by linarith) hr1_lo
          nlinarith
        have h3_r1 : 3 * ((bk5Map^[r + 1]) μ₀) ^ 2 ≤ 1 := by
          have h1 : ((bk5Map^[r + 1]) μ₀) ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
            sq_le_sq' (by linarith) hr1_hi
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
          linarith
        have hdiff1 : 0 ≤ bk5Map ((bk5Map^[r + 1]) μ₀) - (bk5Map^[r + 1]) μ₀ := by
          rw [hf1]
          exact div_nonneg (mul_nonneg (mul_nonneg hr1_pos.le (by linarith)) (by linarith))
            (by positivity)
        linarith
  have hmono : Monotone (fun r : ℕ => (bk5Map^[r]) μ₀) :=
    monotone_nat_of_le_succ fun r => (hinv_bounds r).2.2
  have hbnd : BddAbove (Set.range fun r : ℕ => (bk5Map^[r]) μ₀) :=
    ⟨1 / Real.sqrt 3, by rintro _ ⟨r, rfl⟩; exact (hinv_bounds r).2.1⟩
  set L : ℝ := ⨆ r : ℕ, (bk5Map^[r]) μ₀
  have htend : Filter.Tendsto (fun r : ℕ => (bk5Map^[r]) μ₀) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hmono hbnd
  have hL_lo : μ₀ ≤ L := le_ciSup_of_le hbnd 0 le_rfl
  have hL_hi : L ≤ 1 / Real.sqrt 3 := ciSup_le fun r => (hinv_bounds r).2.1
  have hcont : ContinuousAt bk5Map L := by
    unfold bk5Map
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    positivity
  have htend_succ : Filter.Tendsto (fun r : ℕ => (bk5Map^[r + 1]) μ₀) Filter.atTop (nhds L) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_map : Filter.Tendsto (fun r : ℕ => (bk5Map^[r + 1]) μ₀) Filter.atTop
      (nhds (bk5Map L)) := by
    have heq : (fun r : ℕ => (bk5Map^[r + 1]) μ₀) = fun r : ℕ => bk5Map ((bk5Map^[r]) μ₀) := by
      funext r; exact Function.iterate_succ_apply' bk5Map r μ₀
    rw [heq]
    exact hcont.tendsto.comp htend
  have hfix : bk5Map L = L := tendsto_nhds_unique htend_map htend_succ
  obtain ⟨hf1, _⟩ := bk5Map_factorizations L
  have hzero : L * (7 * L ^ 2 - 1) * (1 - 3 * L ^ 2) / (1 + 15 * L ^ 4) = 0 := by
    linarith
  have hdenL : 1 + 15 * L ^ 4 ≠ 0 := by positivity
  have hnum0 : L * (7 * L ^ 2 - 1) * (1 - 3 * L ^ 2) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right hdenL
  have hL_pos : 0 < L := lt_of_lt_of_le hμ₀_pos hL_lo
  have h7_L : 0 < 7 * L ^ 2 - 1 := by
    have : μ₀ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hL_lo
    nlinarith
  have h13 : 1 - 3 * L ^ 2 = 0 := by
    rcases mul_eq_zero.mp hnum0 with h12 | h3
    · exfalso
      rcases mul_eq_zero.mp h12 with hL0 | h70
      · linarith
      · linarith
    · exact h3
  have hL_eq : L = 1 / Real.sqrt 3 := by
    have hsq : L ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have habs := sq_eq_sq₀ hL_pos.le (by positivity) |>.mp hsq
    exact habs
  rwa [← hL_eq]

end PC000872

import Mathlib
import PEqualNP.Defs

/-!
# pc_parallelCopies - proof of the `parallelCopies` leaf of upstream
`R_meta_5891_672` (general n/m form; the shell instantiates n := 17, m := 25).
Author: huv0310-arch duty blade, 2026-12-01.
-/

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev pcStep (w : List Bool) (h : Gate) : List Bool :=
  w ++ [h.op.eval (h.inputs.map fun i => w.getD i false)]

abbrev pcRelab (phi : ℕ → ℕ) (h : Gate) : Gate :=
  ⟨h.op, h.inputs.map phi⟩

/-- Reads strictly below the appended part are untouched. -/
lemma pcGetD_app {l s : List Bool} {p : ℕ} (hp : p < l.length) :
    (l ++ s).getD p false = l.getD p false := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    cases p with
    | zero => rfl
    | succ p' => exact ih (by simpa using hp)

lemma pcGetD_eq_default {l : List Bool} {p : ℕ} (hp : p ≥ l.length) :
    l.getD p false = false := by
  induction l generalizing p with
  | nil => rfl
  | cons a t ih =>
    cases p with
    | zero => exact absurd hp (by rw [List.length_cons]; omega)
    | succ p' => exact ih (by simpa using hp)

lemma pcGetD_self (l : List Bool) (v : Bool) :
    (l ++ [v]).getD l.length false = v := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (t ++ [v]).getD t.length false = v
    exact ih

lemma pcTail2 (l : List Bool) (v w : Bool) :
    ((l ++ [v]) ++ [w]).getD l.length false = v := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; simp)]
  exact pcGetD_self l v

lemma pcTail3 (l : List Bool) (v w : Bool) :
    ((l ++ [v]) ++ [w]).getD (l.length + 1) false = w := by
  have hl : (l ++ [v]).length = l.length + 1 := by
    rw [List.length_append]; simp
  rw [← hl, pcGetD_self]

lemma pcOfFn_getD {k : ℕ} (h : Fin k → Bool) {i : ℕ} (hi : i < k) :
    (List.ofFn h).getD i false = h ⟨i, hi⟩ := by
  have hlen : i < (List.ofFn h).length := by rw [List.length_ofFn]; exact hi
  have e1 : (List.ofFn h).getD i false = (List.ofFn h).get ⟨i, hlen⟩ :=
    List.getD_eq_getElem _ _ hlen
  have e2 : (List.ofFn h).get ⟨i, hlen⟩ =
      h (Fin.cast (by rw [List.length_ofFn]) ⟨i, hlen⟩) := List.get_ofFn _ _
  have e3 : h (Fin.cast (by rw [List.length_ofFn]) ⟨i, hlen⟩) = h ⟨i, hi⟩ :=
    congrArg h (Fin.ext rfl)
  rw [e1, e2, e3]

/-- **Environment transport.** If `phi` maps original wire indices of `xs`
    into `base` value-wise (`h0`) and stays length-compatible at every prefix
    (`h1`), then running the `phi`-relabeled gates on `base` tracks the
    original gates on `xs`. -/
lemma pcFoldRelab {phi : ℕ → ℕ} :
    ∀ (Gs : List Gate) (xs base : List Bool),
      (∀ w, base.getD (phi w) false = xs.getD w false) ->
      (∀ w k, w < xs.length + k ↔ phi w < base.length + k) ->
      ∀ w, ((Gs.map (pcRelab phi)).foldl pcStep base).getD (phi w) false =
        (Gs.foldl pcStep xs).getD w false := by
  intro Gs
  induction Gs with
  | nil =>
    intro xs base h0 h1 w
    exact h0 w
  | cons g Gs ih =>
    intro xs base h0 h1 w
    have hfun : (fun idx => base.getD idx false) ∘ phi = (fun x => xs.getD x false) :=
      funext h0
    have hstep : pcStep base (pcRelab phi g) =
        base ++ [g.op.eval (g.inputs.map fun x => xs.getD x false)] := by
      show base ++ [g.op.eval ((g.inputs.map phi).map fun idx => base.getD idx false)] = _
      exact congrArg (fun x => base ++ [x]) (congrArg (GateOp.eval g.op)
        (by rw [List.map_map, hfun]))
    have hstepX : pcStep xs g =
        xs ++ [g.op.eval (g.inputs.map fun x => xs.getD x false)] := by rfl
    have hlen1 : (pcStep xs g).length = xs.length + 1 := by
      show (xs ++ [_]).length = _
      rw [List.length_append]; simp
    have hlen2 : (pcStep base (pcRelab phi g)).length = base.length + 1 := by
      show (base ++ [_]).length = _
      rw [List.length_append]; simp
    have h0' : ∀ w, (pcStep base (pcRelab phi g)).getD (phi w) false =
        (pcStep xs g).getD w false := by
      intro w
      rw [hstep, hstepX]
      rcases Nat.lt_trichotomy (phi w) base.length with hlt | heq | hgt
      · rw [pcGetD_app hlt, pcGetD_app ((h1 w 0).mpr hlt)]
        exact h0 w
      · have h10 := h1 w 0
        have h11 := h1 w 1
        have wq : w = xs.length := by omega
        rw [heq, wq, pcGetD_self, pcGetD_self]
      · have h11 := h1 w 1
        rw [pcGetD_eq_default (by
          rw [List.length_append, List.length_cons, List.length_nil]; omega :
          phi w ≥ (base ++ [_]).length)]
        rw [pcGetD_eq_default (by
          rw [List.length_append, List.length_cons, List.length_nil]; omega :
          w ≥ (xs ++ [_]).length)]
    have h1' : ∀ w k, w < (pcStep xs g).length + k ↔
        phi w < (pcStep base (pcRelab phi g)).length + k := by
      intro w k
      rw [hlen1, hlen2]
      have h := h1 w (k + 1)
      constructor <;> intro hh <;> omega
    specialize ih (pcStep xs g) (pcStep base (pcRelab phi g)) h0' h1'
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact ih w

abbrev pcMuF (n m : ℕ) (f : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (f ⟨w, h⟩).val else m + (w - n)

abbrev pcMuG (n m k : ℕ) (g : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (g ⟨w, h⟩).val else m + k + (w - n)

/-- **parallelCopies** (leaf of `R_meta_5891_672`). -/
theorem pc_parallelCopies {n m : ℕ} (C : Circuit) (q : ℕ)
    (mono : Monotone2 C)
    (ho : C.output < n + C.size) (hq : q < n + C.size)
    (f g : Fin n → Fin m) :
    ∃ (B : Circuit) (r : ℕ), Monotone2 B ∧ B.size ≤ 2 * C.size + 2
      ∧ B.output < m + B.size ∧ r < m + B.size
      ∧ ∀ (x : Fin m → Bool),
        let a := List.ofFn (fun i => x (f i))
        let b := List.ofFn (fun i => x (g i))
        B.eval (List.ofFn x) = (C.eval a || C.eval b) ∧
        (B.wires (List.ofFn x)).getD r false =
          ((C.wires a).getD q false || (C.wires b).getD q false) := by
  classical
  set muF := pcMuF n m f with hmuF
  set muG := pcMuG n m C.size g with hmuG
  set gA : Gate := { op := GateOp.or, inputs := [muF C.output, muG C.output] } with hgA
  set gB : Gate := { op := GateOp.or, inputs := [muF q, muG q] } with hgB
  refine ⟨⟨C.gates.map (pcRelab muF) ++ C.gates.map (pcRelab muG) ++ [gA, gB],
    m + 2 * C.size⟩, m + 2 * C.size + 1, ?_, ?_, ?_, ?_, ?_⟩
  · -- Monotone2
    intro hh hg
    rcases List.mem_append.mp hg with hleft | hright
    · rcases List.mem_append.mp hleft with h1 | h2
      · obtain ⟨gg, hgg, rfl⟩ := List.mem_map.mp h1
        have := mono gg hgg
        exact ⟨this.1, by rw [List.length_map]; exact this.2⟩
      · obtain ⟨gg, hgg, rfl⟩ := List.mem_map.mp h2
        have := mono gg hgg
        exact ⟨this.1, by rw [List.length_map]; exact this.2⟩
    · rw [List.mem_cons, List.mem_cons, List.mem_nil_iff, or_false] at hright
      rcases hright with he | he
      · rw [hgA] at he; subst he; exact ⟨by simp, by simp⟩
      · rw [hgB] at he; subst he; exact ⟨by simp, by simp⟩
  · -- size bound
    show (C.gates.map (pcRelab muF) ++ C.gates.map (pcRelab muG) ++ [gA, gB]).length ≤
        2 * C.size + 2
      <;> unfold Circuit.size <;>
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons,
        List.length_nil, List.length_map, List.length_map] <;> omega
  · -- output bound
    show m + 2 * C.size < m + (C.gates.map (pcRelab muF) ++ C.gates.map (pcRelab muG) ++
        [gA, gB]).length
      <;> unfold Circuit.size <;>
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons,
        List.length_nil, List.length_map, List.length_map] <;> omega
  · -- r bound
    show m + 2 * C.size + 1 < m + (C.gates.map (pcRelab muF) ++ C.gates.map (pcRelab muG) ++
        [gA, gB]).length
      <;> unfold Circuit.size <;>
      rw [List.length_append, List.length_append, List.length_cons, List.length_cons,
        List.length_nil, List.length_map, List.length_map] <;> omega
  · -- functional content
    intro x
    dsimp only
    set a := List.ofFn (fun i : Fin n => x (f i)) with ha_def
    set b := List.ofFn (fun i : Fin n => x (g i)) with hb_def
    unfold Circuit.eval Circuit.wires
    set X := List.ofFn x with hXs
    have hX : X.length = m := by rw [hXs]; exact List.length_ofFn
    have ha : a.length = n := by rw [ha_def]; exact List.length_ofFn
    have hb : b.length = n := by rw [hb_def]; exact List.length_ofFn
    have hlen_fold : ∀ (Gs : List Gate) (base : List Bool),
        (Gs.foldl pcStep base).length = base.length + Gs.length := by
      intro Gs
      induction Gs with
      | nil => intro base; simp
      | cons h Gs ih =>
        intro base
        rw [List.foldl_cons, ih (pcStep base h)]
        show (base ++ [_]).length + Gs.length = base.length + (h :: Gs).length
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    have hpre : ∀ (Gs : List Gate) (base : List Bool) (p : ℕ), p < base.length →
        (Gs.foldl pcStep base).getD p false = base.getD p false := by
      intro Gs
      induction Gs with
      | nil => intro base p hp; exact rfl
      | cons h Gs ih =>
        intro base p hp
        rw [List.foldl_cons]
        have hp' : p < (pcStep base h).length := by
          show p < (base ++ [_]).length
          rw [List.length_append]; simp; omega
        specialize ih (pcStep base h) p hp'
        rw [ih]
        exact pcGetD_app hp
    -- muF / muG case facts
    have tF_lt : ∀ w (hw : w < n), muF w = (f ⟨w, hw⟩ : ℕ) := by
      intro w hw; exact dif_pos hw
    have tF_ge : ∀ w (hw : ¬ w < n), muF w = m + (w - n) := by
      intro w hw; exact dif_neg hw
    have tG_lt : ∀ w (hw : w < n), muG w = (g ⟨w, hw⟩ : ℕ) := by
      intro w hw; exact dif_pos hw
    have tG_ge : ∀ w (hw : ¬ w < n), muG w = m + C.size + (w - n) := by
      intro w hw; exact dif_neg hw
    -- block one (f-copy)
    have h0f : ∀ w, X.getD (muF w) false = a.getD w false := by
      intro w
      by_cases hw : w < n
      · rw [tF_lt w hw, hXs, pcOfFn_getD x (f ⟨w, hw⟩).isLt]
        rw [ha_def, pcOfFn_getD (fun i => x (f i)) hw]
      · rw [tF_ge w hw]
        rw [pcGetD_eq_default (by omega : m + (w - n) ≥ X.length)]
        rw [pcGetD_eq_default (by omega : w ≥ a.length)]
    have h1f : ∀ w k, w < a.length + k ↔ muF w < X.length + k := by
      intro w k
      by_cases hw : w < n
      · rw [tF_lt w hw, ha, hX]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · rw [tF_ge w hw, ha, hX]
        omega
    set env1 := (C.gates.map (pcRelab muF)).foldl pcStep X with he1s
    have hlen1 : env1.length = m + C.size := by
      rw [he1s, hlen_fold, hX, List.length_map]
      unfold Circuit.size; rfl
    have claimA : ∀ w, env1.getD (muF w) false =
        (C.gates.foldl pcStep a).getD w false :=
      pcFoldRelab C.gates a X h0f h1f
    -- block two (g-copy)
    have h0g : ∀ w, env1.getD (muG w) false = b.getD w false := by
      intro w
      by_cases hw : w < n
      · rw [tG_lt w hw]
        rw [hpre (C.gates.map (pcRelab muF)) X _ (by rw [hX]; exact (g ⟨w, hw⟩).isLt)]
        rw [hXs, pcOfFn_getD x (g ⟨w, hw⟩).isLt]
        rw [hb_def, pcOfFn_getD (fun i => x (g i)) hw]
      · rw [tG_ge w hw]
        rw [pcGetD_eq_default (by omega : m + C.size + (w - n) ≥ env1.length)]
        rw [pcGetD_eq_default (by omega : w ≥ b.length)]
    have h1g : ∀ w k, w < b.length + k ↔ muG w < env1.length + k := by
      intro w k
      by_cases hw : w < n
      · rw [tG_lt w hw, hb, hlen1]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · rw [tG_ge w hw, hb, hlen1]
        omega
    set env2 := (C.gates.map (pcRelab muG)).foldl pcStep env1 with he2s
    have hlen2 : env2.length = m + 2 * C.size := by
      rw [he2s, hlen_fold, List.length_map, hlen1]
      unfold Circuit.size
      omega
    have claimB : ∀ w, env2.getD (muG w) false =
        (C.gates.foldl pcStep b).getD w false :=
      pcFoldRelab C.gates b env1 h0g h1g
    -- output / witness reads resolved in env2
    have hlt_of : muF C.output < env1.length := by
      rw [hlen1]
      by_cases hw : C.output < n
      · rw [tF_lt C.output hw]; omega
      · rw [tF_ge C.output hw]; omega
    have hlt_q : muF q < env1.length := by
      rw [hlen1]
      by_cases hw : q < n
      · rw [tF_lt q hw]; omega
      · rw [tF_ge q hw]; omega
    have outF : env2.getD (muF C.output) false =
        (C.gates.foldl pcStep a).getD C.output false := by
      rw [hpre (C.gates.map (pcRelab muG)) env1 _ hlt_of]
      exact claimA _
    have qF : env2.getD (muF q) false = (C.gates.foldl pcStep a).getD q false := by
      rw [hpre (C.gates.map (pcRelab muG)) env1 _ hlt_q]
      exact claimA _
    -- final assembly
    rw [List.foldl_append, List.foldl_append]
    rw [← he1s, ← he2s]
    simp only [List.foldl_cons, List.foldl_nil]
    have hlt_gq : muG q < env2.length := by
      rw [hlen2]
      by_cases hw : q < n
      · rw [tG_lt q hw]; omega
      · rw [tG_ge q hw]; omega
    have hst_fq : ∀ (ss : List Bool),
        (env2 ++ ss).getD (muF q) false = env2.getD (muF q) false := by
      intro ss; exact pcGetD_app (by rw [hlen2]; omega)
    have hst_gq : ∀ (ss : List Bool),
        (env2 ++ ss).getD (muG q) false = env2.getD (muG q) false := by
      intro ss; exact pcGetD_app hlt_gq
    constructor
    · rw [← hlen2, pcTail2, hgA]
      simp only [List.map_cons, List.map_nil]
      rw [outF, claimB C.output]
      simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id]
      rfl
    · rw [← hlen2, pcTail3, hgB]
      simp only [List.map_cons, List.map_nil]
      rw [hst_fq, hst_gq, qF, claimB q]
      simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id]
      rfl

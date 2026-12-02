import ConAguaRISCV.Bridge.CheckerProgScanBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Single-Pass Fused Kernel Scan for `L.Checker.checkerProgI`

Runs the fused single-pass AST scan (`stmtScanL`) on `L.Checker.checkerProgI` using only
L-side `L.Checker.checkerProgI_wf.tree` (`ConAgua.Checker.ProgTreeI`), independent of
`CheckerProgScan` and without importing `ConAgua.Checker.ProgWf`.
-/

namespace ConAgua.RISCV.Bridge

noncomputable def fnFusedIFullOk (x : L.FnName × L.FunDecl) : Bool :=
  decide ((minRetTreeILit.find (L.nameCode x.1)).getD 1 ≤ fnMinRetL x.2) &&
  stmtArgsAndRomsOk L.Checker.checkerProgI_wf.tree minRetTreeILit allowedRomsLit.elem x.2.body &&
  fastStmt checkerLmapLit 2 12 10 L.Checker.checkerProgI_wf.tree x.2.nlocals false x.2.body

noncomputable def sliceFusedIFullGo : List (L.FnName × L.FunDecl) → Bool
  | [] => true
  | x :: rest =>
    match stmtScanL checkerLmapLit 2 12 10 L.Checker.checkerProgI_wf.tree minRetTreeILit
        (romFastOk allowedRomsWithLenLit) x.2.nlocals false 0 x.2.body with
    | .fail => false
    | .ok mf mr _ _ =>
      let minRet := if mf then 1 else if mr == 0 then 100 else mr
      if ((minRetTreeILit.find (L.nameCode x.1)).getD 1).ble minRet then
        sliceFusedIFullGo rest
      else false

noncomputable def sliceFusedIFullOk (lo k : Nat) (p : L.Prog) : Bool :=
  sliceFusedIFullGo ((p.drop lo).take k)

section ParallelScansI
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

kernel_eq_true checkerProgI_fused_part0 :
  sliceFusedIFullOk 0 512 L.Checker.checkerProgI

kernel_eq_true checkerProgI_fused_part1 :
  sliceFusedIFullOk 512 512 L.Checker.checkerProgI

kernel_eq_true checkerProgI_fused_part2 :
  sliceFusedIFullOk 1024 512 L.Checker.checkerProgI

kernel_eq_true checkerProgI_fused_part3 :
  sliceFusedIFullOk 1536 512 L.Checker.checkerProgI

kernel_eq_true checkerProgI_drop_2048_empty :
  (L.Checker.checkerProgI.drop 2048).isEmpty

end ParallelScansI

private theorem bsrcRomsOk_mono_I {r₁ r₂ : List UInt8 → Bool}
    (hr : ∀ d, r₁ d = true → r₂ d = true) :
    ∀ {b : L.BSrc}, bsrcRomsOk r₁ b = true → bsrcRomsOk r₂ b = true
  | .arr _, h => h
  | .rom d, h => hr d h

private theorem exprRomsOk_mono_I {r₁ r₂ : List UInt8 → Bool}
    (hr : ∀ d, r₁ d = true → r₂ d = true) :
    ∀ {e : L.Expr}, exprRomsOk r₁ e = true → exprRomsOk r₂ e = true
  | .const _, h | .var _, h | .len8 _, h | .len64 _, h | .glob _, h => h
  | .bin _ a b, h | .cmpw _ a b, h | .ld64t _ a b, h | .ld32t _ a b, h | .ld32h _ a b _, h => by
    simp only [exprRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprRomsOk_mono_I hr h.1, exprRomsOk_mono_I hr h.2⟩
  | .ld8 _ i, h | .ld64 _ i, h | .len64t _ i, h => exprRomsOk_mono_I hr (e := i) h
  | .ldc d i, h => by
    simp only [exprRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨hr d h.1, exprRomsOk_mono_I hr h.2⟩
  | .ld8x8 b i, h => by
    simp only [exprRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨bsrcRomsOk_mono_I hr h.1, exprRomsOk_mono_I hr h.2⟩

private theorem condRomsOk_mono_I {r₁ r₂ : List UInt8 → Bool}
    (hr : ∀ d, r₁ d = true → r₂ d = true) :
    ∀ {c : L.Cond}, condRomsOk r₁ c = true → condRomsOk r₂ c = true
  | .cmp _ a b, h => by
    simp only [condRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprRomsOk_mono_I hr h.1, exprRomsOk_mono_I hr h.2⟩
  | .and p q, h | .or p q, h => by
    simp only [condRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨condRomsOk_mono_I hr h.1, condRomsOk_mono_I hr h.2⟩
  | .not p, h => condRomsOk_mono_I hr (c := p) h

private theorem warrRomsOk_mono_I {r₁ r₂ : List UInt8 → Bool}
    (hr : ∀ d, r₁ d = true → r₂ d = true) :
    ∀ {w : L.WArr}, warrRomsOk r₁ w = true → warrRomsOk r₂ w = true
  | .plain _, h => h
  | .tier _ t, h => exprRomsOk_mono_I hr (e := t) h

private theorem stmtArgsAndRomsOk_mono_I {t rt : L.NTree} {r₁ r₂ : List UInt8 → Bool}
    (hr : ∀ d, r₁ d = true → r₂ d = true) :
    ∀ {s : L.Stmt}, stmtArgsAndRomsOk t rt r₁ s = true → stmtArgsAndRomsOk t rt r₂ s = true
  | .skip, h | .brk, h => h
  | .abort e, h | .set _ e, h | .gset _ e, h => exprRomsOk_mono_I hr (e := e) h
  | .st8 _ _ _, h | .st64 _ _ _, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨exprRomsOk_mono_I hr h.1, exprRomsOk_mono_I hr h.2⟩
  | .seq s₁ s₂, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨stmtArgsAndRomsOk_mono_I hr h.1, stmtArgsAndRomsOk_mono_I hr h.2⟩
  | .ite _ s₁ s₂, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨condRomsOk_mono_I hr h.1.1, stmtArgsAndRomsOk_mono_I hr h.1.2⟩, stmtArgsAndRomsOk_mono_I hr h.2⟩
  | .while _ s, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨condRomsOk_mono_I hr h.1, stmtArgsAndRomsOk_mono_I hr h.2⟩
  | .ret _, h => by
    simp only [stmtArgsAndRomsOk, List.all_eq_true] at h ⊢
    exact fun e he => exprRomsOk_mono_I hr (h e he)
  | .call _ _ _, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨h.1, fun e he => exprRomsOk_mono_I hr (h.2 e he)⟩
  | .st64t _ _ _ _, h | .st32t _ _ _ _, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprRomsOk_mono_I hr h.1.1, exprRomsOk_mono_I hr h.1.2⟩, exprRomsOk_mono_I hr h.2⟩
  | .copy64 _ _ _ _ _, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨warrRomsOk_mono_I hr h.1.1.1.1, exprRomsOk_mono_I hr h.1.1.1.2⟩,
      warrRomsOk_mono_I hr h.1.1.2⟩, exprRomsOk_mono_I hr h.1.2⟩, exprRomsOk_mono_I hr h.2⟩
  | .copy8w _ _ _ _ _, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨warrRomsOk_mono_I hr h.1.1.1.1, exprRomsOk_mono_I hr h.1.1.1.2⟩,
      bsrcRomsOk_mono_I hr h.1.1.2⟩, exprRomsOk_mono_I hr h.1.2⟩, exprRomsOk_mono_I hr h.2⟩
  | .scan8 _ _ _ _ c, h => by
    simp only [stmtArgsAndRomsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨bsrcRomsOk_mono_I hr h.1.1.1, exprRomsOk_mono_I hr h.1.1.2⟩,
      exprRomsOk_mono_I hr h.1.2⟩, hr c h.2⟩

private theorem list_mem_take_drop_4_I {α : Type} (xs : List α) (x : α)
    (he : (xs.drop 2048).isEmpty = true) (hx : x ∈ xs) :
    x ∈ (xs.drop 0).take 512 ∨
    x ∈ (xs.drop 512).take 512 ∨
    x ∈ (xs.drop 1024).take 512 ∨
    x ∈ (xs.drop 1536).take 512 := by
  have hd : xs.drop 2048 = [] := List.isEmpty_iff.mp he
  have h1 : xs = xs.take 512 ++ xs.drop 512 := (List.take_append_drop 512 xs).symm
  have h2 : xs.drop 512 = (xs.drop 512).take 512 ++ xs.drop 1024 := by
    have := (List.take_append_drop 512 (xs.drop 512)).symm
    simpa [List.drop_drop, Nat.reduceAdd] using this
  have h3 : xs.drop 1024 = (xs.drop 1024).take 512 ++ xs.drop 1536 := by
    have := (List.take_append_drop 512 (xs.drop 1024)).symm
    simpa [List.drop_drop, Nat.reduceAdd] using this
  have h4 : xs.drop 1536 = (xs.drop 1536).take 512 := by
    have := (List.take_append_drop 512 (xs.drop 1536)).symm
    simpa [List.drop_drop, Nat.reduceAdd, hd] using this
  rw [h1, h2, h3, h4] at hx
  simp only [List.drop_zero]
  simp only [List.mem_append] at hx
  rcases hx with hx0 | hx1 | hx2 | hx3
  · exact Or.inl hx0
  · exact Or.inr (Or.inl hx1)
  · exact Or.inr (Or.inr (Or.inl hx2))
  · exact Or.inr (Or.inr (Or.inr hx3))

private theorem sliceFusedIFullGo_sound (xs : List (L.FnName × L.FunDecl))
    (h : sliceFusedIFullGo xs = true) :
    ∀ x ∈ xs, fnFusedIFullOk x = true := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    dsimp only [sliceFusedIFullGo] at h
    cases hscan : stmtScanL checkerLmapLit 2 12 10 L.Checker.checkerProgI_wf.tree minRetTreeILit
        (romFastOk allowedRomsWithLenLit) x.2.nlocals false 0 x.2.body with
    | fail => rw [hscan] at h; cases h
    | ok mf mr mt b32 =>
      rw [hscan] at h
      dsimp only at h
      cases hmr : ((minRetTreeILit.find (L.nameCode x.1)).getD 1).ble
          (if mf then 1 else if mr == 0 then 100 else mr) with
      | false => simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h
      | true =>
        simp only [hmr, ↓reduceIte] at h
        obtain ⟨har, hfast, hmf, hmrEq, _, _⟩ := stmtScanL_sound hscan
        have hminRet : fnMinRetL x.2 = (if mf then 1 else if mr == 0 then 100 else mr) := by
          dsimp only [fnMinRetL]
          rw [← hmf, ← hmrEq]
          cases mf <;> cases mr <;> rfl
        have hmrDec : decide ((minRetTreeILit.find (L.nameCode x.1)).getD 1 ≤ fnMinRetL x.2) = true := by
          rw [hminRet]
          exact decide_eq_true (Nat.ble_eq.mp hmr)
        have harElem : stmtArgsAndRomsOk L.Checker.checkerProgI_wf.tree minRetTreeILit allowedRomsLit.elem x.2.body = true :=
          stmtArgsAndRomsOk_mono_I (fun _ => romFastOk_imp_elem) har
        have hfn : fnFusedIFullOk x = true := by
          simp only [fnFusedIFullOk, Bool.and_eq_true]
          exact ⟨⟨hmrDec, harElem⟩, hfast⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hfn
        · exact ih h y hy'

private theorem combine_progI_4 (p : L.Prog)
    (h0 : sliceFusedIFullOk 0 512 p = true)
    (h1 : sliceFusedIFullOk 512 512 p = true)
    (h2 : sliceFusedIFullOk 1024 512 p = true)
    (h3 : sliceFusedIFullOk 1536 512 p = true)
    (he : (p.drop 2048).isEmpty = true) :
    ∀ x ∈ p, fnFusedIFullOk x = true := by
  have ha0 := sliceFusedIFullGo_sound ((p.drop 0).take 512) h0
  have ha1 := sliceFusedIFullGo_sound ((p.drop 512).take 512) h1
  have ha2 := sliceFusedIFullGo_sound ((p.drop 1024).take 512) h2
  have ha3 := sliceFusedIFullGo_sound ((p.drop 1536).take 512) h3
  intro x hx
  rcases list_mem_take_drop_4_I p x he hx with m0 | m1 | m2 | m3
  · exact ha0 x m0
  · exact ha1 x m1
  · exact ha2 x m2
  · exact ha3 x m3

private theorem checkerProgI_fused_all :
    ∀ x ∈ L.Checker.checkerProgI, fnFusedIFullOk x = true :=
  combine_progI_4 L.Checker.checkerProgI
    checkerProgI_fused_part0 checkerProgI_fused_part1 checkerProgI_fused_part2 checkerProgI_fused_part3
    checkerProgI_drop_2048_empty

private theorem fnFusedIFullOk_unpack {x : L.FnName × L.FunDecl} (h : fnFusedIFullOk x = true) :
    ((minRetTreeILit.find (L.nameCode x.1)).getD 1 ≤ fnMinRetL x.2 ∧
     stmtArgsAndRomsOk L.Checker.checkerProgI_wf.tree minRetTreeILit allowedRomsLit.elem x.2.body = true) ∧
    fastStmt checkerLmapLit 2 12 10 L.Checker.checkerProgI_wf.tree x.2.nlocals false x.2.body = true := by
  simp only [fnFusedIFullOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem checkerProgI_argsAndRoms_all :
    ∀ x ∈ L.Checker.checkerProgI,
      (minRetTreeILit.find (L.nameCode x.1)).getD 1 ≤ fnMinRetL x.2 ∧
      stmtArgsAndRomsOk L.Checker.checkerProgI_wf.tree minRetTreeILit allowedRomsLit.elem x.2.body = true :=
  fun x hx => (fnFusedIFullOk_unpack (checkerProgI_fused_all x hx)).1

theorem checkerProgI_fastStmt_all :
    ∀ x ∈ L.Checker.checkerProgI,
      fastStmt checkerLmapLit 2 12 10 L.Checker.checkerProgI_wf.tree x.2.nlocals false x.2.body = true :=
  fun x hx => (fnFusedIFullOk_unpack (checkerProgI_fused_all x hx)).2

end ConAgua.RISCV.Bridge

import ConAguaRISCV.Bridge.CheckerDriverProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Unconditional Stack-Bound Elimination (`ConAgua.RISCV.Bridge.CheckerStackBound`)

Eliminates all five `runStackNeedB ≤ abiStack` preconditions (`hStack4`, `hStack5`,
`hStack6`, `hStack8`, `hStack9`) from `ConAgua.RISCV.Bridge.CheckerDriverCmp`'s
backward soundness theorems (`linkedCmpRom_accept_*` and `checkerCmpRom_accept_*`).

Proof overview:
1. Every function in `checkerProgMini` has `fnFrameBytes fd < 8000 < 2 ^ 64` (kernel-checked
   across slices of 320 functions, standard axioms only).
2. Any accepting return `RV64.run img.rom fuel initSt = .cont finalSt` with
   `finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64)` and `finalSt.getReg AbiReg.a1 = 0#64`
   never jumps to `errLabel` while `gp = L.T` and `CallWriteMask L L.stackTop` preserves
   `DrvRegsSaved regionBase initSt` (`linkedCmp_err_returns` returns `a1 = 2#64`, contradicting
   `run_ret_deterministic`).
3. Every compiled function prologue (`fnPrologueAsmR`) enforces `sp - fl.frameBytes ≥ L.stackLimit`
   at runtime via `bltu sp t2 errLabel`, including across all TCO tail calls (`framePopItems` + `j`).
   Hence `compileFns_call_sim_callee_with_noErr` proves `linkedCmpRom_accept_cmpAccSSz_and_regs_noErr`
   unconditionally without `hStack4..hStack9`.
-/

namespace ConAgua.RISCV.Bridge

open ConAgua.RISCV.RV64
open _root_.L hiding Tab NTree maxRes abiWords abiFuel romIdx Tab.dbase Tab.dlen Tab.dlen32 Tab.romBase Tab.romWords Tab.pos8 Tab.pos64 Tab.dom8 Tab.dom64 Tab.globBase Tab.globOff Tab.resBase Tab.resOff Tab.args Tab.base64 Tab.base8 Tab.len64 Tab.len8
open ConAgua.RISCV.Compiler
open ConAgua.RISCV.Linker

section FrameBound

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def fbLt (fd : _root_.L.FunDecl) : Bool :=
  (1 + numLocalsFn fd + maxTempsStmt fd.body) < 1000

private def fbSliceOk (lo k : Nat) : Bool :=
  ((checkerProgMini.drop lo).take k).all fun (_, fd) => fbLt fd

private theorem fb_c0 : fbSliceOk 0 320 = true := by decide
private theorem fb_c1 : fbSliceOk 320 320 = true := by decide
private theorem fb_c2 : fbSliceOk 640 320 = true := by decide
private theorem fb_c3 : fbSliceOk 960 320 = true := by decide
private theorem fb_c4 : fbSliceOk 1280 320 = true := by decide
private theorem fb_c5 : fbSliceOk 1600 320 = true := by decide
private theorem fb_c6 : fbSliceOk 1920 320 = true := by decide

private theorem checkerProgMini_len_le : checkerProgMini.length ≤ 2240 := by decide

end FrameBound

private theorem mem_fbSliceOk {lo k i : Nat}
    (hi : i < checkerProgMini.length) (hlo : lo ≤ i) (hlt : i < lo + k)
    (hslice : fbSliceOk lo k = true) :
    fbLt checkerProgMini[i].2 = true := by
  have hsub : i - lo < ((checkerProgMini.drop lo).take k).length := by
    rw [List.length_take, List.length_drop]; omega
  have hget : ((checkerProgMini.drop lo).take k)[i - lo] = checkerProgMini[i] := by
    rw [List.getElem_take, List.getElem_drop]
    simp [Nat.add_sub_cancel' hlo]
  have hall := List.all_eq_true.mp hslice ((checkerProgMini.drop lo).take k)[i - lo] (List.getElem_mem hsub)
  simpa [hget] using hall

private theorem mem_of_lookup_some' {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup] at h
    by_cases hka : (k == a)
    · simp only [hka, Option.some.injEq] at h
      have heq : k = a := beq_iff_eq.mp hka
      subst heq; subst h; exact List.Mem.head _
    · simp only [hka] at h
      exact List.Mem.tail _ (mem_of_lookup_some' tl h)

/-- Every function in `checkerProgMini` has `fnFrameBytes fd < 2 ^ 64`. -/
theorem checkerProgMini_frameBytes_lt64 :
    ∀ f fd, checkerProgMini.lookup f = some fd → fnFrameBytes fd < 2 ^ 64 := by
  intro f fd hfl
  have hmem := mem_of_lookup_some' checkerProgMini hfl
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hfb : fbLt checkerProgMini[i].2 = true := by
    have hlen := checkerProgMini_len_le
    by_cases h0 : i < 320
    · exact mem_fbSliceOk hi (by omega) (by omega) fb_c0
    · by_cases h1 : i < 640
      · exact mem_fbSliceOk hi (by omega) (by omega) fb_c1
      · by_cases h2 : i < 960
        · exact mem_fbSliceOk hi (by omega) (by omega) fb_c2
        · by_cases h3 : i < 1280
          · exact mem_fbSliceOk hi (by omega) (by omega) fb_c3
          · by_cases h4 : i < 1600
            · exact mem_fbSliceOk hi (by omega) (by omega) fb_c4
            · by_cases h5 : i < 1920
              · exact mem_fbSliceOk hi (by omega) (by omega) fb_c5
              · exact mem_fbSliceOk hi (by omega) (by omega) fb_c6
  have heq2 : fd = checkerProgMini[i].2 := congrArg Prod.snd heq.symm
  have hfd : fbLt fd = true := by rw [heq2]; exact hfb
  have hlt1000 : 1 + numLocalsFn fd + maxTempsStmt fd.body < 1000 := by
    simpa [fbLt] using hfd
  unfold fnFrameBytes
  omega

/-- Unconditional backward soundness + register restoration for any valid `img : LinkedCmpImage`,
    requiring zero `runStackNeedB` preconditions (`hStack4..9` eliminated via runtime `NoErrWithMask`). -/
private theorem linkedCmpRom_accept_cmpAccSSz_and_regs_uncond (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    CmpAccSSzMini (fun _ => abiWords) (abiFuel - 1) checkerProgMini chalBytes solBytes pins ∧
    RegsRestored initSt finalSt ∧ finalSt.getReg AbiReg.ra = initSt.getReg AbiReg.ra :=
  linkedCmpRom_accept_cmpAccSSz_and_regs_noErr img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7
    hchal64 hsol64 hpins64 hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol
    hDisjChalReg hDisjSolPins hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero
    checkerProgMini_frameBytes_lt64 hRetOut hrun hret ha0Out ha1Out

/-- Unconditional backward soundness to `CmpAccSSzMini` for any valid `img : LinkedCmpImage`,
    without `runStackNeedB` preconditions. -/
theorem linkedCmpRom_accept_cmpAccSSz_uncond (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    CmpAccSSzMini (fun _ => abiWords) (abiFuel - 1) checkerProgMini chalBytes solBytes pins :=
  (linkedCmpRom_accept_cmpAccSSz_and_regs_uncond img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7
    hchal64 hsol64 hpins64 hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol
    hDisjChalReg hDisjSolPins hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero
    hRetOut hrun hret ha0Out ha1Out).1

/-- Unconditional LP64 callee-saved register and `ra` restoration theorem for any `LinkedCmpImage`. -/
theorem linkedCmpRom_accept_regsRestored_uncond (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    RegsRestored initSt finalSt ∧ finalSt.getReg AbiReg.ra = initSt.getReg AbiReg.ra :=
  (linkedCmpRom_accept_cmpAccSSz_and_regs_uncond img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7
    hchal64 hsol64 hpins64 hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol
    hDisjChalReg hDisjSolPins hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero
    hRetOut hrun hret ha0Out ha1Out).2

/-- Unconditional end-to-end backward soundness: an accepting RV64 execution of any valid
    `img : LinkedCmpImage` implies `ConAgua.Final.TwinComparesAccepts chalBytes solBytes`,
    without `runStackNeedB` preconditions. -/
theorem linkedCmpRom_accept_twinComparesAccepts_uncond (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    ConAgua.Final.TwinComparesAccepts chalBytes solBytes :=
  checkerProgMini_cmpSeq_twinAccepts (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat (Nat.sub_le abiFuel 1)
    (linkedCmpRom_accept_cmpAccSSz_uncond img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- Unconditional semantic soundness (`ChallengeHasModel`) without `runStackNeedB` preconditions. -/
theorem linkedCmpRom_accept_model_uncond.{w_u} (V : Type w_u) [ConLeche.SetTheory V] (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    ∃ (rcC : ConLeche.Frontend.ParseResultD),
      ConLeche.Frontend.parseChunks [chalBytes] = .ok rcC ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rcC.decls.toList) :=
  checkerProgMini_cmpSeq_model V (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat (Nat.sub_le abiFuel 1)
    (linkedCmpRom_accept_cmpAccSSz_uncond img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- Unconditional `NoFalse` soundness without `runStackNeedB` preconditions. -/
theorem linkedCmpRom_accept_no_False_uncond.{w_u} (V : Type w_u) [ConLeche.SetTheory V] (img : LinkedCmpImage)
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = img.cmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [chalBytes])
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : img.rom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run img.rom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    False :=
  checkerProgMini_cmpSeq_no_False V (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat hfalse (Nat.sub_le abiFuel 1)
    (linkedCmpRom_accept_cmpAccSSz_uncond img hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- Unconditional backward soundness to `CmpAccSSzMini` for `checkerRom`,
    without `runStackNeedB` preconditions. -/
theorem checkerCmpRom_accept_cmpAccSSz_uncond
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = checkerCmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : checkerRom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run checkerRom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    CmpAccSSzMini (fun _ => abiWords) (abiFuel - 1) checkerProgMini chalBytes solBytes pins := by
  rw [← defaultCheckerCmpImage_cmpEntryPc] at hpc0
  rw [← defaultCheckerCmpImage_rom] at hRetOut hrun
  exact linkedCmpRom_accept_cmpAccSSz_uncond defaultCheckerCmpImage hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7
    hchal64 hsol64 hpins64 hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol
    hDisjChalReg hDisjSolPins hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero
    hRetOut hrun hret ha0Out ha1Out

/-- Unconditional LP64 callee-saved register and `ra` restoration theorem for `checkerRom`. -/
theorem checkerCmpRom_accept_regsRestored_uncond
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = checkerCmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : checkerRom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run checkerRom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    RegsRestored initSt finalSt ∧ finalSt.getReg AbiReg.ra = initSt.getReg AbiReg.ra := by
  rw [← defaultCheckerCmpImage_cmpEntryPc] at hpc0
  rw [← defaultCheckerCmpImage_rom] at hRetOut hrun
  exact linkedCmpRom_accept_regsRestored_uncond defaultCheckerCmpImage hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7
    hchal64 hsol64 hpins64 hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol
    hDisjChalReg hDisjSolPins hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero
    hRetOut hrun hret ha0Out ha1Out

/-- Unconditional end-to-end backward soundness for `checkerRom`: an accepting RV64 execution
    implies `ConAgua.Final.TwinComparesAccepts chalBytes solBytes`, without `runStackNeedB` preconditions. -/
theorem checkerCmpRom_accept_twinComparesAccepts_uncond
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = checkerCmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : checkerRom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run checkerRom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    ConAgua.Final.TwinComparesAccepts chalBytes solBytes :=
  checkerProgMini_cmpSeq_twinAccepts (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat (Nat.sub_le abiFuel 1)
    (checkerCmpRom_accept_cmpAccSSz_uncond hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- Unconditional semantic soundness (`ChallengeHasModel`) for `checkerRom`,
    without `runStackNeedB` preconditions. -/
theorem checkerCmpRom_accept_model_uncond.{w_u} (V : Type w_u) [ConLeche.SetTheory V]
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = checkerCmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : checkerRom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run checkerRom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    ∃ (rcC : ConLeche.Frontend.ParseResultD),
      ConLeche.Frontend.parseChunks [chalBytes] = .ok rcC ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf rcC.decls.toList) :=
  checkerProgMini_cmpSeq_model V (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat (Nat.sub_le abiFuel 1)
    (checkerCmpRom_accept_cmpAccSSz_uncond hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- Unconditional `NoFalse` soundness for `checkerRom` without `runStackNeedB` preconditions. -/
theorem checkerCmpRom_accept_no_False_uncond.{w_u} (V : Type w_u) [ConLeche.SetTheory V]
    (hPlat : System.Platform.numBits = 64)
    (initSt : RV64.State) (hpc0 : initSt.pc = checkerCmpEntryPc)
    {chalBase solBase pinsBase regionBase : BitVec 64}
    {chalBytes solBytes pins : ByteArray}
    (hfalse : ConLeche.jsonWithTheoremFalse [chalBytes])
    (ha0 : initSt.getReg AbiReg.a0 = chalBase)
    (ha1 : initSt.getReg AbiReg.a1 = BitVec.ofNat 64 chalBytes.size)
    (ha2 : initSt.getReg AbiReg.a2 = pinsBase)
    (ha3 : initSt.getReg AbiReg.a3 = BitVec.ofNat 64 pins.size)
    (ha4 : initSt.getReg AbiReg.a4 = regionBase)
    (ha6 : initSt.getReg AbiReg.a6 = solBase)
    (ha7 : initSt.getReg AbiReg.a7 = BitVec.ofNat 64 solBytes.size)
    (hchal64 : chalBytes.size < 2 ^ 64) (hsol64 : solBytes.size < 2 ^ 64)
    (hpins64 : pins.size < 2 ^ 64)
    (hChal64 : chalBase.toNat + chalBytes.size ≤ 2 ^ 64)
    (hSol64 : solBase.toNat + solBytes.size ≤ 2 ^ 64)
    (hPins64 : pinsBase.toNat + pins.size ≤ 2 ^ 64)
    (hRegAlign : isAligned regionBase 8 = true)
    (hReg64 : regionBase.toNat + abiNeed checkerTabMini < 2 ^ 64)
    (hDisjChalPins : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjChalSol : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨solBase, solBytes.size⟩)
    (hDisjChalReg : MemSpan.disjoint ⟨chalBase, chalBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjSolPins : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨pinsBase, pins.size⟩)
    (hDisjSolReg : MemSpan.disjoint ⟨solBase, solBytes.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hDisjPinsReg : MemSpan.disjoint ⟨pinsBase, pins.size⟩ ⟨regionBase, abiNeed checkerTabMini⟩)
    (hChalMem : ∀ i, (hi : i < chalBytes.size) → initSt.mem (chalBase + BitVec.ofNat 64 i) = chalBytes[i].toBitVec)
    (hSolMem : ∀ i, (hi : i < solBytes.size) → initSt.mem (solBase + BitVec.ofNat 64 i) = solBytes[i].toBitVec)
    (hPinsMem : ∀ i, (hi : i < pins.size) → initSt.mem (pinsBase + BitVec.ofNat 64 i) = pins[i].toBitVec)
    (hRegZero : ∀ k, k < abiNeed checkerTabMini → initSt.mem (regionBase + BitVec.ofNat 64 k) = 0#8)
    {fuel : Nat} {finalSt : RV64.State}
    (hRetOut : checkerRom ((initSt.getReg AbiReg.ra &&& ~~~1#64).toNat / 4) = none)
    (hrun : RV64.run checkerRom fuel initSt = .cont finalSt)
    (hret : finalSt.pc = (initSt.getReg AbiReg.ra &&& ~~~1#64))
    (ha0Out : finalSt.getReg AbiReg.a0 = acceptWord.toBitVec)
    (ha1Out : finalSt.getReg AbiReg.a1 = 0#64) :
    False :=
  checkerProgMini_cmpSeq_no_False V (fun _ => abiWords) (fun _ => by simp [abiWords])
    (fun _ _ => ⟨rfl, rfl⟩) chalBytes solBytes pins hPlat hfalse (Nat.sub_le abiFuel 1)
    (checkerCmpRom_accept_cmpAccSSz_uncond hPlat initSt hpc0 ha0 ha1 ha2 ha3 ha4 ha6 ha7 hchal64 hsol64 hpins64
      hChal64 hSol64 hPins64 hRegAlign hReg64 hDisjChalPins hDisjChalSol hDisjChalReg hDisjSolPins
      hDisjSolReg hDisjPinsReg hChalMem hSolMem hPinsMem hRegZero hRetOut hrun hret ha0Out ha1Out)

/-- info: 'ConAgua.RISCV.Bridge.linkedCmpRom_accept_cmpAccSSz_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms linkedCmpRom_accept_cmpAccSSz_uncond

/-- info: 'ConAgua.RISCV.Bridge.linkedCmpRom_accept_twinComparesAccepts_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms linkedCmpRom_accept_twinComparesAccepts_uncond

/-- info: 'ConAgua.RISCV.Bridge.linkedCmpRom_accept_model_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms linkedCmpRom_accept_model_uncond

/-- info: 'ConAgua.RISCV.Bridge.linkedCmpRom_accept_no_False_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms linkedCmpRom_accept_no_False_uncond

/-- info: 'ConAgua.RISCV.Bridge.linkedCmpRom_accept_regsRestored_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms linkedCmpRom_accept_regsRestored_uncond

/-- info: 'ConAgua.RISCV.Bridge.checkerCmpRom_accept_cmpAccSSz_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerCmpRom_accept_cmpAccSSz_uncond

/-- info: 'ConAgua.RISCV.Bridge.checkerCmpRom_accept_twinComparesAccepts_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms checkerCmpRom_accept_twinComparesAccepts_uncond

/-- info: 'ConAgua.RISCV.Bridge.checkerCmpRom_accept_model_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerCmpRom_accept_model_uncond

/-- info: 'ConAgua.RISCV.Bridge.checkerCmpRom_accept_no_False_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkerCmpRom_accept_no_False_uncond

/-- info: 'ConAgua.RISCV.Bridge.checkerCmpRom_accept_regsRestored_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms checkerCmpRom_accept_regsRestored_uncond

end ConAgua.RISCV.Bridge

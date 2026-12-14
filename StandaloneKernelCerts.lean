module

@[expose] public section

/-!
# Standalone Pure Lean 4 Kernel Certificates (`decide +kernel`, zero Mathlib, zero `sorry`, zero `native_decide`)
Proving seven consecutive new lower bounds for off-diagonal van der Waerden numbers `W(3, t) = w(2; 3, t)`:
- `W(3, 31) > 954` (`w(2; 3, 31) >= 955`)
- `W(3, 32) > 1014` (`w(2; 3, 32) >= 1015`)
- `W(3, 33) > 1088` (`w(2; 3, 33) >= 1089`)
- `W(3, 34) > 1150` (`w(2; 3, 34) >= 1151`)
- `W(3, 35) > 1212` (`w(2; 3, 35) >= 1213`)
- `W(3, 36) > 1267` (`w(2; 3, 36) >= 1268`)
- `W(3, 37) > 1341` (`w(2; 3, 37) >= 1342`)
-/

namespace VdWStandalone

/-- Bit `i` of `starts m d j` is 1 iff `i, i + d, ..., i + j*d` all belong to bitmask `m`. -/
def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

/-- `clear N k m` checks that bitmask `m` on `{0, ..., N-1}` contains no `k`-term arithmetic progression. -/
def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

/-- Red bitmask on `{1, ..., 954}` witnessing `W(3, 31) > 954` (+1 over Marcano Aug 2026 OEIS A171081). -/
def red_31_954 : Nat := 0x8800210004000300000080004001800242000000100400201000200028850000004000080080202140065100000002004000018000420004001600000400a00000080001000044282800002040000010010a001088081000104200000c000200000400218000200100001800000400880001000

def blue_31_954 : Nat := (2 ^ 954 - 1) ^^^ red_31_954

theorem W_3_31_gt_954_cert : clear 954 3 red_31_954 = true ∧ clear 954 31 blue_31_954 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1014}` witnessing `W(3, 32) > 1014` (+4 over TaSSAT TACAS 2024). -/
def red_32_1014 : Nat := 0x5000000082000020100000240090000000800100080400200040016140004002000000804040011000800008a200040000101000022004000018440000004000210000000b02000000100000840000800c000614004510808000288480001000002000820040400000010200120800000010000280040200100004000000

def blue_32_1014 : Nat := (2 ^ 1014 - 1) ^^^ red_32_1014

theorem W_3_32_gt_1014_cert : clear 1014 3 red_32_1014 = true ∧ clear 1014 32 blue_32_1014 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1088}` witnessing `W(3, 33) > 1088` (+5 over Palomar PALOMAR-2026-12-06-000048). -/
def red_33_1088 : Nat := 0x80000004090800000008001000420220000002100c000040006000800040000030008000008110800408080200004001200100022000020a014400004000000284000000100000800001210000010000860020080030000040000008181100000010026000020412001010000800a00010000005088000000041100040c02000001000400010

def blue_33_1088 : Nat := (2 ^ 1088 - 1) ^^^ red_33_1088

theorem W_3_33_gt_1088_cert : clear 1088 3 red_33_1088 = true ∧ clear 1088 33 blue_33_1088 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1150}` witnessing `W(3, 34) > 1150` (+6 over TaSSAT TACAS 2024). -/
def red_34_1150 : Nat := 0x6000080000800040001002400008000014000100b0000320000100190408000000206000001008000002804010010040000008a206040000002000030000040000000c280000010000021001000000084040008002000000a204100001100020002000000018000428000001600006400800003288100000044000000800020400040020000100018000010000

def blue_34_1150 : Nat := (2 ^ 1150 - 1) ^^^ red_34_1150

theorem W_3_34_gt_1150_cert : clear 1150 3 red_34_1150 = true ∧ clear 1150 34 blue_34_1150 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1212}` witnessing `W(3, 35) > 1212` (+5 over TaSSAT TACAS 2024). -/
def red_35_1212 : Nat := 0x10040a00000020000400000080200000140001000400c0000028042040100001000002418000000a04c0000200000400028020200010190000040000080000004000004021000003400000044008000000802000011000100008040880000000c0080225002000010022000001001010001a04008020002200000480100008000101004080080000240000400040020000000100000010

def blue_35_1212 : Nat := (2 ^ 1212 - 1) ^^^ red_35_1212

theorem W_3_35_gt_1212_cert : clear 1212 3 red_35_1212 = true ∧ clear 1212 35 blue_35_1212 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1267}` witnessing `W(3, 36) > 1267` (+7 over TaSSAT TACAS 2024). -/
def red_36_1267 : Nat := 0x200000003000000100800401040000004020404000100a02001008400001000002000800040000010090200320018100010400200042000140000001000002884800008040000008000010000000a020000005040018000000008020600002510202001280080000004040800020100000010000000220040500110008080000002100044001000000080000008400020000001010002000800000

def blue_36_1267 : Nat := (2 ^ 1267 - 1) ^^^ red_36_1267

theorem W_3_36_gt_1267_cert : clear 1267 3 red_36_1267 = true ∧ clear 1267 36 blue_36_1267 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Red bitmask on `{1, ..., 1341}` witnessing `W(3, 37) > 1341` (+1 over TaSSAT TACAS 2024). -/
def red_37_1341 : Nat := 0x4000048000000020010500000000080040004100040108080020080810000002028000001620000010300001080000001040000000c8000000020001020020004000010400408000000200002510800001280100000004002000082001000040000200008840400000008200000014000020008020022001000019000000004200010000400108002000001002040080800820000000180020200110000100004020000080

def blue_37_1341 : Nat := (2 ^ 1341 - 1) ^^^ red_37_1341

theorem W_3_37_gt_1341_cert : clear 1341 3 red_37_1341 = true ∧ clear 1341 37 blue_37_1341 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

end VdWStandalone

import IxVM_A.Obs.KernelRoles
import IxVM_A_Refinement.RoleVal.CommittedBase
import IxVM_A_Refinement.Roles.Tables
import IxVM_A_Refinement.Core.Seams

/-! # The committed address returned by a successful basis pin lookup -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace IxVM.Refinement.RoleVal

set_option linter.unusedSimpArgs false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Refinement.Core

private theorem addr_snoc (h : Heap F) (bs : List UInt8) (hlen : bs.length = 64) :
    BaseSeams.addr (h ++ [.tuple (bs.map fun b => .field (b.toNat : F))])
      (.ptr addrTy h.length) (mkAddr bs) := by
  let a : Address64 := ⟨bs.toArray, by simpa using hlen⟩
  refine ⟨a, ?_, ?_⟩
  · refine ⟨h.length, .tuple (bs.map fun b => .field (b.toNat : F)), rfl, ?_, ?_⟩
    · simp
    · simp [RepAddress64, a]
  · simp [ixAddr, mkAddr, a]

/-- If a role lookup returns the pinned flag, its address is the committed table's address. -/
theorem basis_pin_bound {ro : Ix.Kernel.Role} {ptr : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn Obs.W "KernelRoles::basis_pin" [.field (roleNum ro)] h
      (.tuple [.field 1, ptr]) h' calls) :
    ∃ a, committedDefaultRoleTable.addressOf? ro = some a ∧ BaseSeams.addr h' ptr a := by
  match Obs.«KernelRoles::basis_pin».obs ev with
  | .n0 (hv14 := hi) (he19 := hp) (hm35 := hm) (he262 := hh) .. =>
    have hr : ro = .nat := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [119, 238, 44, 44, 174, 173, 226, 96,
       165, 203, 232, 181, 186, 211, 209, 5,
       163, 168, 244, 99, 19, 11, 20, 137,
       212, 205, 167, 186, 85, 197, 235, 230,
       81, 85, 213, 59, 31, 28, 68, 218,
       68, 206, 188, 27, 31, 196, 57, 122,
       219, 119, 212, 47, 103, 92, 154, 175,
       25, 47, 192, 213, 165, 92, 34, 0]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n1 (hv268 := hi) (he273 := hp) (hm289 := hm) (he516 := hh) .. =>
    have hr : ro = .natZero := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [30, 154, 79, 238, 65, 6, 154, 72,
       78, 51, 98, 194, 178, 57, 69, 47,
       130, 196, 204, 193, 223, 143, 31, 39,
       207, 246, 149, 10, 37, 117, 93, 156,
       43, 137, 142, 208, 152, 235, 4, 158,
       38, 165, 5, 147, 83, 9, 172, 221,
       38, 131, 104, 201, 22, 243, 119, 117,
       160, 162, 12, 81, 149, 200, 154, 150]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n2 (hv522 := hi) (he527 := hp) (hm543 := hm) (he770 := hh) .. =>
    have hr : ro = .natSucc := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [78, 98, 176, 101, 72, 242, 159, 173,
       168, 181, 87, 201, 197, 142, 113, 45,
       89, 40, 140, 64, 11, 206, 40, 71,
       149, 101, 64, 70, 100, 30, 207, 110,
       104, 204, 204, 125, 114, 228, 93, 55,
       45, 89, 5, 135, 177, 129, 93, 210,
       11, 135, 157, 76, 91, 48, 192, 45,
       74, 60, 189, 174, 117, 148, 76, 87]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n3 (hv776 := hi) (he781 := hp) (hm797 := hm) (he1024 := hh) .. =>
    have hr : ro = .natRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [230, 24, 217, 173, 231, 33, 242, 78,
       161, 78, 23, 7, 246, 242, 21, 222,
       7, 6, 31, 218, 0, 150, 0, 160,
       79, 104, 122, 18, 118, 24, 16, 100,
       160, 105, 234, 185, 70, 14, 252, 56,
       123, 166, 104, 151, 8, 216, 179, 238,
       72, 107, 164, 121, 190, 99, 124, 227,
       138, 45, 14, 32, 229, 227, 107, 228]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n4 (hv1030 := hi) (he1035 := hp) (hm1051 := hm) (he1278 := hh) .. =>
    have hr : ro = .bool := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [108, 23, 148, 76, 150, 62, 182, 112,
       235, 98, 124, 196, 126, 114, 148, 175,
       16, 229, 41, 7, 234, 217, 58, 63,
       170, 130, 52, 181, 215, 85, 142, 88,
       209, 245, 130, 209, 30, 62, 216, 129,
       38, 215, 28, 201, 42, 17, 124, 70,
       166, 44, 238, 155, 208, 137, 254, 193,
       65, 133, 248, 103, 112, 245, 122, 116]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n5 (hv1284 := hi) (he1289 := hp) (hm1305 := hm) (he1532 := hh) .. =>
    have hr : ro = .boolFalse := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [176, 226, 112, 113, 125, 211, 78, 211,
       185, 44, 120, 87, 245, 39, 46, 70,
       132, 44, 120, 0, 148, 170, 66, 167,
       30, 76, 194, 175, 239, 136, 22, 101,
       231, 212, 146, 27, 157, 61, 234, 6,
       245, 18, 139, 135, 253, 142, 93, 157,
       150, 191, 45, 69, 219, 246, 222, 86,
       57, 212, 75, 101, 232, 79, 143, 96]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n6 (hv1538 := hi) (he1543 := hp) (hm1559 := hm) (he1786 := hh) .. =>
    have hr : ro = .boolTrue := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [102, 149, 255, 46, 220, 149, 27, 186,
       82, 161, 68, 187, 110, 75, 16, 173,
       219, 235, 129, 24, 65, 13, 121, 153,
       47, 239, 180, 190, 183, 149, 189, 199,
       112, 236, 162, 145, 187, 37, 195, 217,
       174, 172, 184, 191, 189, 121, 214, 178,
       35, 149, 220, 2, 250, 207, 80, 101,
       79, 43, 174, 123, 21, 103, 44, 254]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n7 (hv1792 := hi) (he1797 := hp) (hm1813 := hm) (he2040 := hh) .. =>
    have hr : ro = .boolRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [43, 25, 199, 217, 140, 113, 51, 104,
       235, 18, 245, 63, 212, 119, 39, 179,
       182, 8, 34, 250, 230, 197, 43, 119,
       176, 222, 129, 122, 187, 135, 158, 243,
       64, 219, 46, 214, 244, 97, 219, 234,
       62, 143, 164, 184, 211, 192, 27, 178,
       177, 7, 119, 130, 158, 83, 202, 66,
       225, 235, 55, 207, 108, 198, 138, 122]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n8 (hv2046 := hi) (he2051 := hp) (hm2067 := hm) (he2294 := hh) .. =>
    have hr : ro = .eq := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [15, 66, 39, 251, 176, 169, 120, 61,
       66, 10, 58, 190, 37, 165, 82, 158,
       75, 80, 127, 59, 126, 197, 141, 224,
       126, 153, 193, 242, 145, 253, 254, 232,
       227, 234, 139, 99, 209, 181, 63, 89,
       155, 152, 109, 211, 130, 140, 19, 136,
       93, 213, 224, 55, 185, 95, 95, 116,
       206, 140, 239, 192, 131, 91, 231, 131]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n9 (hv2300 := hi) (he2305 := hp) (hm2321 := hm) (he2548 := hh) .. =>
    have hr : ro = .eqRefl := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [126, 246, 78, 40, 75, 163, 97, 230,
       249, 40, 253, 12, 246, 69, 191, 207,
       68, 104, 10, 108, 22, 204, 142, 7,
       237, 150, 143, 57, 75, 30, 217, 114,
       145, 64, 73, 58, 123, 144, 78, 94,
       211, 0, 226, 230, 188, 170, 6, 93,
       43, 240, 157, 152, 217, 176, 121, 21,
       197, 106, 107, 51, 175, 119, 245, 207]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n10 (hv2554 := hi) (he2559 := hp) (hm2575 := hm) (he2802 := hh) .. =>
    have hr : ro = .eqRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [207, 154, 65, 122, 196, 38, 240, 236,
       206, 145, 223, 177, 67, 68, 212, 237,
       73, 233, 11, 242, 65, 104, 241, 252,
       165, 46, 204, 11, 96, 170, 166, 225,
       228, 78, 183, 108, 45, 139, 83, 191,
       178, 249, 187, 65, 104, 17, 23, 154,
       200, 29, 65, 17, 15, 128, 24, 51,
       167, 139, 246, 86, 174, 1, 48, 48]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n11 (hv2808 := hi) (he2813 := hp) (hm2829 := hm) (he3056 := hh) .. =>
    have hr : ro = .punit := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [158, 192, 91, 51, 126, 101, 67, 16,
       220, 160, 104, 38, 240, 42, 44, 89,
       51, 190, 20, 104, 66, 133, 251, 173,
       70, 245, 134, 147, 157, 59, 28, 120,
       85, 147, 14, 168, 105, 175, 204, 189,
       87, 116, 228, 226, 41, 150, 226, 95,
       40, 236, 73, 144, 157, 100, 57, 188,
       8, 90, 234, 61, 106, 66, 222, 201]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n12 (hv3062 := hi) (he3067 := hp) (hm3083 := hm) (he3310 := hh) .. =>
    have hr : ro = .punitUnit := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [100, 189, 217, 86, 169, 177, 2, 248,
       67, 76, 47, 9, 220, 53, 206, 243,
       255, 79, 63, 107, 172, 189, 228, 190,
       77, 66, 67, 179, 154, 76, 23, 21,
       28, 208, 136, 84, 201, 141, 48, 172,
       194, 108, 52, 18, 60, 212, 118, 207,
       252, 242, 185, 20, 108, 1, 189, 214,
       48, 22, 232, 192, 115, 222, 63, 53]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n13 (hv3316 := hi) (he3321 := hp) (hm3337 := hm) (he3564 := hh) .. =>
    have hr : ro = .punitRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [10, 18, 90, 140, 25, 220, 149, 16,
       38, 129, 204, 55, 124, 124, 223, 142,
       0, 77, 83, 52, 135, 162, 123, 184,
       80, 26, 176, 121, 241, 54, 52, 47,
       154, 96, 222, 123, 97, 224, 59, 191,
       249, 124, 181, 105, 213, 247, 208, 156,
       219, 20, 22, 189, 205, 87, 99, 164,
       251, 89, 9, 229, 234, 180, 8, 67]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n14 (hv3570 := hi) (he3575 := hp) (hm3591 := hm) (he3818 := hh) .. =>
    have hr : ro = .empty := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [33, 68, 118, 144, 47, 76, 41, 19,
       28, 249, 16, 227, 108, 241, 167, 82,
       203, 199, 207, 9, 61, 22, 226, 81,
       140, 255, 49, 117, 1, 32, 48, 38,
       112, 1, 107, 56, 222, 32, 226, 126,
       119, 154, 162, 41, 70, 157, 208, 139,
       210, 50, 87, 246, 254, 97, 60, 226,
       118, 224, 51, 40, 159, 244, 227, 143]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n15 (hv3824 := hi) (he3829 := hp) (hm3845 := hm) (he4072 := hh) .. =>
    have hr : ro = .emptyRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [216, 150, 166, 138, 183, 134, 134, 84,
       216, 86, 192, 247, 191, 80, 98, 11,
       25, 1, 88, 246, 194, 103, 128, 114,
       182, 191, 65, 35, 29, 39, 18, 206,
       183, 100, 230, 170, 232, 135, 15, 61,
       64, 202, 28, 83, 198, 245, 120, 183,
       72, 146, 57, 47, 154, 255, 80, 92,
       227, 205, 171, 131, 147, 47, 232, 102]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n16 (hv4078 := hi) (he4083 := hp) (hm4099 := hm) (he4326 := hh) .. =>
    have hr : ro = .false := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [93, 68, 72, 97, 47, 90, 252, 161,
       190, 58, 16, 255, 177, 216, 160, 119,
       132, 203, 189, 161, 198, 138, 199, 139,
       219, 226, 49, 108, 190, 98, 253, 93,
       50, 48, 214, 76, 48, 116, 248, 126,
       38, 102, 33, 11, 237, 166, 149, 137,
       190, 158, 18, 39, 161, 236, 67, 168,
       78, 169, 186, 201, 141, 11, 173, 234]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n17 (hv4332 := hi) (he4337 := hp) (hm4353 := hm) (he4580 := hh) .. =>
    have hr : ro = .falseRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [10, 143, 100, 173, 82, 183, 204, 74,
       27, 48, 239, 196, 214, 16, 146, 180,
       118, 125, 118, 7, 77, 88, 119, 89,
       14, 91, 58, 5, 70, 44, 132, 15,
       70, 176, 29, 204, 234, 107, 179, 240,
       26, 242, 78, 18, 3, 37, 233, 49,
       70, 55, 204, 230, 249, 6, 195, 73,
       183, 81, 159, 192, 64, 165, 145, 49]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n20 (hv4586 := hi) (he4591 := hp) (hm4607 := hm) (he4834 := hh) .. =>
    have hr : ro = .and := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [53, 107, 33, 80, 232, 203, 59, 95,
       169, 94, 99, 162, 125, 173, 17, 233,
       221, 187, 66, 127, 69, 57, 125, 59,
       26, 116, 132, 200, 67, 215, 198, 174,
       209, 247, 245, 123, 46, 152, 146, 254,
       97, 194, 223, 38, 101, 239, 180, 189,
       231, 209, 140, 171, 5, 150, 180, 233,
       167, 64, 2, 3, 37, 31, 10, 44]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n21 (hv4840 := hi) (he4845 := hp) (hm4861 := hm) (he5088 := hh) .. =>
    have hr : ro = .andIntro := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [177, 21, 75, 105, 4, 199, 159, 25,
       249, 109, 243, 142, 12, 106, 59, 249,
       134, 170, 153, 160, 74, 34, 17, 76,
       112, 89, 252, 89, 42, 161, 26, 45,
       23, 57, 189, 147, 220, 71, 33, 123,
       86, 206, 184, 3, 211, 197, 195, 100,
       133, 151, 143, 77, 94, 227, 78, 48,
       223, 105, 129, 37, 249, 244, 250, 214]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n22 (hv5094 := hi) (he5099 := hp) (hm5115 := hm) (he5342 := hh) .. =>
    have hr : ro = .andRec := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [136, 188, 27, 233, 61, 171, 237, 228,
       96, 159, 240, 109, 135, 104, 228, 136,
       75, 80, 59, 235, 244, 2, 250, 98,
       153, 75, 16, 219, 193, 88, 130, 42,
       57, 77, 140, 45, 60, 101, 117, 250,
       42, 141, 93, 38, 147, 168, 52, 194,
       48, 130, 98, 40, 33, 192, 157, 173,
       37, 229, 93, 149, 255, 116, 59, 39]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n32 (hv5348 := hi) (he5353 := hp) (hm5369 := hm) (he5596 := hh) .. =>
    have hr : ro = .quot := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [25, 64, 160, 63, 19, 135, 246, 41,
       87, 39, 169, 113, 148, 36, 105, 142,
       85, 238, 91, 48, 106, 143, 24, 119,
       223, 47, 247, 247, 187, 13, 22, 114,
       141, 5, 160, 132, 202, 100, 227, 211,
       142, 175, 198, 243, 133, 153, 68, 137,
       67, 145, 222, 235, 8, 51, 86, 206,
       106, 28, 55, 72, 37, 237, 223, 97]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n33 (hv5602 := hi) (he5607 := hp) (hm5623 := hm) (he5850 := hh) .. =>
    have hr : ro = .quotMk := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [155, 63, 119, 60, 56, 75, 90, 201,
       240, 195, 233, 194, 213, 196, 185, 90,
       57, 63, 214, 195, 37, 69, 78, 6,
       177, 86, 102, 143, 0, 236, 22, 254,
       104, 220, 221, 72, 240, 160, 58, 162,
       83, 43, 11, 86, 62, 253, 145, 100,
       206, 246, 131, 180, 5, 113, 242, 19,
       176, 80, 75, 84, 49, 45, 137, 107]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n34 (hv5856 := hi) (he5861 := hp) (hm5877 := hm) (he6104 := hh) .. =>
    have hr : ro = .quotLift := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [143, 65, 5, 100, 46, 84, 174, 206,
       139, 30, 72, 233, 173, 158, 30, 135,
       189, 255, 18, 237, 38, 81, 35, 58,
       168, 34, 85, 200, 16, 193, 163, 208,
       169, 239, 67, 163, 206, 19, 244, 6,
       50, 133, 251, 95, 64, 185, 56, 123,
       14, 231, 199, 60, 129, 0, 162, 222,
       238, 149, 244, 221, 60, 117, 13, 78]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n35 (hv6110 := hi) (he6115 := hp) (hm6131 := hm) (he6358 := hh) .. =>
    have hr : ro = .quotInd := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [149, 121, 100, 53, 163, 128, 200, 119,
       53, 53, 74, 180, 19, 87, 88, 188,
       164, 26, 185, 11, 78, 119, 221, 147,
       110, 166, 171, 163, 168, 67, 229, 38,
       208, 178, 63, 189, 233, 61, 60, 102,
       69, 145, 159, 253, 213, 56, 56, 142,
       208, 53, 34, 188, 179, 26, 146, 141,
       227, 111, 31, 221, 52, 9, 172, 53]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .n36 (hv6364 := hi) (he6369 := hp) (hm6385 := hm) (he6612 := hh) .. =>
    have hr : ro = .quotSound := RolesAux.roleNum_inj (Value.field.inj hi)
    subst ro
    have hp' : ptr = .ptr addrTy h.length := by
      simpa only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Core.addrTy, IxVM.Refinement.addrTy64, List.replicate_succ, List.replicate_zero] using hp
    subst ptr
    let bs : List UInt8 :=
      [60, 222, 216, 79, 165, 45, 15, 154,
       187, 39, 173, 66, 60, 204, 171, 40,
       222, 166, 217, 253, 115, 198, 8, 203,
       93, 192, 221, 165, 113, 165, 174, 46,
       151, 63, 121, 182, 189, 85, 134, 172,
       3, 42, 30, 149, 102, 29, 47, 80,
       45, 67, 102, 120, 165, 170, 228, 70,
       106, 141, 55, 160, 40, 147, 236, 54]
    refine ⟨mkAddr bs, by decide, ?_⟩
    rw [hh, hm]
    exact addr_snoc h bs (by decide)
  | .other (he6622 := hp) .. =>
    have hbad : (1 : F) = 0 := Value.field.inj (List.cons.inj (Value.tuple.inj hp)).1
    exact (one_ne_zero hbad).elim

/-- Select the tail of a tuple whose leading literal is the pinned flag. -/
private def pinFlagArm (k : Nat) :
    List (Generic.Pattern F × Generic.Expr F) → Option (List (Generic.Expr F))
  | (.literal c, .tuple (.literal tag :: tail)) :: rest =>
      if k == ZMod.val c then if tag == 1 then some tail else none else pinFlagArm k rest
  | (.wildcard, .tuple (.literal tag :: tail)) :: _ =>
      if tag == 1 then some tail else none
  | _ => none

private def pinArms : List (Generic.Pattern F × Generic.Expr F) :=
  match IxVM_A.KernelRoles.basis_pin.body with
  | .matchValue _ arms => arms
  | _ => []

private theorem pinFlagArm_select {arms : List (Generic.Pattern F × Generic.Expr F)}
    {x : F} {tail : List (Generic.Expr F)}
    (ht : pinFlagArm (ZMod.val x) arms = some tail)
    {h : Heap F} {bs : Environment F Nat} {body : Generic.Expr F}
    (hs : selectArm Obs.W [] h (.field x) arms = .ok (some (bs, body))) :
    bs = [] ∧ body = .tuple (.literal 1 :: tail) := by
  induction arms with
  | nil => simp [pinFlagArm] at ht
  | cons arm rest ih =>
    rcases arm with ⟨pat, expr⟩
    cases pat <;> try (solve | simp [pinFlagArm] at ht)
    case literal c =>
      cases expr <;> try (solve | simp [pinFlagArm] at ht)
      case tuple es =>
        cases es with
        | nil => simp [pinFlagArm] at ht
        | cons e es =>
          cases e <;> try (solve | simp [pinFlagArm] at ht)
          case literal tag =>
            simp only [pinFlagArm] at ht
            by_cases he : (ZMod.val x == ZMod.val c) = true
            · rw [ite_eq_left he] at ht
              by_cases htag : (tag == 1) = true
              · rw [ite_eq_left htag] at ht
                injection ht with htail
                subst tail
                have hx : x = c := ZMod.val_injective _ (beq_iff_eq.mp he)
                have ht1 : tag = 1 := beq_iff_eq.mp htag
                subst c tag
                rcases selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨hn, _⟩
                · exact ⟨(MatchesConst.some_inv (MatchesConst.literal x) hm).2, rfl⟩
                · exact (MatchesConst.none_inv (MatchesConst.literal x) hn rfl).elim
              · rw [ite_eq_right htag] at ht
                cases ht
            · rw [ite_eq_right he] at ht
              have hne : x ≠ c := fun hxc => he (beq_iff_eq.mpr (congrArg ZMod.val hxc))
              rcases selectArm_cons_inv hs with ⟨hm, _⟩ | ⟨_, hs'⟩
              · exact (hne (Value.field.inj
                  (MatchesConst.some_inv (MatchesConst.literal c) hm).1)).elim
              · exact ih ht hs'
    case wildcard =>
      cases expr <;> try (solve | simp [pinFlagArm] at ht)
      case tuple es =>
        cases es with
        | nil => simp [pinFlagArm] at ht
        | cons e es =>
          cases e <;> try (solve | simp [pinFlagArm] at ht)
          case literal tag =>
            simp only [pinFlagArm] at ht
            by_cases htag : (tag == 1) = true
            · rw [ite_eq_left htag] at ht
              injection ht with htail
              subst tail
              have ht1 : tag = 1 := beq_iff_eq.mp htag
              subst tag
              rcases selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨hn, _⟩
              · exact ⟨matchPattern_wildcard_inv hm, rfl⟩
              · exact (matchPattern_wildcard_none hn).elim
            · rw [ite_eq_right htag] at ht
              cases ht

private theorem pinFlagArm_prelude (ro : Ix.Kernel.Role)
    (hr : ro ∈ Ix.Kernel.preludeShape.flatMap id) :
    (pinFlagArm ro.idx pinArms).isSome = true := by
  cases ro <;> simp [Ix.Kernel.preludeShape] at hr
  all_goals decide +kernel

/-- Every prelude role actually takes a pinned branch, including in an assumed role context. -/
theorem basis_pin_prelude_flag {ro : Ix.Kernel.Role}
    (hr : ro ∈ Ix.Kernel.preludeShape.flatMap id)
    {flag ptr : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn Obs.W "KernelRoles::basis_pin" [.field (roleNum ro)] h
      (.tuple [flag, ptr]) h' calls) : flag = .field 1 := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoles.basis_pin.lookup
    (by simp [IxVM_A.KernelRoles.basis_pin, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoles.basis_pin.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoles.basis_pin.body = .matchValue (.var "r") pinArms := rfl
  rw [hp, hb] at d0
  obtain ⟨_, _, _, _, _, _, dv, hs, db, _⟩ := d0.matchValue_inv
  obtain ⟨lookup, rfl, rfl⟩ := dv.var_inv
  simp at lookup
  subst lookup
  have hsome := pinFlagArm_prelude ro hr
  cases he : pinFlagArm ro.idx pinArms with
  | none => rw [he] at hsome; cases hsome
  | some tail =>
    have he' : pinFlagArm (ZMod.val (roleNum ro)) pinArms = some tail := by
      simpa only [RolesAux.val_roleNum] using he
    obtain ⟨rfl, rfl⟩ := pinFlagArm_select he' hs
    obtain ⟨vs, args, hout⟩ := db.tuple_inv
    obtain ⟨v, rest, _, _, _, hvs, literal, _, _⟩ := args.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := literal.literal_inv
    simp_all only [Value.tuple.injEq, List.cons.injEq]

/-- A prelude lookup returns exactly the committed address, with no external flag premise. -/
theorem basis_pin_prelude {ro : Ix.Kernel.Role}
    (hr : ro ∈ Ix.Kernel.preludeShape.flatMap id)
    {flag ptr : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn Obs.W "KernelRoles::basis_pin" [.field (roleNum ro)] h
      (.tuple [flag, ptr]) h' calls) :
    flag = .field 1 ∧
      ∃ a, committedDefaultRoleTable.addressOf? ro = some a ∧ BaseSeams.addr h' ptr a := by
  have hf := basis_pin_prelude_flag hr ev
  subst flag
  exact ⟨rfl, basis_pin_bound ev⟩

end IxVM.Refinement.RoleVal

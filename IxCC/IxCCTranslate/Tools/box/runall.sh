#!/bin/bash
# runall.sh <tag>: the whole-closure run. Builds what All.lean / RootUse.lean import, elaborates
# All.lean (writing All.olean), elaborates RootUse.lean (instantiating CD3RootAgreement and
# checking axiom guards), and builds + runs ixvm-translate-check-all on the exported closure.
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
source "$DIR/_run.sh"

W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
E="${E:-$W/out}"
IXE="${IXE:-$E/pureVerify.ixe}"
EQ="${EQ:-$E/pureVerify.eq.json}"
ROOT="${ROOT:-IxCCAiur.IxVM.verify}"
ROOT_MOD="${ROOT_MOD:-IxCCAiur.IxVM.PureVerify}"
tag="$1"

mkdir -p "$W/logs"
cd "$R" || exit 1
T0=$(date +%s)
run_capped lake -d IxCCAiur build "$ROOT_MOD" IxCCAiur.Translate.PureVerifyBridge IxCCAiur.IxVM.CompiledDriverBridge IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128 > "$W/logs/$tag.pre.out" 2>&1 || {
  echo "rc=pre-failed pass=0" > "$W/logs/$tag.done"
  exit 1
}
run_capped lake -d IxCC build IxCCTranslate.Closure.Hand >> "$W/logs/$tag.pre.out" 2>&1 || {
  echo "rc=pre2-failed pass=0" > "$W/logs/$tag.done"
  exit 1
}
T1=$(date +%s)
OUT="$R/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate"
mkdir -p "$OUT"
rm -f "$OUT/All.olean"
run_capped lake -d IxCCAiur env lean -DmaxHeartbeats=40000000 -o "$OUT/All.olean" \
  IxCCAiur/IxCCAiur/Translate/All.lean > "$W/logs/$tag.out" 2>&1
rc=$?
T2=$(date +%s)
rc2=1
if [ -f "$OUT/All.olean" ]; then
  rm -f "$OUT/RootUse.olean"
  run_capped lake -d IxCCAiur env lean -DwarningAsError=true -o "$OUT/RootUse.olean" \
    IxCCAiur/IxCCAiur/Translate/RootUse.lean > "$W/logs/$tag.use.out" 2>&1
  rc2=$?
fi
T3=$(date +%s)
rc3=1
run_capped lake -d IxCCAiur build ixvm-translate-check-all > "$W/logs/$tag.check.out" 2>&1
if [ $? = 0 ]; then
  run_capped IxCCAiur/.lake/build/bin/ixvm-translate-check-all "$IXE" "$EQ" "$ROOT" >> "$W/logs/$tag.check.out" 2>&1
  rc3=$?
fi
T4=$(date +%s)
kern=$(cat "$W/logs/$tag.out" "$W/logs/$tag.use.out" "$W/logs/$tag.check.out" 2>/dev/null | grep -a -c "error: (kernel)" || true)
mism=$(cat "$W/logs/$tag.out" "$W/logs/$tag.use.out" 2>/dev/null | grep -a -c "Docstring on" || true)
guard=$(grep -c "#print axioms IxccAll.verify_eq_one" IxCCAiur/IxCCAiur/Translate/All.lean || true)
cd3_guard=$(grep -c "#print axioms IxccAll.cd3RootAgreement" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
h10_guard=$(grep -c "#print axioms IxccAll.h10_ixvmC_sound_instantiated" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
h10_vset_guard=$(grep -c "#print axioms IxccAll.h10_ixvmC_no_False_VSet_instantiated" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
e2e_guard=$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_two_run_soundness_instantiated" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
bits123_guard=$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_two_run_bits_123_instantiated" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
bits124_guard=$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124_instantiated" IxCCAiur/IxCCAiur/Translate/RootUse.lean || true)
agrees_ok=$(grep -c "^agrees: true$" "$W/logs/$tag.check.out" || true)
arity_ok=$(grep -c "^root_arity_9: true$" "$W/logs/$tag.check.out" || true)
ctors_ok=$(grep -c "^front_ctors_ok: true$" "$W/logs/$tag.check.out" || true)
bind_ok=$(grep -c "^translator_binding_ok: true$" "$W/logs/$tag.check.out" || true)
pass=0
if [ "$rc" = 0 ] && [ "$rc2" = 0 ] && [ "$rc3" = 0 ] && [ "$kern" = 0 ] && [ "$mism" = 0 ] \
    && [ "$guard" -ge 1 ] && [ "$cd3_guard" -ge 1 ] && [ "$h10_guard" -ge 1 ] && [ "$h10_vset_guard" -ge 1 ] \
    && [ "$e2e_guard" -ge 1 ] && [ "$bits123_guard" -ge 1 ] && [ "$bits124_guard" -ge 1 ] \
    && [ "$agrees_ok" -ge 1 ] && [ "$arity_ok" -ge 1 ] && [ "$ctors_ok" -ge 1 ] && [ "$bind_ok" -ge 1 ]; then
  pass=1
fi
echo "rc=$rc rc_use=$rc2 rc_check=$rc3 kernel_rejections=$kern guard_mismatches=$mism root_guard=$guard cd3_guard=$cd3_guard h10_guard=$h10_guard h10_vset_guard=$h10_vset_guard e2e_guard=$e2e_guard bits123_guard=$bits123_guard bits124_guard=$bits124_guard agrees=$agrees_ok arity9=$arity_ok ctors=$ctors_ok bind=$bind_ok pass=$pass pre_secs=$(( T1-T0 )) run_secs=$(( T2-T1 )) use_secs=$(( T3-T2 )) check_secs=$(( T4-T3 )) olean_kb=$(du -sk "$OUT/All.olean" 2>/dev/null | cut -f1) use_olean_kb=$(du -sk "$OUT/RootUse.olean" 2>/dev/null | cut -f1)" > "$W/logs/$tag.done"
test "$pass" = 1

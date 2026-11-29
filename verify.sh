#!/usr/bin/env bash
# Copy this file to Goldbach20_Lean/verify.sh together with the documented layout.
set -euo pipefail

GB20_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
GB20_UPSTREAM="$GB20_ROOT/upstream/cryptids"
GB20_LOGS="$GB20_ROOT/verification_logs"
GB20_BUILD="$GB20_ROOT/verification_build"
GB20_EXPECTED_MANIFEST=4bb9288d47457931549bbeff4d0e68d9a8dbd47b063e6b72a3210b0d09311284

if [[ ! -f "$GB20_ROOT/Goldbach20Complete.lean" || ! -f "$GB20_UPSTREAM/lakefile.toml" ]]; then
  printf '%s\n' 'Expected Goldbach20Complete.lean and upstream/cryptids/ beside this script.' >&2
  exit 1
fi
command -v lake >/dev/null || { printf '%s\n' 'Install Lean through elan first; see README_REPRODUCE.txt.' >&2; exit 1; }
command -v python3 >/dev/null || { printf '%s\n' 'Python 3 is required for the version and axiom audit.' >&2; exit 1; }
mkdir -p "$GB20_LOGS" "$GB20_BUILD"

python3 - "$GB20_UPSTREAM" "$GB20_EXPECTED_MANIFEST" <<'PY'
from pathlib import Path
import hashlib,sys
upstream=Path(sys.argv[1])
assert (upstream/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0-rc4', 'Wrong Lean toolchain file'
actual=hashlib.sha256((upstream/'lake-manifest.json').read_bytes()).hexdigest()
assert actual == sys.argv[2], 'The pinned upstream dependency manifest has changed'
print('Pinned toolchain and dependency manifest match.')
PY

# Cryptids' table-loader paths are relative to its own repository root.
# Building here preserves those paths without modifying upstream source.
cd "$GB20_UPSTREAM"
lake env lean --version | tee "$GB20_LOGS/toolchain.txt"
lake --version | tee -a "$GB20_LOGS/toolchain.txt"
python3 - "$GB20_LOGS/toolchain.txt" <<'PY'
from pathlib import Path
import sys
version=Path(sys.argv[1]).read_text()
assert 'version 4.35.0-rc4,' in version, 'Unexpected Lean version'
assert 'c29b6dda4f7c20e3eeaa717c4e565663c5cfa364' in version, 'Unexpected Lean build commit'
PY

# The upstream lockfile fixes all revisions. Do not run `lake update` here.
# Set GB20_USE_CACHE=0 to build dependencies without fetching mathlib's cache.
if [[ "${GB20_USE_CACHE:-1}" != 0 ]]; then
  lake exe cache get 2>&1 | tee "$GB20_LOGS/mathlib_cache.log"
fi
lake build Cryptids.Legendre21 Cryptids.Semantics.Goldbach 2>&1 | tee "$GB20_LOGS/upstream_build.log"

# The complete certificate imports only the two upstream modules built above.
# This always checks the supplied source, regardless of an old .olean file.
lake env lean --root="$GB20_ROOT" \
  -o "$GB20_BUILD/Goldbach20Complete.olean" \
  "$GB20_ROOT/Goldbach20Complete.lean" \
  2>&1 | tee "$GB20_LOGS/goldbach20_kernel_check.log"

python3 - "$GB20_ROOT/Goldbach20Complete.lean" "$GB20_LOGS/goldbach20_kernel_check.log" "$GB20_LOGS/axiom_audit.json" <<'PY'
from pathlib import Path
import hashlib,json,re,sys
source=Path(sys.argv[1]).read_text()
log=Path(sys.argv[2]).read_text()

# Remove Lean comments, including nested block comments, before the source scan.
code=[];i=0;depth=0;line=False;string=False
while i < len(source):
    pair=source[i:i+2];c=source[i]
    if line:
        if c=='\n': line=False;code.append(c)
        i+=1;continue
    if depth:
        if pair=='/-': depth+=1;i+=2
        elif pair=='-/': depth-=1;i+=2
        else: i+=1
        continue
    if string:
        code.append(c)
        if c=='\\' and i+1<len(source): code.append(source[i+1]);i+=2;continue
        if c=='"':string=False
        i+=1;continue
    if pair=='--':line=True;i+=2;continue
    if pair=='/-':depth=1;i+=2;continue
    if c=='"':string=True
    code.append(c);i+=1
code=''.join(code)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b',code), 'An unverified shortcut appears in the source'
assert not re.search(r'^\s*(?:axiom|constant)\s',code,re.M), 'An extra axiom or constant declaration appears in the source'
assert not re.search(r'\bunsafe\b|@\[\s*(?:extern|implemented_by)',code), 'An unsafe or external declaration appears in the source'

allowed={'propext','Classical.choice','Quot.sound'}
short_names=['verified_interface','halts_iff_not_goldbach','not_halts_iff_goldbach',
             'equivalent_to_goldbach21','exactly_twenty_states',
             'fewer_states_than_goldbach21','exists_twenty_state_machine',
             'all_twenty_states_reachable','all_twenty_states_reachable_within_64']
audit={}
for short in short_names:
    name='Goldbach20Round3.Final20.'+short
    pattern="'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    match=re.search(pattern,log,re.S)
    assert match, 'Missing kernel axiom report for '+name
    axioms=set(x.strip() for x in (match.group(1) or '').split(',') if x.strip())
    assert axioms <= allowed, (name,sorted(axioms-allowed))
    audit[name]=sorted(axioms)
result={'source_sha256':hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest(),
        'allowed_standard_axioms':sorted(allowed),'theorems':audit,
        'source_scan':'passed','kernel_compilation':'passed'}
Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+'\n')
print('PASS: the complete source compiled, and all final theorem axiom reports passed.')
PY

printf '%s\n' "Verification logs: $GB20_LOGS"

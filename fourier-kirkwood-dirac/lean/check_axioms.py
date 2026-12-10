"""Check all local declarations against the audit and reject trust escapes in release sources."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
required = (root / 'audit_required.txt').read_text().splitlines()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
banned = re.compile(r'\b(?:axiom|axioms|constant|sorry|sorryAx|admit|unsafe|implemented_by|extern|native_decide|leanTrustCompiler|run_tac|elab|macro|opaque|set_option|unchecked_cast|trustCompiler|exactAx)\b|#(?:eval|compile|reduce|run_cmd)\b')
files = [root / 'Spriet.lean', *(root / 'Spriet').rglob('*.lean')]
for file in (root / 'Pontryagin').rglob('*.lean'):
    match = banned.search(file.read_text())
    if match:
        sys.exit(f'Forbidden source token in {file}: {match.group()}')
local = []
for file in files:
    source = file.read_text()
    if banned.search(source):
        sys.exit(f'Forbidden source token in {file.name}: {banned.search(source).group()}')
    for match in re.finditer(r'(?m)^\s*(?:\@\[[^\n]*\]\s*)?(?:(?:public|private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:{(]+)', source):
        local.append('Spriet.' + match.group(2))
audit = (root / 'Audit.lean').read_text()
expected_audit = 'module\nimport Spriet\n\n' + ''.join(f'#print axioms {n}\n' for n in required)
if audit != expected_audit or len(required) != len(set(required)) or sorted(local) != sorted(required):
    sys.exit('The release declarations, required roster and Audit.lean disagree.')
reported = {}
for line in (root / 'audit.txt').read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
    if not match or match[1] in reported:
        sys.exit('Unexpected or duplicate audit output: ' + line)
    deps = set((match[2] or '').split(', ')) - {''}
    if deps - allowed:
        sys.exit(f'{match[1]} has forbidden axioms: {deps - allowed}')
    reported[match[1]] = deps
if list(reported) != required or not required:
    sys.exit('Audit output omissions, additions or order mismatch.')
print(f'{len(required)} project declarations checked; each dependency is on the allowlist.')

"""Check the complete source-index roster produced by Lean for the adapted port modules."""
from pathlib import Path
import json
import re

project = Path(__file__).resolve().parent
sources = sorted((project / 'Pontryagin').rglob('*.lean'))
modules = ['.'.join(f.relative_to(project).with_suffix('').parts) for f in sources]
names = []
for source in sources:
    index = project / '.lake/build/lib/lean' / source.relative_to(project).with_suffix('.ilean')
    names.extend(sorted(json.loads(index.read_text())['decls']))
required = (project / 'vendor_required.txt').read_text().splitlines()
assert required == names and len(required) == len(set(required)), 'Vendor source-index roster differs'
references = [re.sub(r'^_private\..*?\.\d+\.', '', name) for name in names]
expected = 'module\n' + ''.join('import all ' + m + '\n' for m in modules) + '\n' + ''.join('#print axioms ' + n + '\n' for n in references)
assert (project / 'VendorAudit.lean').read_text() == expected
lines = re.sub(r'\n[ \t]+',' ',(project / 'vendor_audit.txt').read_text()).splitlines()
assert len(lines) == len(names)
for name,line in zip(names,lines):
    match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
    assert match and match[1] == name, line
    assert set((match[2] or '').split(', ')) <= {'', 'propext','Classical.choice','Quot.sound'}, line
print(f'{len(names)} vendor declarations checked against Lean source indices and the axiom allowlist.')


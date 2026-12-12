"""Package the frozen global-route research notes and reproducible evidence."""
from pathlib import Path
from hashlib import sha256
import json
import zipfile

root = Path(__file__).resolve().parent
names = [
    'five_peg_global_README.md',
    'five_peg_global_routes_ja.md',
    'conceptual_audit_memo.md',
    'conceptual_audit_word_model.py',
    'conceptual_audit_word_model.json',
    'conceptual_audit_word_potential.py',
    'conceptual_audit_word_potential.json',
    'conceptual_audit_word_potential_counterexample.json',
    'next_sat_cap6_36_witness.json',
    'conceptual_parking_global_memo.md',
    'conceptual_parking_capacity_counter.py',
    'conceptual_parking_capacity_counter_L5.json',
    'conceptual_parking_shadow_lift.py',
    'conceptual_parking_shadow_lift_3_2.json',
    'conceptual_parking_terminal_sink.cpp',
    'conceptual_parking_heights.cpp',
    'conceptual_parking_minoutside.cpp',
    'conceptual_exchange_block_theorem.md',
    'conceptual_exchange_block_verify.py',
    'conceptual_exchange_block_templates.py',
    'conceptual_exchange_block_verified.jsonl',
    'conceptual_exchange_block_dual.py',
    'conceptual_exchange_block_dual.jsonl',
    'conceptual_exchange_weighted4_7.jsonl',
    'conceptual_exchange_weighted5_7.jsonl',
    'conceptual_exchange_weighted.cpp',
    'conceptual_exchange_certificates.py',
    'conceptual_exchange_counterexamples.json',
    'conceptual_exchange_certificates.log',
    'conceptual_exchange_twice4_7.witness.json',
    'conceptual_exchange_manifest.json',
    'build_five_peg_global_bundle.py',
]
for pattern in ('conceptual_parking_terminal_sink*.log',
                'conceptual_parking_minoutside_*.log'):
    names.extend(p.name for p in root.glob(pattern))
names = sorted(set(names))
manifest = {
    'date': '2026-12-12',
    'status': 'Partial global structural results; general Frame-Stewart unresolved',
    'base_repository': 'https://github.com/agolkjaoi/five-peg-frame-stewart',
    'base_commit': 'bfa3cfd85d85e7ba447dd559857dd95277a021f9',
    'files': [],
}
for name in names:
    data = (root / name).read_bytes()
    manifest['files'].append({'path': name, 'bytes': len(data),
                              'sha256': sha256(data).hexdigest()})
archive = root / 'five_peg_global_routes_evidence.zip'
with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name in names:
        z.write(root / name, name)
    z.writestr('MANIFEST.json', json.dumps(manifest, ensure_ascii=False, indent=2)+'\n')
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for item in manifest['files']:
        data = z.read(item['path'])
        assert len(data) == item['bytes']
        assert sha256(data).hexdigest() == item['sha256']
summary = {'archive': archive.name, 'files_including_manifest': len(names)+1,
           'bytes': archive.stat().st_size,
           'sha256': sha256(archive.read_bytes()).hexdigest()}
print(json.dumps(summary, ensure_ascii=False, indent=2))

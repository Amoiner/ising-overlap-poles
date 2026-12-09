"""Further exact low-transverse-order computations; not a D-finiteness proof."""
from exact_resummation import strip_log
import json
from pathlib import Path

f32 = strip_log(3, 2, 6, 2)
f42 = strip_log(4, 2, 6, 2)
r31 = f42[6, 2] - f32[6, 2]
result = {'R31': r31.as_dict(), 'scope': 'Exact finite-order symbolic computation; not an all-order theorem.'}
print(json.dumps(result), flush=True)
Path(__file__).with_name('extended_results.json').write_text(json.dumps(result, indent=2), encoding='utf-8')

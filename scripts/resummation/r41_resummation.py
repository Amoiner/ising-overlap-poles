from exact_resummation import strip_log
import json
from pathlib import Path

f42 = strip_log(4, 2, 8, 2)
f52 = strip_log(5, 2, 8, 2)
r41 = f52[8, 2] - f42[8, 2]
result = {'R41': r41.as_dict(), 'scope': 'Exact finite-order symbolic computation; no all-order claim.'}
print(json.dumps(result), flush=True)
Path(__file__).with_name('r41_results.json').write_text(json.dumps(result, indent=2), encoding='utf-8')

from exact_resummation import strip_log
import json
from pathlib import Path

f22 = strip_log(2, 2, 4, 4)
f32 = strip_log(3, 2, 4, 4)
f33 = strip_log(3, 3, 4, 4)
# Exchange y and z for the 2 by 3 term; the (4,4) coefficient is unchanged.
r22 = f33[4, 4] - 2 * f32[4, 4] + f22[4, 4]
result = {'R22': r22.as_dict(), 'scope': 'Exact finite-order symbolic computation; no all-order claim.'}
print(json.dumps(result), flush=True)
Path(__file__).with_name('mixed_results.json').write_text(json.dumps(result, indent=2), encoding='utf-8')
